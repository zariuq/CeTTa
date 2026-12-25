/* Premised rules share the ordinary reader's terms and lexical binders.
 * The inference frontier owns pending work. Each view retains its entry
 * authority, including queries whose only observation is absence. */
#include "tcalc_frontier.h"
#include "tcalc_proofs.h"
#include "tcalc_term_memo.h"
#include "tcalc_premises.h"

typedef enum { JUDGMENT_RULES, JUDGMENT_STEPS, JUDGMENT_EQUATIONS } JudgmentObservation;

typedef struct {
    char *name;
    uint32_t inputs, outputs;
    TcTerm sorts, telescope, positions;
    JudgmentObservation observation;
    bool provider, command;
} JudgmentMode;
typedef struct { char *name; uint32_t mode; } JudgmentFamily;
typedef struct {
    uint32_t mode;
    tr_term input, expected;
    TcSpelling input_names;
    bool derive, form_only, open;
    tr_term candidates;
    bool shared;
    size_t rank;
    const tc_assumption *context;
    size_t ncontext;
} JudgmentQuery;
typedef struct { tr_term value; bool used; } ReceiptCell;
typedef struct { ReceiptCell *cells; uint32_t count; } ReceiptTable;
typedef struct {
    char *label;
    tr_term *names;
    TcTerm telescope;
    TcSpelling result_names, request_names, scope_names, collection_names;
} JudgmentRuleInfo;
typedef struct { uint32_t mode; tr_term input, output; } JudgmentConclusion;
typedef struct {
    char *name;
    const tc_assumption *context;
    size_t ncontext;
    tc_call_evidence *body;
    size_t count;
    JudgmentConclusion conclusion;
    uint32_t parameters, captures;
    TcTerm telescope;
    bool parameter;
} JudgmentLemma;

/* Lexical declarations occupy a separate part of the call context. They
 * have no callable judgment and cannot be supplied by with or reset. */
#define JUDGMENT_BINDING TC_CALL_BINDING

/* Display information belongs to one run. A read observes the
 * occurrence already inspected by its cursor, never a later store. */
typedef struct {
    const TcProgram *initial;
    const TcTermMemo *reads;
    TcSpelling computations;
} JudgmentDisplay;

struct TcJudgments {
    tr_ctx *context;
    TcTerms *value_terms;
    ProgramView value_laws;
    JudgmentMode *modes;
    size_t nmodes, mode_cap;
    JudgmentFamily *families;
    size_t nfamilies, family_cap;
    tc_carrier *carriers;
    size_t ncarriers, carrier_cap;
    tc_call_rule *rules;
    JudgmentRuleInfo *rule_info;
    size_t nrules, rule_cap, info_cap;
    JudgmentQuery *queries;
    size_t nqueries, query_cap;
    JudgmentLemma *lemmas;
    size_t nlemmas, lemma_cap;
    tc_call_evidence *receipt;
    size_t nreceipt;
    JudgmentConclusion expected_root;
    const tc_assumption *receipt_context;
    size_t nreceipt_context;
    bool proofs, check_formation, open_receipt, instances, premise_scopes, computations, definitions;
    bool computation_citations, computation_occurrences, computation_selections, check_parameters;
    TcTerm computation_constructors;
    ReceiptTable *reading_terms;
    bool shared_receipt;
    bool proof_question, read_question, unavailable_point;
    TcGoal listing;
    TcPlaces places;
    TcTerm suggestions, assumptions;
    TcSpelling *returned_names;
    JudgmentDisplay *display;
};

static void *judgment_grow(void *array, size_t count, size_t *capacity, size_t width) {
    if (count < *capacity) return array;
    if (*capacity > SIZE_MAX / 2 / width) return NULL;
    size_t next = *capacity ? *capacity * 2 : 8;
    void *grown = realloc(array, next * width);
    if (grown) *capacity = next;
    return grown;
}

static void judgment_scope_free(const tc_scope *changes, size_t count) {
    for (size_t i = 0; i < count; ++i) free((void *)changes[i].families);
    free((void *)changes);
}

static void judgment_goals_free(const tc_call_goal *goals, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        free((void *)goals[i].openings);
        if (goals[i].kind == TC_CALL_PREMISE || goals[i].kind == TC_CALL_ABSENT)
            judgment_scope_free(goals[i].as.call.scope, goals[i].as.call.nscope);
        if (goals[i].kind == TC_CALL_EACH)
            judgment_scope_free(goals[i].as.each.scope, goals[i].as.each.nscope);
        if (goals[i].kind == TC_CALL_EMPTY) free((void *)goals[i].as.empty.families);
    }
    free((void *)goals);
}

static void judgment_free_derivation(tc_call_evidence *nodes, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        free((void *)nodes[i].context);
        free(nodes[i].parents);
        free(nodes[i].reads);
        free(nodes[i].member_reads);
        free(nodes[i].bindings);
    }
    free(nodes);
}

void tc_judgments_free(TcJudgments *program) {
    if (!program) return;
    for (size_t i = 0; i < program->nmodes; ++i) free(program->modes[i].name);
    for (size_t i = 0; i < program->nfamilies; ++i) free(program->families[i].name);
    for (size_t i = 0; i < program->ncarriers; ++i) {
        free((void *)program->carriers[i].head);
        free((void *)program->carriers[i].nil);
    }
    for (size_t i = 0; i < program->nrules; ++i) {
        free(program->rule_info[i].label);
        free(program->rule_info[i].names);
        free((void *)program->rules[i].local_depths);
        free((void *)program->rules[i].fresh_parents);
        judgment_goals_free(program->rules[i].goals, program->rules[i].ngoals);
    }
    for (size_t i = 0; i < program->nlemmas; ++i) {
        JudgmentLemma *lemma = &program->lemmas[i];
        free(lemma->name);
        free((void *)lemma->context);
        judgment_free_derivation(lemma->body, lemma->count);
    }
    free(program->lemmas);
    judgment_free_derivation(program->receipt, program->nreceipt);
    free((void *)program->receipt_context);
    for (size_t i = 0; i < program->nqueries; ++i) free((void *)program->queries[i].context);
    free(program->modes); free(program->families); free(program->carriers); free(program->rules);
    free(program->rule_info); free(program->queries);
    tr_ctx_free(program->context);
    free(program);
}

static bool form_head(const Reader *r, const Form *form, const char *name) {
    return form->kind == F_LIST && form->count && is_word(r, item_of(r, form, 0), name);
}

static char *judgment_word(const Form *word) {
    char *text = malloc(word->length + 1);
    if (text) { memcpy(text, word->text, word->length); text[word->length] = 0; }
    return text;
}

static uint32_t judgment_mode(const TcJudgments *program, const Form *name) {
    for (size_t i = 0; name->kind == F_SYMBOL && i < program->nmodes; ++i)
        if (spelled(program->modes[i].name, name->text, name->length)) return (uint32_t)i;
    return UINT32_MAX;
}

/* A quoted head is a declared judgment. An unquoted prove can name
 * one too, except in the actual (prove SORT LEFT RELATION RIGHT) form. */
static uint32_t judgment_call_mode(const Reader *r, const TcJudgments *program, const Form *call) {
    if (call->kind != F_LIST || !call->count) return UINT32_MAX;
    const Form *head = item_of(r, call, 0);
    if (head->kind == F_STRING) {
        Form literal = *head;
        literal.kind = F_SYMBOL;
        literal.text = word_text(r, head);
        return judgment_mode(program, &literal);
    }
    uint32_t declared = judgment_mode(program, head);
    if (is_word(r, head, "prove")) {
        const Form *op = call->count == 5 ? item_of(r, call, 3) : NULL;
        if (declared == UINT32_MAX || (op && (is_word(r, op, "=") ||
            is_word(r, op, "~>") || is_word(r, op, "~>*"))))
            return (uint32_t)program->nmodes;
    }
    return declared;
}

static uint32_t judgment_lemma_mode(const TcJudgments *program, const Form *name) {
    for (size_t i = 0; name->kind == F_SYMBOL && i < program->nlemmas; ++i)
        if (spelled(program->lemmas[i].name, name->text, name->length)) return (uint32_t)(program->nmodes + 1 + i);
    return UINT32_MAX;
}

static const JudgmentLemma *judgment_lemma_at(const TcJudgments *program, uint32_t mode) {
    return mode > program->nmodes && mode - program->nmodes - 1 < program->nlemmas ?
        &program->lemmas[mode - program->nmodes - 1] : NULL;
}

static uint32_t judgment_family(const TcJudgments *program, const Form *name) {
    for (size_t i = 0; name->kind == F_SYMBOL && i < program->nfamilies; ++i)
        if (spelled(program->families[i].name, name->text, name->length)) return (uint32_t)i;
    return UINT32_MAX;
}

static const tc_carrier *judgment_carrier(const TcJudgments *program, const Form *name) {
    for (size_t i = 0; name->kind == F_SYMBOL && i < program->ncarriers; ++i)
        if (spelled(program->carriers[i].head, name->text, name->length)) return &program->carriers[i];
    return NULL;
}

static bool judgment_signature_decl(Reader *r, TcJudgments *program, const Form *form) {
    for (uint32_t i = 1; i < form->count; ++i) {
        const Form *entry = item_of(r, form, i);
        if (!form_head(r, entry, "carrier") || entry->count < 3)
            return fail(r, entry->line, entry->column, "expected a carrier declaration");
        const Form *kind = item_of(r, entry, 1);
        const Form *head = item_of(r, entry, 2);
        const Form *nil = entry->count == 4 ? item_of(r, entry, 3) : NULL;
        tc_carrier carrier = {0};
        if (nil && nil->kind == F_SYMBOL && is_word(r, kind, "spine")) carrier.kind = TC_CARRIER_SPINE;
        else if (entry->count == 3 && is_word(r, kind, "args")) carrier.kind = TC_CARRIER_ARGS;
        else if (entry->count == 3 && is_word(r, kind, "set") && is_word(r, head, "set")) carrier.kind = TC_CARRIER_SET;
        else return fail(r, entry->line, entry->column, "expected (carrier spine CONS NIL), (carrier args HEAD) or (carrier set set)");
        if (head->kind != F_SYMBOL || judgment_carrier(program, head))
            return fail(r, head->line, head->column, "expected a new carrier head");
        tc_carrier *carriers = judgment_grow(program->carriers, program->ncarriers,
                                           &program->carrier_cap, sizeof(*carriers));
        if (!carriers) return no_memory(r);
        program->carriers = carriers;
        carrier.head = judgment_word(head);
        carrier.nil = nil ? judgment_word(nil) : NULL;
        if (!carrier.head || (nil && !carrier.nil)) {
            free((void *)carrier.head);
            free((void *)carrier.nil);
            return no_memory(r);
        }
        carriers[program->ncarriers++] = carrier;
    }
    return true;
}

/* A declaration is in logical order. Record where to read each port from
 * the concatenated input and output tuples chosen by this observation. */
static TcTerm judgment_positions(Reader *r, TcTerms *terms, const Form *input, const Form *output,
                                 uint32_t count) {
    TcTerm *positions = calloc(count ? count : 1, sizeof(*positions));
    if (!positions) { no_memory(r); return 0; }
    const Form *groups[] = {input, output};
    uint32_t position = 0;
    TcTerm order = 0;
    for (size_t group = 0; group < 2; ++group) {
        const Form *form = groups[group];
        for (uint32_t i = 1; form && i < form->count; ++i) {
            const Form *port = item_of(r, form, i);
            if (port->kind != F_INTEGER || port->value < 0 || (uint64_t)port->value >= count || positions[port->value]) {
                fail(r, port->line, port->column, "a judgment observation uses each zero-based port once");
                goto done;
            }
            positions[port->value] = tc_integer(terms, position++);
            if (!positions[port->value]) { no_memory(r); goto done; }
        }
    }
    order = tc_expression(terms, positions, count);
    if (!order) no_memory(r);
done:
    free(positions);
    return order;
}

static uint32_t judgment_port_position(const TcTerms *terms, const JudgmentMode *mode, uint32_t port) {
    return mode->positions ? (uint32_t)tc_value(terms, tc_item(terms, mode->positions, port)) : port;
}

/* Computed judgments observe the final input and the sole output.
 * Earlier fields instantiate the telescope in declaration order. In
 * an equality, compare the domains in the same binder context. */
static bool judgment_observation_ports(TcTerms *terms, JudgmentMode mode) {
    if (!mode.inputs || mode.outputs != 1 || mode.observation == JUDGMENT_RULES)
        return false;
    bool equation = mode.observation == JUDGMENT_EQUATIONS;
    if (!mode.telescope)
        return mode.sorts && mode.inputs == 1 &&
            (!equation || tc_same_sort(terms, tc_item(terms, mode.sorts, 1), tc_item(terms, mode.sorts, 2)));
    TcTerm type = mode.telescope, previous = 0;
    for (uint32_t i = 0; i <= mode.inputs; ++i) {
        TcTerm domain, abstraction;
        if (judgment_port_position(terms, &mode, i) != i ||
            !tc_telescope_field(terms, type, &domain, &abstraction)) return false;
        if (i == mode.inputs && equation) {
            TcBinder *binder = tc_binder_new(terms);
            if (!binder) return false;
            TcTerm lifted = tc_binder_shift(binder, previous, 1);
            tc_binder_free(binder);
            if (!lifted || !tc_same_sort(terms, lifted, domain)) return false;
        }
        previous = domain;
        type = tc_item(terms, abstraction, 1);
    }
    return tc_telescope_result(terms, type) != 0;
}

/* A mode names a callable judgment and its ordered input and output ports.
 * A host relation is answered by the host: (host-rel J N) or
 * (host-rel J (in ...) [(out ...)]). */
static bool judgment_mode_decl(Reader *r, TcTerms *terms, TcJudgments *program,
                               const Form *form, bool provider) {
    const char *shape = provider ? "a host relation is (host-rel J N) or (host-rel J (in ...) [(out ...)])"
                                 : "a mode is (mode J (in ...) [(out ...)] [(sorts SORT ...) or (telescope TYPE)] [(observe ~>|=)])";
    if (form->count < 3 || item_of(r, form, 1)->kind != F_SYMBOL)
        return fail(r, form->line, form->column, shape);
    const Form *input = item_of(r, form, 2), *output = NULL;
    uint32_t end = 3, inputs = 0, outputs = 0;
    if (provider && input->kind == F_INTEGER && input->value >= 0 && input->value <= UINT32_MAX) {
        inputs = (uint32_t)input->value;
    } else {
        if (!form_head(r, input, "in")) return fail(r, input->line, input->column, "expected (in ...)");
        inputs = input->count - 1;
        if (form->count > 3 && form_head(r, item_of(r, form, 3), "out")) {
            output = item_of(r, form, 3);
            outputs = output->count - 1;
            end = 4;
        }
    }
    TcTerm sorts = 0, telescope = 0, positions = 0;
    if (!provider && form->count > end && form_head(r, item_of(r, form, end), "sorts")) {
        const Form *fields = item_of(r, form, end++);
        if (fields->count - 1 != (uint64_t)inputs + outputs)
            return fail(r, fields->line, fields->column, "a mode needs one sort per input and output");
        sorts = closed_sort(r, terms, fields);
        if (!sorts) return false;
        if ((inputs && item_of(r, input, 1)->kind == F_INTEGER) ||
            (outputs && item_of(r, output, 1)->kind == F_INTEGER)) {
            positions = judgment_positions(r, terms, input, output, fields->count - 1);
            if (!positions) return false;
        }
    } else if (!provider && form->count > end && form_head(r, item_of(r, form, end), "telescope")) {
        const Form *signature = item_of(r, form, end++);
        uint32_t fields;
        if (signature->count != 2)
            return fail(r, signature->line, signature->column, "a mode telescope is written (telescope TYPE)");
        telescope = closed_telescope(r, terms, item_of(r, signature, 1), &fields);
        if (!telescope) return false;
        if (fields != (uint64_t)inputs + outputs)
            return fail(r, signature->line, signature->column, "a telescope needs one field per input and output");
        positions = judgment_positions(r, terms, input, output, fields);
        if (!positions) return false;
    }
    for (uint32_t i = 1; !positions && output && i < output->count; ++i) {
        const Form *field = item_of(r, output, i);
        if (field->kind != F_VARIABLE)
            return fail(r, field->line, field->column, "expected an output variable");
    }
    JudgmentObservation observation = JUDGMENT_RULES;
    if (!provider && form->count > end && form_head(r, item_of(r, form, end), "observe")) {
        const Form *field = item_of(r, form, end++);
        const Form *relation = field->count == 2 ? item_of(r, field, 1) : NULL;
        if (relation && is_word(r, relation, "~>")) observation = JUDGMENT_STEPS;
        else if (relation && is_word(r, relation, "=")) observation = JUDGMENT_EQUATIONS;
        if (!judgment_observation_ports(terms, (JudgmentMode){
                .inputs = inputs, .outputs = outputs, .sorts = sorts, .telescope = telescope,
                .positions = positions, .observation = observation}))
            return fail(r, field->line, field->column, "a computed judgment needs one input and output at the observation's sorts");
    }
    if (form->count > end) {
        const Form *extra = item_of(r, form, end);
        return fail(r, extra->line, extra->column, shape);
    }
    const Form *name = item_of(r, form, 1);
    if (program->nmodes == UINT32_MAX || judgment_mode(program, name) != UINT32_MAX)
        return fail(r, name->line, name->column, "judgment already declared");
    JudgmentMode *modes = judgment_grow(program->modes, program->nmodes, &program->mode_cap, sizeof(*modes));
    if (!modes) return no_memory(r);
    program->modes = modes;
    char *label = judgment_word(name);
    if (!label) return no_memory(r);
    modes[program->nmodes++] = (JudgmentMode){
        .name = label, .inputs = inputs, .outputs = outputs, .sorts = sorts,
        .telescope = telescope, .positions = positions,
        .observation = observation, .provider = provider};
    program->check_formation |= sorts != 0 || telescope != 0;
    return true;
}

static bool judgment_family_decl(Reader *r, TcJudgments *program, const Form *form) {
    if (form->count != 3 || item_of(r, form, 1)->kind != F_SYMBOL)
        return fail(r, form->line, form->column, "a family is (family F J)");
    const Form *name = item_of(r, form, 1);
    const Form *judgment = item_of(r, form, 2);
    bool proof = form_head(r, judgment, "prove") && judgment->count == 1;
    uint32_t mode = proof ? (uint32_t)program->nmodes : judgment_mode(program, judgment);
    if (mode == UINT32_MAX || (!proof && (program->modes[mode].provider || program->modes[mode].command)) ||
        judgment_family(program, name) != UINT32_MAX || program->nfamilies == UINT32_MAX)
        return fail(r, form->line, form->column, "a family needs a new name and a declared judgment");
    JudgmentFamily *families = judgment_grow(program->families, program->nfamilies, &program->family_cap,
                                              sizeof(*families));
    if (!families) return no_memory(r);
    program->families = families;
    char *label = judgment_word(name);
    if (!label) return no_memory(r);
    families[program->nfamilies++] = (JudgmentFamily){label, mode};
    program->check_formation |= proof;
    program->proofs |= proof;
    return true;
}

typedef struct {
    Reader *reader;
    TcTerms *terms;
    TcJudgments *program;
    Scope variables;
    TcSpelling tuple_names, input_names, request_names, changes_in_scope, scope_names, collection_names;
    tc_call_goal *goals;
    size_t ngoals, goal_cap;
    tc_scope *changes;
    size_t nchanges, change_cap;
    uint32_t fresh;
    TcTerm proof_sort;
} JudgmentReader;

static tr_term judgment_term(JudgmentReader *r, const Form *form) {
    r->variables.operand_use = r->proof_sort ? TC_KEEP_SYNTAX : TC_VALUE;
    TcTerm term = term_of(r->reader, r->terms, form, &r->variables, true);
    r->variables.operand_use = TC_KEEP_SYNTAX;
    return r->proof_sort ? tr_operand_of(r->program->context, term) : tr_term_of(r->program->context, term);
}

static tr_term judgment_tuple(JudgmentReader *r, const Form *form, uint32_t first, uint32_t count,
                               const char *head) {
    tr_ctx *context = r->program->context;
    tr_term small[8];
    tr_term *items = count <= 8 ? small : calloc(count, sizeof(*items));
    if (!items) return TR_NONE;
    TcSpelling *labels = NULL;
    bool ok = true;
    for (uint32_t i = 0; ok && i < count; ++i) {
        if (r->proof_sort && !i) {
            items[i] = tr_operand_of(context, r->proof_sort);
            r->variables.spelling = 0;
        } else items[i] = judgment_term(r, item_of(r->reader, form, first + i));
        ok = items[i] != TR_NONE;
        if (ok && r->variables.spelling) {
            if (!labels && count < UINT32_MAX) labels = calloc((size_t)count + 1, sizeof *labels);
            if (!labels) { ok = false; break; }
            labels[i+1] = r->variables.spelling;
        }
    }
    r->tuple_names = labels ? tc_spell(r->terms, 0, NULL, 0, labels, count+1) : 0;
    free(labels);
    tr_term result = ok ? tr_app(context, tr_symbol(context, head, count), items) : TR_NONE;
    if (items != small) free(items);
    return result;
}

static tr_term judgment_arguments(JudgmentReader *r, const Form *form, uint32_t first, uint32_t count) {
    return judgment_tuple(r, form, first, count, "arguments");
}

static TcTerm judgment_lexical_sort(JudgmentReader *r, const Form *form) {
    uint32_t locals = r->variables.count;
    TcTerm sort = term_of(r->reader, r->terms, form, &r->variables, true);
    if (sort && (r->variables.count != locals || !premise_term_in_scope(r->terms, sort, 0, locals))) {
        fail(r->reader, form->line, form->column, "the sort uses names from its enclosing scope");
        return 0;
    }
    return sort_annotation(r->terms, sort);
}

static bool judgment_proof_signature(JudgmentReader *r, const Form *form, tr_term *input, tr_term *output) {
    Reader *source = r->reader;
    if (form->count != 5)
        return fail(source, form->line, form->column, "a proof premise is (prove SORT LEFT RELATION RIGHT)");
    const Form *separator = item_of(source, form, 3);
    bool step = is_word(source, separator, "~>") || is_word(source, separator, "~>*");
    if (!step && !is_word(source, separator, "="))
        return fail(source, separator->line, separator->column, "a proof premise uses =, ~>, or ~>*");
    TcTerm sort, target_sort;
    const Form *written = item_of(source, form, 1);
    TcTerm annotation = judgment_lexical_sort(r, written);
    if (!annotation ||
        !endpoint_sorts(source, r->terms, written, annotation, step, &sort, &target_sort)) return false;
    /* A proof address can refer to the caller's written representative.
     * The computation itself normalizes its operands at the cited site. */
    r->proof_sort = annotation;
    *input = judgment_arguments(r, form, 1, 4);
    r->proof_sort = 0;
    *output = judgment_arguments(r, form, 5, 0);
    return (*input && *output) || no_memory(source);
}

static bool judgment_signature(JudgmentReader *r, const Form *form, uint32_t mode,
                               tr_term *input, tr_term *output) {
    if (mode == r->program->nmodes) return judgment_proof_signature(r, form, input, output);
    if (mode > r->program->nmodes) {
        const JudgmentLemma *proof = judgment_lemma_at(r->program, mode);
        if (!proof || !proof->parameter || form->count - 1 != proof->captures)
            return fail(r->reader, form->line, form->column, "the proof assumption needs its captured arguments");
        *input = judgment_tuple(r, form, 1, proof->captures, "proof-binding");
        *output = judgment_arguments(r, form, form->count, 0);
        return (*input && *output) || no_memory(r->reader);
    }
    JudgmentMode m = r->program->modes[mode];
    if ((uint64_t)form->count != UINT64_C(1) + m.inputs + m.outputs)
        return fail(r->reader, form->line, form->column, "judgment argument count disagrees with its mode");
    *input = judgment_arguments(r, form, 1, m.inputs);
    r->input_names = r->tuple_names;
    *output = judgment_arguments(r, form, 1 + m.inputs, m.outputs);
    return (*input && *output) || no_memory(r->reader);
}

static bool judgment_add_goal(JudgmentReader *r, tc_call_goal goal) {
    tc_call_goal *goals = judgment_grow(r->goals, r->ngoals, &r->goal_cap, sizeof(*goals));
    if (!goals) return no_memory(r->reader);
    r->goals = goals;
    goals[r->ngoals++] = goal;
    return true;
}

static uint32_t *judgment_families(JudgmentReader *r, const Form *form, size_t *count) {
    if (form->kind != F_LIST) {
        fail(r->reader, form->line, form->column, "expected a list of assumption families");
        return NULL;
    }
    *count = form->count;
    uint32_t *families = calloc(*count ? *count : 1, sizeof(*families));
    if (!families) { no_memory(r->reader); return NULL; }
    for (uint32_t i = 0; i < form->count; ++i) {
        const Form *name = item_of(r->reader, form, i);
        families[i] = judgment_family(r->program, name);
        if (families[i] == UINT32_MAX) {
            fail(r->reader, name->line, name->column, "undeclared assumption family");
            free(families);
            return NULL;
        }
    }
    return families;
}

static bool judgment_goal(JudgmentReader *r, const Form *form);

static const tc_carrier *judgment_selected_carrier(const JudgmentReader *r, const Form *form,
                                                   uint32_t base) {
    if (form->count == base && r->program->ncarriers == 1) return &r->program->carriers[0];
    if (form->count == base + 2 && is_word(r->reader, item_of(r->reader, form, base), ":carrier"))
        return judgment_carrier(r->program, item_of(r->reader, form, base + 1));
    return NULL;
}

static bool judgment_each(JudgmentReader *r, const Form *form) {
    Reader *source = r->reader;
    const Form *member = form->count >= 2 ? item_of(source, form, 1) : NULL;
    if (!member || member->kind != F_VARIABLE || (form->count != 4 && form->count != 6))
        return fail(source, form->line, form->column, "each is (each $member COLLECTION PREMISE [:carrier HEAD])");
    const tc_carrier *carrier = judgment_selected_carrier(r, form, 4);
    if (!carrier) return fail(source, form->line, form->column, "each needs a declared carrier");
    tr_term collection = judgment_term(r, item_of(source, form, 2));
    if (r->variables.spelling && r->ngoals <= UINT32_MAX)
        r->collection_names = tc_spell_cons(r->terms, r->collection_names, (uint32_t)r->ngoals, r->variables.spelling);
    uint32_t slot = scope_index(&r->variables, "$_", 2);
    if (!collection || slot == UINT32_MAX) return no_memory(source);
    LexicalBinding binding = {r->variables.lexical, member, slot, true};
    r->variables.lexical = &binding;
    size_t first = r->ngoals;
    uint32_t fresh = r->fresh;
    const Form *body = item_of(source, form, 3);
    bool ok = judgment_goal(r, body);
    r->variables.lexical = binding.outer;
    if (!ok) return false;
    if (r->ngoals != first + 1 || r->goals[first].kind != TC_CALL_PREMISE || r->fresh != fresh)
        return fail(source, body->line, body->column, "the body of each invokes one scoped judgment");
    tc_call_goal call = r->goals[first];
    r->goals[first] = (tc_call_goal){.kind = TC_CALL_EACH, .openings = call.openings,
        .nopenings = call.nopenings, .as.each = {
        .carrier = *carrier, .collection = collection, .member = slot,
        .judgment = call.as.call.judgment, .input = call.as.call.input, .output = call.as.call.output,
        .scope = call.as.call.scope, .nscope = call.as.call.nscope}};
    return true;
}

static bool judgment_body(JudgmentReader *r, const Form *form) {
    for (uint32_t i = 2; i < form->count; ++i)
        if (!judgment_goal(r, item_of(r->reader, form, i))) return false;
    return true;
}

static bool judgment_with_scope(JudgmentReader *r, const Form *form, tc_scope change) {
    tc_scope *changes = judgment_grow(r->changes, r->nchanges, &r->change_cap, sizeof(*changes));
    if (!changes) return no_memory(r->reader);
    r->changes = changes;
    changes[r->nchanges++] = change;
    bool ok = judgment_body(r, form);
    --r->nchanges;
    return ok;
}

static bool judgment_add_call(JudgmentReader *r, tc_call_goal goal) {
    if (r->nchanges) {
        tc_scope *copied = calloc(r->nchanges, sizeof(*copied));
        if (!copied) return no_memory(r->reader);
        for (size_t i = 0; i < r->nchanges; ++i) {
            copied[i] = r->changes[i];
            if (copied[i].kind == TC_SCOPE_RESET) {
                size_t size = copied[i].nfamilies * sizeof(uint32_t);
                uint32_t *families = malloc(size ? size : 1);
                if (!families) { judgment_scope_free(copied, i); return no_memory(r->reader); }
                memcpy(families, copied[i].families, size);
                copied[i].families = families;
            }
        }
        goal.as.call.scope = copied;
        goal.as.call.nscope = r->nchanges;
    }
    if (goal.kind == TC_CALL_PREMISE) {
        if (r->changes_in_scope && r->ngoals <= UINT32_MAX)
            r->scope_names = tc_spell_cons(r->terms, r->scope_names, (uint32_t)r->ngoals, r->changes_in_scope);
        if (r->input_names && r->ngoals <= UINT32_MAX)
            r->request_names = tc_spell_cons(r->terms, r->request_names, (uint32_t)r->ngoals, r->input_names);
        r->input_names = 0;
        const LexicalBinding *lexical = r->variables.lexical;
        for (const LexicalBinding *b = lexical; b; b = b->outer)
            if (!b->member) ++goal.nopenings;
        if (goal.nopenings) {
            uint32_t *openings = calloc(goal.nopenings, sizeof(*openings));
            if (!openings) {
                judgment_scope_free(goal.as.call.scope, goal.as.call.nscope);
                return no_memory(r->reader);
            }
            size_t at = goal.nopenings;
            for (const LexicalBinding *b = lexical; b; b = b->outer)
                if (!b->member) openings[--at] = b->slot;
            goal.openings = openings;
        }
    }
    if (judgment_add_goal(r, goal)) return true;
    free((void *)goal.openings);
    judgment_scope_free(goal.as.call.scope, goal.as.call.nscope);
    return false;
}

static bool judgment_proof_call(JudgmentReader *r, const Form *form, bool absent) {
    if (r->program->nmodes == UINT32_MAX)
        return fail(r->reader, form->line, form->column, "the program has too many judgment modes");
    tr_term input, output;
    if (!judgment_proof_signature(r, form, &input, &output)) return false;
    tc_call_goal goal = {.kind = absent ? TC_CALL_ABSENT : TC_CALL_PREMISE, .as.call = {
        .judgment = (uint32_t)r->program->nmodes, .input = input, .output = absent ? TR_NONE : output}};
    r->program->proofs = true;
    return judgment_add_call(r, goal);
}

static bool judgment_lemma_call(JudgmentReader *r, const Form *form) {
    Reader *source = r->reader;
    if (form->count != 4 || !form_head(source, item_of(source, form, 2), "arguments"))
        return fail(source, form->line, form->column, "by is (by LEMMA (arguments TERM ...) JUDGMENT)");
    uint32_t mode = judgment_lemma_mode(r->program, item_of(source, form, 1));
    const JudgmentLemma *lemma = judgment_lemma_at(r->program, mode);
    if (!lemma) return fail(source, form->line, form->column, "unknown lemma");
    const Form *given = item_of(source, form, 2);
    const Form *goal = item_of(source, form, 3);
    if (given->count - 1 != lemma->parameters || goal->kind != F_LIST || !goal->count)
        return fail(source, form->line, form->column, "the lemma needs its arguments and its conclusion");
    uint32_t expected = judgment_call_mode(source, r->program, goal);
    if (expected != lemma->conclusion.mode)
        return fail(source, goal->line, goal->column, "the lemma concludes a different judgment");
    tr_term parameters = judgment_arguments(r, given, 1, lemma->parameters);
    tr_term claim[2];
    if (!parameters || !judgment_signature(r, goal, expected, &claim[0], &claim[1])) return false;
    tr_ctx *context = r->program->context;
    tr_term output = tr_app(context, tr_symbol(context, "arguments", 2), claim);
    return output && judgment_add_call(r, (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {
        .judgment = mode, .input = parameters, .output = output}});
}

static bool judgment_goal(JudgmentReader *r, const Form *form) {
    Reader *source = r->reader;
    if (form->kind != F_LIST || !form->count)
        return fail(source, form->line, form->column, "expected a premise");
    const Form *head = item_of(source, form, 0);
    if (is_word(source, head, "by") && judgment_mode(r->program, head) == UINT32_MAX)
        return judgment_lemma_call(r, form);
    if (is_word(source, head, "each")) return judgment_each(r, form);
    if (is_word(source, head, "=") && judgment_mode(r->program, head) == UINT32_MAX) {
        if (form->count != 3) return fail(source, form->line, form->column, "an equation premise is (= LEFT RIGHT)");
        tr_term left = judgment_term(r, item_of(source, form, 1));
        tr_term right = judgment_term(r, item_of(source, form, 2));
        return left && right && judgment_add_goal(r, (tc_call_goal){.kind = TC_CALL_EQUATION,
                                                                 .as.equation = {left, right}});
    }
    if (is_word(source, head, "fresh")) {
        const Form *name = form->count >= 3 ? item_of(source, form, 1) : NULL;
        const Form *annotation = NULL;
        if (name && name->kind == F_LIST && name->count == 2) {
            annotation = item_of(source, name, 1);
            name = item_of(source, name, 0);
        }
        if (!name || name->kind != F_VARIABLE || r->fresh == UINT32_MAX)
            return fail(source, form->line, form->column, "fresh needs $name or ($name SORT) followed by premises");
        TcTerm sort = annotation ? judgment_lexical_sort(r, annotation) : 0;
        if (annotation && !sort) return false;
        LexicalBinding binding = {r->variables.lexical, name, r->fresh++, false};
        uint32_t outer = r->variables.level;
        uint32_t *parents = judgment_grow(r->variables.parents, binding.slot,
                                           &r->variables.parent_capacity, sizeof(*parents));
        if (!parents) return no_memory(source);
        r->variables.parents = parents;
        parents[binding.slot] = outer;
        r->variables.level = binding.slot + 1;
        r->variables.lexical = &binding;
        bool ok;
        if (annotation) {
            tr_term variable = judgment_term(r, name);
            tr_term type = tr_term_of(r->program->context, sort);
            r->program->check_formation = true;
            tc_scope opening = {.kind = TC_SCOPE_WITH,
                                .with = {JUDGMENT_BINDING, JUDGMENT_BINDING, variable, type}};
            ok = variable && type ? judgment_with_scope(r, form, opening) : no_memory(source);
        } else ok = judgment_body(r, form);
        r->variables.level = outer;
        r->variables.lexical = binding.outer;
        return ok;
    }
    if (is_word(source, head, "with")) {
        const Form *fact = form->count >= 3 ? item_of(source, form, 1) : NULL;
        if (!fact || fact->kind != F_LIST || !fact->count)
            return fail(source, form->line, form->column, "with is (with (F ...) PREMISE ...)");
        uint32_t family = judgment_family(r->program, item_of(source, fact, 0));
        if (family == UINT32_MAX) return fail(source, fact->line, fact->column, "undeclared assumption family");
        tc_scope change = {.kind = TC_SCOPE_WITH, .with = {.family = family,
                                                .judgment = r->program->families[family].mode}};
        if (!judgment_signature(r, fact, change.with.judgment, &change.with.input, &change.with.output))
            return false;
        TcSpelling outer = r->changes_in_scope;
        if (r->tuple_names && r->nchanges <= UINT32_MAX)
            r->changes_in_scope = tc_spell_cons(r->terms, outer, (uint32_t)r->nchanges, r->tuple_names);
        bool ok = judgment_with_scope(r, form, change);
        r->changes_in_scope = outer;
        return ok;
    }
    if (is_word(source, head, "reset") || is_word(source, head, "empty")) {
        bool reset = is_word(source, head, "reset");
        if ((reset && form->count < 3) || (!reset && form->count != 2))
            return fail(source, form->line, form->column, "expected (reset (F ...) PREMISE ...) or (empty (F ...))");
        if (!reset) {
            for (size_t i = 0; i < r->nchanges; ++i) {
                const tc_scope *change = &r->changes[i];
                if (change->kind != TC_SCOPE_WITH || change->with.family != JUDGMENT_BINDING)
                    return fail(source, form->line, form->column, "empty observes the caller's assumption families");
            }
        }
        size_t count;
        uint32_t *families = judgment_families(r, item_of(source, form, 1), &count);
        if (!families) return false;
        if (!reset && judgment_add_goal(r, (tc_call_goal){.kind = TC_CALL_EMPTY, .as.empty = {families, count}}))
            return true;
        bool ok = reset && judgment_with_scope(r, form, (tc_scope){.kind = TC_SCOPE_RESET,
                                                                .families = families, .nfamilies = count});
        free(families);
        return ok;
    }
    if (is_word(source, head, "check")) {
        for (uint32_t i = 1; i < form->count; ++i) {
            const Form *test = item_of(source, form, i);
            if (form_head(source, test, "apart")) {
                if (test->count != 3)
                    return fail(source, test->line, test->column, "apart is (apart LEFT RIGHT)");
                tr_term left = judgment_term(r, item_of(source, test, 1));
                tr_term right = judgment_term(r, item_of(source, test, 2));
                if (!left || !right || !judgment_add_goal(r, (tc_call_goal){.kind = TC_CALL_APART,
                                                               .as.equation = {left, right}})) return false;
                continue;
            }
            if (form_head(source, test, "kind")) {
                if (test->count != 3)
                    return fail(source, test->line, test->column, "kind is (kind TERM name|abstraction)");
                const Form *name = item_of(source, test, 2);
                tr_kind kind;
                if (is_word(source, name, "name")) kind = TR_NAME;
                else if (is_word(source, name, "abstraction")) kind = TR_LAM;
                else return fail(source, name->line, name->column, "expected name or abstraction");
                tr_term term = judgment_term(r, item_of(source, test, 1));
                if (!term || !judgment_add_goal(r, (tc_call_goal){.kind = TC_CALL_TERM_KIND,
                                                                 .as.shape = {kind, term}}))
                    return false;
                continue;
            }
            const Form *a, *b;
            TcCheckKind kind;
            if (!relation(source, test, &kind, &a, &b)) return false;
            static const tr_guard_kind kinds[] = {[TC_CHECK_EQUAL] = TR_G_EQUAL,
                [TC_CHECK_DIFFERENT] = TR_G_DIFFERENT, [TC_CHECK_LESS] = TR_G_LESS, [TC_CHECK_LESS_EQUAL] = TR_G_LE};
            tc_call_goal goal = {.kind = TC_CALL_GUARD, .as.test.guard = {.kind = kinds[kind],
                                .a = judgment_term(r, a), .b = judgment_term(r, b)}};
            if (!goal.as.test.guard.a || !goal.as.test.guard.b) return no_memory(source);
            if (!judgment_add_goal(r, goal)) return false;
        }
        return true;
    }
    if (is_word(source, head, "read")) {
        if (form->count > 2 && is_word(source, item_of(source, form, 2), ":in")) {
            const tc_carrier *carrier = judgment_selected_carrier(r, form, 4);
            if (!carrier) return fail(source, form->line, form->column,
                                     "a collection read is (read MEMBER :in COLLECTION [:carrier HEAD])");
            tr_term member = judgment_term(r, item_of(source, form, 1));
            tr_term collection = judgment_term(r, item_of(source, form, 3));
            if (r->variables.spelling && r->ngoals <= UINT32_MAX)
                r->collection_names = tc_spell_cons(r->terms, r->collection_names, (uint32_t)r->ngoals, r->variables.spelling);
            return member && collection && judgment_add_goal(r, (tc_call_goal){.kind = TC_CALL_READ_MEMBER,
                .as.member = {.pattern = member, .collection = collection, .carrier = *carrier}});
        }
        for (uint32_t i = 1; i < form->count; ++i) {
            tr_term term = judgment_term(r, item_of(source, form, i));
            if (!term) return no_memory(source);
            if (!judgment_add_goal(r, (tc_call_goal){.kind = TC_CALL_READ, .as.read = {TR_SPACE_DEFAULT, term}}))
                return false;
        }
        return true;
    }
    bool absent = is_word(source, head, "absent");
    if (absent) {
        const Form *call = form->count == 2 ? item_of(source, form, 1) : NULL;
        if (!call || call->kind != F_LIST || !call->count)
            return fail(source, form->line, form->column, "absence is (absent (J INPUT ...))");
        form = call;
        head = item_of(source, form, 0);
    }
    uint32_t mode = judgment_call_mode(source, r->program, form);
    if (mode == r->program->nmodes) return judgment_proof_call(r, form, absent);
    if (mode == UINT32_MAX || r->program->modes[mode].command)
        return fail(source, head->line, head->column, "premise names no declared judgment");
    if (r->program->modes[mode].provider) {
        if (absent) return fail(source, head->line, head->column, "absence needs a scoped judgment");
        tc_call_goal goal = {.kind = TC_CALL_COMPUTE, .as.compute.name = r->program->modes[mode].name};
        return judgment_signature(r, form, mode, &goal.as.compute.input, &goal.as.compute.output) &&
            judgment_add_goal(r, goal);
    }
    tc_call_goal goal = {.kind = absent ? TC_CALL_ABSENT : TC_CALL_PREMISE, .as.call.judgment = mode};
    if (absent && form->count - 1 == r->program->modes[mode].inputs) {
        goal.as.call.input = judgment_arguments(r, form, 1, form->count - 1);
        if (!goal.as.call.input) return false;
    } else if (!judgment_signature(r, form, mode, &goal.as.call.input, &goal.as.call.output)) return false;
    return judgment_add_call(r, goal);
}

static bool inference_bar(const Form *word) {
    if (word->kind != F_SYMBOL || word->length < 3) return false;
    for (size_t i = 0; i < word->length; ++i) if (word->text[i] != '-') return false;
    return true;
}

static const Form *admission_command(Reader *source, const Form *form) {
    if (form->count >= 5 && form_head(source, item_of(source, form, 2), "read")) {
        const Form *read = item_of(source, form, 2);
        if (read->count == 2) {
            const Form *command = item_of(source, read, 1);
            if (command->kind == F_LIST && command->count && item_of(source, command, 0)->kind == F_SYMBOL)
                return command;
        }
    }
    fail(source, form->line, form->column, "an admission starts with (read (COMMAND ...))");
    return NULL;
}

static bool judgment_admission_decl(Reader *source, TcJudgments *program, const Form *form) {
    const Form *command = admission_command(source, form);
    if (!command) return false;
    const Form *name = item_of(source, command, 0);
    uint32_t found = judgment_mode(program, name);
    uint32_t inputs = command->count - 1;
    if (found != UINT32_MAX) {
        return (program->modes[found].command && program->modes[found].inputs == inputs) ||
            fail(source, name->line, name->column, "conflicting command mode");
    }
    if (program->nmodes == UINT32_MAX) return no_memory(source);
    JudgmentMode *modes = judgment_grow(program->modes, program->nmodes, &program->mode_cap, sizeof(*modes));
    if (!modes) return no_memory(source);
    program->modes = modes;
    char *label = judgment_word(name);
    if (!label) return no_memory(source);
    modes[program->nmodes++] = (JudgmentMode){.name = label, .inputs = inputs, .command = true};
    return true;
}

/* Quantify the formals before reading the conclusion or its premises.
 * A typed parameter list uses the same Pi telescope as a judgment. */
static bool judgment_parameters(JudgmentReader *r, const Form *params, bool typed, TcTerm *telescope) {
    Reader *source = r->reader;
    TcTerms *terms = r->terms;
    TcTerm *sorts = typed ? calloc(params->count, sizeof(*sorts)) : NULL;
    if (typed && !sorts) return no_memory(source);
    for (uint32_t i = 0; i < params->count; ++i) {
        const Form *field = item_of(source, params, i);
        const Form *var = field;
        if (typed) {
            if (field->kind != F_LIST || field->count != 2) {
                free(sorts);
                return fail(source, field->line, field->column, "a typed rule parameter is ($name SORT)");
            }
            var = item_of(source, field, 0);
            r->variables.parameter_sort = true;
            sorts[i] = tc_sort_form(terms, term_of(source, terms, item_of(source, field, 1), &r->variables, true));
            r->variables.parameter_sort = false;
            if (!sorts[i] || !premise_term_in_scope(terms, sorts[i], i, 0)) {
                free(sorts);
                return fail(source, field->line, field->column, "invalid parameter sort");
            }
        }
        if (var->kind != F_VARIABLE || var->length <= 1 || spelled("$_", var->text, var->length) ||
            scope_index(&r->variables, var->text, var->length) != i) {
            free(sorts);
            return fail(source, var->line, var->column, "expected distinct rule parameters");
        }
        ++r->variables.declared;
    }
    if (!typed) return true;
    TcTerm result[] = {tc_symbol(terms, "result", 6), tc_symbol(terms, "Proof", 5)};
    TcTerm tail = tc_expression(terms, result, 2);
    for (uint32_t i = params->count; i && tail; --i) {
        TcTerm body = tc_binding_form(terms, TC_BINDER_LAMBDA, &tail, 1);
        TcTerm pi[] = {tc_symbol(terms, "Pi", 2), sorts[i - 1], body};
        tail = body ? tc_expression(terms, pi, 3) : 0;
    }
    free(sorts);
    *telescope = tail;
    return tail != 0 || no_memory(source);
}

static bool judgment_rule(Reader *source, TcTerms *terms, TcJudgments *program, const Form *form, bool admission) {
    const Form *written_label = form->count >= 2 ? item_of(source, form, 1) : NULL;
    if (form->count < 4 || (written_label->kind != F_SYMBOL && written_label->kind != F_STRING))
        return fail(source, form->line, form->column, "expected a named rule with an inference bar");
    uint32_t bar = 2;
    while (bar < form->count && !inference_bar(item_of(source, form, bar))) ++bar;
    if (bar == form->count || (!admission && bar != form->count - 2))
        return fail(source, form->line, form->column, "an inference has one conclusion after its bar");
    JudgmentReader r = {.reader = source, .terms = terms, .program = program, .variables.judgment = true};
    tc_call_rule rule = {.admission = admission, .reads_from_entry = admission};
    uint32_t start = admission ? 3 : 2;
    TcTerm telescope = 0;
    if (!admission && start < bar) {
        const Form *params = item_of(source, form, start);
        const Form *first = params->kind == F_LIST && params->count ? item_of(source, params, 0) : NULL;
        if (first && (first->kind == F_VARIABLE || first->kind == F_LIST)) {
            if (!judgment_parameters(&r, params, first->kind == F_LIST, &telescope)) {
                scope_free(&r.variables);
                return false;
            }
            program->check_formation |= telescope != 0;
            program->check_parameters |= telescope != 0;
            ++start;
        }
    }
    bool ok = true;
    if (admission) {
        const Form *command = admission_command(source, form);
        if (!command) ok = false;
        else {
            rule.judgment = judgment_mode(program, item_of(source, command, 0));
            rule.input = judgment_arguments(&r, command, 1, command->count - 1);
            rule.output = judgment_arguments(&r, form, bar + 1, form->count - bar - 1);
            ok = (rule.input && rule.output) || no_memory(source);
        }
    } else {
        const Form *head = item_of(source, form, bar + 1);
        uint32_t mode = head->kind == F_LIST && head->count ? judgment_mode(program, item_of(source, head, 0)) : UINT32_MAX;
        if (mode == UINT32_MAX || program->modes[mode].provider || program->modes[mode].command)
            ok = fail(source, head->line, head->column, "conclusion names no declared judgment");
        else if (program->modes[mode].observation != JUDGMENT_RULES)
            ok = fail(source, head->line, head->column, "a computed judgment is defined by its declared computation");
        else {
            rule.judgment = mode;
            ok = judgment_signature(&r, head, mode, &rule.input, &rule.output);
        }
    }
    TcSpelling result_names = r.tuple_names;
    r.input_names = 0;
    for (uint32_t i = start; ok && i < bar; ++i) {
        const Form *premise = item_of(source, form, i);
        if (!admission || !form_head(source, premise, "take")) {
            ok = judgment_goal(&r, premise);
            continue;
        }
        if (r.ngoals != rule.ntakes) {
            ok = fail(source, premise->line, premise->column, "take premises precede other admission premises");
            break;
        }
        for (uint32_t j = 1; ok && j < premise->count; ++j) {
            tr_term term = judgment_term(&r, item_of(source, premise, j));
            ok = term && judgment_add_goal(&r, (tc_call_goal){.kind = TC_CALL_READ, .as.read = {TR_SPACE_DEFAULT, term}});
            if (ok) ++rule.ntakes;
            else no_memory(source);
        }
    }
    if (ok) {
        tc_call_rule *rules = judgment_grow(program->rules, program->nrules, &program->rule_cap, sizeof(*rules));
        if (rules) program->rules = rules;
        JudgmentRuleInfo *info = judgment_grow(program->rule_info, program->nrules,
                                               &program->info_cap, sizeof(*info));
        if (info) program->rule_info = info;
        size_t length = written_label->end - written_label->begin;
        char *label = rules && info ? malloc(length + 1) : NULL;
        uint32_t locals = r.variables.count;
        tr_term *names = locals ? calloc(locals, sizeof(*names)) : NULL;
        ok = label && (!locals || names);
        for (uint32_t i = 0; ok && i < locals; ++i) {
            /* The lexical variable token includes its leading $. */
            names[i] = tr_string(program->context, r.variables.name[i] + 1, r.variables.length[i] - 1);
            ok = names[i] != TR_NONE;
        }
        if (ok) {
            memcpy(label, source->text + written_label->begin, length);
            label[length] = 0;
            rule.locals = locals;
            rule.parameters = r.variables.declared;
            rule.local_depths = r.variables.levels;
            rule.fresh_parents = r.variables.parents;
            rule.fresh = r.fresh;
            rule.goals = r.goals;
            rule.ngoals = r.ngoals;
            program->rules[program->nrules] = rule;
            program->rule_info[program->nrules++] = (JudgmentRuleInfo){label, names, telescope,
                result_names, r.request_names, r.scope_names, r.collection_names};
            r.variables.levels = NULL;
            r.variables.parents = NULL;
            r.goals = NULL;
            r.ngoals = 0;
        } else {
            free(label);
            free(names);
            no_memory(source);
        }
    }
    judgment_goals_free(r.goals, r.ngoals);
    scope_free(&r.variables);
    free(r.changes);
    return ok;
}

/* Full calls and ordered proof citations share the same projection. */
static bool judgment_split(Reader *r, const TcTerms *terms, tr_ctx *context, const JudgmentMode *mode,
                           tr_term tuple, tr_term *input, tr_term *output) {
    uint32_t count = mode->inputs + mode->outputs;
    if (!tuple || tr_term_kind(context, tuple) != TR_APP || tr_term_arity(context, tuple) != count) return false;
    tr_term small[16];
    tr_term *arguments = count <= 16 ? small : calloc(count, sizeof(*arguments));
    if (!arguments) return r ? no_memory(r) : false;
    for (uint32_t i = 0; i < count; ++i)
        arguments[judgment_port_position(terms, mode, i)] = tr_term_arg(context, tuple, i);
    *input = tr_app(context, tr_symbol(context, "arguments", mode->inputs), arguments);
    *output = tr_app(context, tr_symbol(context, "arguments", mode->outputs), arguments + mode->inputs);
    if (arguments != small) free(arguments);
    return *input && *output;
}

static bool receipt_context(Reader *r, TcTerms *terms, TcJudgments *program, const Form *context,
                            const tc_assumption **entries, size_t *count);

/* A proof obligation has four input ports and one possible reply, the
 * empty tuple. Its judgment number follows the declared modes. */
static const JudgmentMode *judgment_interface(const TcJudgments *program, uint32_t mode) {
    static const JudgmentMode proof = {.name = "prove", .inputs = 4};
    if (mode == JUDGMENT_BINDING) return NULL;
    if (mode == program->nmodes && program->proofs) return &proof;
    return mode < program->nmodes ? &program->modes[mode] : NULL;
}

/* Both the concrete reader and the in-memory interface pass the arguments
 * in declaration order. The mode alone chooses the input and output ports. */
static bool judgment_closed_tuple(tr_ctx *context, tr_term tuple, bool open) {
    uint32_t names = 0;
    return tuple && tr_term_closed_scope(context, tuple, &names) && (open || !names);
}

static bool judgment_call_signature(const JudgmentMode *signature, uint64_t count) {
    return signature && !signature->provider && !signature->command &&
        count == (uint64_t)signature->inputs + signature->outputs;
}

static bool judgment_call_terms(Reader *source, TcTerms *terms, TcJudgments *program,
                                const JudgmentMode *signature, tr_term tuple, TcSpelling names,
                                JudgmentConclusion *claim, TcSpelling *input_names) {
    if (!judgment_split(source, terms, program->context, signature, tuple, &claim->input, &claim->output))
        return false;
    if (input_names && names && signature->inputs) {
        TcSpelling *ports = calloc((size_t)signature->inputs + 1, sizeof *ports);
        if (!ports) return source ? no_memory(source) : false;
        for (uint32_t i = 0; i < signature->inputs + signature->outputs; ++i) {
            uint32_t j = judgment_port_position(terms, signature, i);
            if (j < signature->inputs) ports[j+1] = tc_spell_child(terms, names, i+1);
        }
        *input_names = tc_spell(terms, 0, NULL, 0, ports, signature->inputs+1);
        free(ports);
    }
    return true;
}

static bool judgment_closed_call(TcJudgments *program, const JudgmentConclusion *claim, bool open) {
    return judgment_closed_tuple(program->context, claim->input, open) &&
           judgment_closed_tuple(program->context, claim->output, open);
}

static bool judgment_full(Reader *source, TcTerms *terms, TcJudgments *program, const Form *call,
                          bool open, JudgmentConclusion *claim, TcSpelling *input_names) {
    uint32_t mode = judgment_call_mode(source, program, call);
    bool proof = mode == program->nmodes;
    program->proofs |= proof;
    program->check_formation |= proof;
    const JudgmentMode *signature = judgment_interface(program, mode);
    if (!signature || signature->provider || signature->command)
        return fail(source, call->line, call->column, "expected a declared judgment");
    if (!judgment_call_signature(signature, call->count - 1))
        return fail(source, call->line, call->column, "a full judgment needs all arguments in declaration order");
    JudgmentReader r = {.reader = source, .terms = terms, .program = program,
                        .variables.judgment = true, .variables.receipt_names = open};
    claim->mode = mode;
    bool ok;
    if (proof) ok = judgment_proof_signature(&r, call, &claim->input, &claim->output);
    else {
        tr_term tuple = judgment_arguments(&r, call, 1, call->count - 1);
        ok = judgment_call_terms(source, terms, program, signature, tuple, r.tuple_names,
                                 claim, input_names);
    }
    bool closed = ok && !r.variables.count && judgment_closed_call(program, claim, open);
    scope_free(&r.variables);
    return closed || fail(source, call->line, call->column, "a full judgment needs closed arguments");
}

static bool judgment_enqueue(Reader *source, TcJudgments *program, JudgmentQuery query) {
    JudgmentQuery *queries = judgment_grow(program->queries, program->nqueries, &program->query_cap, sizeof(*queries));
    if (!queries) return no_memory(source);
    program->queries = queries;
    queries[program->nqueries++] = query;
    return true;
}

static bool judgment_enqueue_open(Reader *source, TcTerms *terms, TcJudgments *program,
                                  const Form *form, JudgmentQuery query) {
    program->check_formation = true;
    query.open = true;
    if (!receipt_context(source, terms, program, item_of(source, form, 1),
                         &query.context, &query.ncontext)) {
        free((void *)query.context);
        return fail(source, form->line, form->column, "invalid declaration context");
    }
    if (judgment_enqueue(source, program, query)) return true;
    free((void *)query.context);
    return false;
}

static bool judgment_form_term(Reader *source, TcTerms *terms, TcJudgments *program, const Form *form) {
    if (form->count != 4)
        return fail(source, form->line, form->column, "form-term takes a context, sort and term");
    JudgmentReader r = {.reader = source, .terms = terms, .program = program,
                        .variables.judgment = true, .variables.receipt_names = true};
    tr_term sort = judgment_term(&r, item_of(source, form, 2));
    tr_term value = judgment_term(&r, item_of(source, form, 3));
    uint32_t names;
    bool closed = sort && value && !r.variables.count &&
        tr_term_closed_scope(program->context, sort, &names) &&
        tr_term_closed_scope(program->context, value, &names);
    scope_free(&r.variables);
    if (!closed) return fail(source, form->line, form->column, "form-term needs a closed sort and value");
    return judgment_enqueue_open(source, terms, program, form, (JudgmentQuery){
        .form_only = true, .mode = JUDGMENT_BINDING, .input = value, .expected = sort});
}

static bool judgment_query(Reader *source, TcTerms *terms, TcJudgments *program, const Form *form, bool publish) {
    bool form_only = form_head(source, form, "form-judgment") || form_head(source, form, "form-sequent");
    bool open = form_head(source, form, "derive-sequent") || form_head(source, form, "form-sequent");
    bool derive = form_head(source, form, "derive") || (open && !form_only);
    uint32_t position = open ? 2 : 1;
    if (open && (form->count <= position || item_of(source, form, position)->kind != F_LIST))
        return fail(source, form->line, form->column, "a sequent needs a context and a full judgment");
    /* A trailing observation can follow a complete query. A term with
     * the same spelling in one of the input positions remains data. */
    Form original = *form;
    bool shared = false;
    if (derive && form->count > position + 1) {
        const Form *last = item_of(source, form, form->count - 1);
        const Form *first = item_of(source, form, position);
        uint32_t mode = judgment_mode(program, first);
        if (form_head(source, last, "shared") && last->count == 1 &&
            (first->kind == F_LIST || (mode != UINT32_MAX && form->count - 2 > program->modes[mode].inputs))) {
            shared = true;
            --original.count;
            form = &original;
        }
    }
    size_t rank = 0;
    if (derive && form->count > position + 1 && item_of(source, form, position)->kind == F_LIST) {
        const Form *option = item_of(source, form, form->count - 1);
        if (form_head(source, option, "proofs")) {
            if (!read_proof_rank(source, option, &rank)) return false;
            --original.count;
            form = &original;
        }
    }
    if (!publish && form->count > position && item_of(source, form, position)->kind == F_LIST) {
        JudgmentConclusion claim;
        TcSpelling input_names = 0;
        if (!judgment_full(source, terms, program, item_of(source, form, position), open, &claim, &input_names))
            return false;
        tr_term candidates = TR_NONE;
        if (form->count != position + 1) {
            const Form *hint = item_of(source, form, position + 1);
            if (!derive || form->count != position + 2 || !form_head(source, hint, "suggest") || hint->count < 2)
                return fail(source, hint->line, hint->column, "only derive accepts (suggest TERM ...) after a full judgment");
            /* A printed @N denotes a generative name. Candidate values
             * are closed before any of the rule's names are opened. */
            JudgmentReader r = {.reader = source, .terms = terms, .program = program,
                                .variables.judgment = true, .variables.receipt_names = true};
            candidates = judgment_arguments(&r, hint, 1, hint->count - 1);
            bool closed = !r.variables.count && judgment_closed_tuple(program->context, candidates, false);
            scope_free(&r.variables);
            if (!closed) return fail(source, hint->line, hint->column, "suggested terms must be closed");
        }
        JudgmentQuery query = {.mode = claim.mode, .input = claim.input, .expected = claim.output,
                               .input_names = input_names,
                               .derive = derive, .form_only = form_only,
                               .candidates = candidates, .shared = shared, .rank = rank};
        return open ? judgment_enqueue_open(source, terms, program, form, query)
                    : judgment_enqueue(source, program, query);
    }
    if (form_only) return fail(source, form->line, form->column, "form-judgment needs a full judgment");
    uint32_t mode = form->count >= 2 ? judgment_mode(program, item_of(source, form, 1)) : UINT32_MAX;
    if (mode == UINT32_MAX || program->modes[mode].provider || program->modes[mode].command != publish)
        return fail(source, form->line, form->column, "expected a declared judgment or command and its input arguments");
    JudgmentMode signature = program->modes[mode];
    uint32_t arguments = form->count - 2;
    const Form *expected = NULL;
    if (arguments != signature.inputs) {
        if (publish || arguments != signature.inputs + 1 ||
            !form_head(source, (expected = item_of(source, form, form->count - 1)), "out") ||
            expected->count - 1 != signature.outputs)
            return fail(source, form->line, form->column, "query needs its input arguments and may specify (out OUTPUT ...)");
    }
    JudgmentReader r = {.reader = source, .terms = terms, .program = program, .variables.judgment = true};
    tr_term input = judgment_arguments(&r, form, 2, signature.inputs);
    TcSpelling input_names = r.tuple_names;
    /* A judgment without output ports has exactly one possible reply.
     * Its short spelling fixes that tuple just as a full claim does. */
    bool exact = expected || (!publish && !signature.outputs);
    tr_term output = expected ? judgment_arguments(&r, expected, 1, signature.outputs) :
                     exact ? tr_app(program->context, tr_symbol(program->context, "arguments", 0), NULL) : TR_NONE;
    uint32_t names = 0;
    bool closed = input && !r.variables.count && tr_term_closed_scope(program->context, input, &names) && !names &&
        (!exact || (output && tr_term_closed_scope(program->context, output, &names) && !names));
    scope_free(&r.variables);
    if (!closed) return fail(source, form->line, form->column, "query inputs and expected outputs must be closed");
    return judgment_enqueue(source, program, (JudgmentQuery){.mode = mode, .input = input, .input_names = input_names,
                                                             .expected = output, .derive = derive, .shared = shared});
}

static bool receipt_count(const Form *form, uint64_t maximum, uint64_t *value) {
    if (form->kind != F_INTEGER || form->value < 0 || (uint64_t)form->value > maximum) return false;
    *value = (uint64_t)form->value;
    return true;
}

/* Positions in a shared receipt are one based and local to this derivation.
 * The table grows after each definition, so every edge points backwards.
 * The term universe retains sharing across all later operand reads. */
static tr_term receipt_reference(ReceiptTable *table, const Form *form) {
    uint64_t slot;
    if (!receipt_count(form, table->count, &slot) || !slot) return TR_NONE;
    ReceiptCell *cell = &table->cells[slot - 1];
    cell->used = true;
    return cell->value;
}

static tr_term receipt_term_entry(Reader *r, tr_ctx *context, ReceiptTable *table, const Form *form) {
    if (form->kind == F_INTEGER) return tr_code(context, form->value);
    if (form->kind == F_BIG_INTEGER) return tr_number(context, form->text, form->length);
    if (form->kind == F_STRING) return tr_string(context, word_text(r, form), form->length);
    if (form->kind != F_LIST || form->count < 2) return TR_NONE;
    const Form *value = item_of(r, form, 1);
    uint64_t index;
    if (form->count == 2) {
        if (form_head(r, form, "name"))
            return receipt_count(value, UINT32_MAX - 1u, &index) ? tr_name(context, (uint32_t)index) : TR_NONE;
        if (form_head(r, form, "bound"))
            return receipt_count(value, INT64_MAX, &index) ? tr_bvar(context, index) : TR_NONE;
        if (form_head(r, form, "lam")) {
            tr_term body = receipt_reference(table, value);
            return body ? tr_lam(context, body) : TR_NONE;
        }
    }
    if (!form_head(r, form, "app") || value->kind != F_STRING) return TR_NONE;
    const char *text = word_text(r, value);
    if (!value->length || memchr(text, 0, value->length)) return TR_NONE;
    char *head = malloc(value->length + 1);
    if (!head) { no_memory(r); return TR_NONE; }
    memcpy(head, text, value->length);
    head[value->length] = 0;
    uint32_t arity = form->count - 2;
    tr_term local[16], *args = arity <= 16 ? local : calloc(arity, sizeof(*args));
    tr_term term = TR_NONE;
    if (!args) no_memory(r);
    else {
        uint32_t i = 0;
        for (; i < arity; ++i) {
            args[i] = receipt_reference(table, item_of(r, form, i + 2));
            if (!args[i]) break;
        }
        if (i == arity) term = tr_app(context, tr_symbol(context, head, arity), args);
    }
    if (args != local) free(args);
    free(head);
    return term;
}

static bool receipt_terms(Reader *r, tr_ctx *context, const Form *first, ReceiptTable *table) {
    table->cells = calloc(first->count, sizeof(*table->cells));
    if (!table->cells) return no_memory(r);
    for (uint32_t i = 1; i < first->count; ++i) {
        const Form *entry = item_of(r, first, i);
        tr_term value = receipt_term_entry(r, context, table, entry);
        if (!value) {
            free(table->cells);
            return fail(r, entry->line, entry->column, "invalid term or forward reference in shared derivation");
        }
        table->cells[table->count++].value = value;
    }
    return true;
}

static bool receipt_finish(Reader *r, const Form *first, ReceiptTable *table, bool valid) {
    for (uint32_t i = 0; valid && i < table->count; ++i)
        if (!table->cells[i].used) valid = fail(r, first->line, first->column, "unused term in shared derivation");
    free(table->cells);
    return valid;
}

static bool read_shared_claim(Reader *r, TcTerms *terms, const Form *form, TcTerm *claim) {
    if (form->count != 3 || !form_head(r, item_of(r, form, 1), "terms"))
        return fail(r, form->line, form->column, "expected (shared (terms ...) ROOT)");
    const Form *first = item_of(r, form, 1);
    tr_ctx *context = tr_ctx_on_heads(terms);
    ReceiptTable table = {0};
    bool valid = receipt_terms(r, context, first, &table);
    if (valid) {
        tr_term root = receipt_reference(&table, item_of(r, form, 2));
        uint32_t names;
        valid = root && tr_term_closed_scope(context, root, &names) && !names;
        if (!valid) fail(r, form->line, form->column, "a shared proof needs one closed root");
        valid = receipt_finish(r, first, &table, valid);
        if (valid && !(*claim = tr_value_written(context, root))) valid = no_memory(r);
    }
    tr_ctx_free(context);
    return valid;
}

static tr_term receipt_operand(Reader *r, TcJudgments *program, const Form *form, TcOperandUse use) {
    if (program->reading_terms) return receipt_reference(program->reading_terms, form);
    /* A submitted term has the same object syntax as the question.
     * Parsing it again as solver notation loses singleton applications
     * and bypasses the selected language's literal reading. */
    Scope scope = {.receipt_names = true, .receipt_binders = true, .operand_use = use};
    TcTerm value = term_of(r, r->terms, form, &scope, false);
    bool closed = value && !scope.count;
    scope_free(&scope);
    return closed ? tr_term_of(program->context, value) : TR_NONE;
}

static tr_term receipt_term(Reader *r, TcJudgments *program, const Form *form) {
    return receipt_operand(r, program, form, TC_KEEP_SYNTAX);
}

/* The positional argument list of the proof judgment contains one
 * sort annotation and three written operands. A named argument can
 * live in a shared table, so replace only the chosen use of its sort. */
static tr_term receipt_sort(Reader *r, TcJudgments *program, tr_term written) {
    if (!written) return TR_NONE;
    TcTerm sort = tr_operand_written(program->context, written);
    TcTerm normalized = sort_annotation(r->terms, sort);
    if (!normalized) return TR_NONE;
    return sort == normalized ? written : tr_operand_of(program->context, normalized);
}

static tr_term receipt_proof_input(Reader *r, TcJudgments *program, tr_term input) {
    tr_ctx *context = program->context;
    if (!input || tr_term_kind(context, input) != TR_APP || tr_term_arity(context, input) != 4 ||
        strcmp(tr_symbol_name(context, tr_term_symbol(context, input)), "arguments")) return input;
    tr_term fields[4];
    for (uint32_t i = 0; i < 4; ++i) fields[i] = tr_term_arg(context, input, i);
    tr_term sort = receipt_sort(r, program, fields[0]);
    if (!sort || sort == fields[0]) return sort ? input : TR_NONE;
    fields[0] = sort;
    return tr_app(context, tr_term_symbol(context, input), fields);
}

/* A positional sequent is written in declaration order. The receiving mode
 * chooses how to split it into operands and results for replay. */
static bool receipt_ports(Reader *r, const TcTerms *terms, TcJudgments *program, uint32_t judgment,
                          const Form *given, const Form *returned, TcOperandUse use,
                          tr_term *input, tr_term *output) {
    if (returned) {
        bool data = judgment < program->nmodes;
        *input = receipt_operand(r, program, given, data ? use : TC_KEEP_SYNTAX);
        *output = receipt_operand(r, program, returned, data ? TC_VALUE : TC_KEEP_SYNTAX);
        if (judgment == program->nmodes) *input = receipt_proof_input(r, program, *input);
        return *input && *output;
    }
    if (judgment >= program->nmodes || !form_head(r, given, "arguments")) return false;
    const JudgmentMode *mode = &program->modes[judgment];
    if (!mode->telescope && !mode->sorts) return false;
    uint32_t count = mode->inputs + mode->outputs;
    if (given->count - 1 != count) return false;
    if (!program->reading_terms)
        return judgment_split(r, terms, program->context, mode, receipt_operand(r, program, given, use), input, output);
    tr_term *values = calloc(count ? count : 1, sizeof(*values));
    if (!values) return no_memory(r);
    bool ok = true;
    for (uint32_t i = 0; i < count; ++i) {
        values[i] = receipt_reference(program->reading_terms, item_of(r, given, i + 1));
        if (!values[i]) { ok = false; break; }
    }
    if (ok) {
        tr_term tuple = tr_app(program->context, tr_symbol(program->context, "arguments", count), values);
        ok = judgment_split(r, terms, program->context, mode, tuple, input, output);
    }
    free(values);
    return ok;
}

static bool receipt_named_judgment(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form,
                                    uint32_t mode, tr_term *input, tr_term *output) {
    JudgmentReader reader = {.reader = r, .terms = terms, .program = program, .variables.receipt_names = true};
    bool ok = judgment_signature(&reader, form, mode, input, output) && !reader.variables.count;
    scope_free(&reader.variables);
    return ok;
}

static bool receipt_context(Reader *r, TcTerms *terms, TcJudgments *program, const Form *context,
                            const tc_assumption **entries, size_t *count) {
    if (!form_head(r, context, "context")) return false;
    if (context->count == 1) return true;
    tc_assumption *assumptions = calloc(context->count - 1, sizeof(*assumptions));
    if (!assumptions) return no_memory(r);
    *entries = assumptions;
    *count = context->count - 1;
    for (uint32_t i = 1; i < context->count; ++i) {
        const Form *entry = item_of(r, context, i);
        if (form_head(r, entry, "binding") && entry->count == 3 && program->check_formation) {
            tr_term name = receipt_term(r, program, item_of(r, entry, 1));
            /* The domain may be an object supplied to the inference.
             * Keep the instance that open_premise put in the context,
             * including a nullary application such as ("Prop"). */
            tr_term sort = receipt_term(r, program, item_of(r, entry, 2));
            if (!name || !sort || tr_term_kind(program->context, name) != TR_NAME) return false;
            assumptions[i - 1] = (tc_assumption){JUDGMENT_BINDING, JUDGMENT_BINDING, name, sort};
            continue;
        }
        if (form_head(r, entry, "given") && entry->count == 2) {
            const Form *given = item_of(r, entry, 1);
            if (given->kind != F_LIST || !given->count) return false;
            uint32_t family = judgment_family(program, item_of(r, given, 0));
            if (family == UINT32_MAX) return false;
            uint32_t mode = program->families[family].mode;
            tr_term input, output;
            if (!receipt_named_judgment(r, terms, program, given, mode, &input, &output)) return false;
            assumptions[i - 1] = (tc_assumption){family, mode, input, output};
            continue;
        }
        uint64_t family, judgment;
        if (!form_head(r, entry, "hypothesis") || (entry->count != 4 && entry->count != 5) ||
            !receipt_count(item_of(r, entry, 1), UINT32_MAX, &family) || family >= program->nfamilies ||
            !receipt_count(item_of(r, entry, 2), program->nmodes + program->nlemmas, &judgment) ||
            program->families[family].mode != judgment)
            return false;
        tr_term input, output;
        if (!receipt_ports(r, terms, program, (uint32_t)judgment, item_of(r, entry, 3),
                           entry->count == 5 ? item_of(r, entry, 4) : NULL, TC_VALUE, &input, &output)) return false;
        assumptions[i - 1] = (tc_assumption){(uint32_t)family, (uint32_t)judgment, input, output};
    }
    return true;
}

static bool receipt_sequent(Reader *r, TcTerms *terms, TcJudgments *program,
                            const Form *form, TcOperandUse use, tc_call_evidence *node) {
    uint64_t mode;
    if (!form_head(r, form, "sequent") || (form->count != 4 && form->count != 5) ||
        !receipt_count(item_of(r, form, 1), program->nmodes + program->nlemmas, &mode)) return false;
    node->judgment = (uint32_t)mode;
    return receipt_ports(r, terms, program, node->judgment, item_of(r, form, 2),
                         form->count == 5 ? item_of(r, form, 3) : NULL, use, &node->input, &node->output) &&
        receipt_context(r, terms, program, item_of(r, form, form->count - 1), &node->context, &node->ncontext);
}

static bool judgment_parameter_conclusion(Reader *r, TcTerms *terms, TcJudgments *program,
                                          const Form *form, tc_call_evidence *claim) {
    if (form->kind != F_LIST || !form->count) return false;
    if (form_head(r, form, "sequent")) {
        const Form *scope = item_of(r, form, form->count - 1);
        return form_head(r, scope, "context") && scope->count == 1 &&
               receipt_sequent(r, terms, program, form, TC_VALUE, claim);
    }
    claim->judgment = judgment_call_mode(r, program, form);
    return claim->judgment != UINT32_MAX &&
        receipt_named_judgment(r, terms, program, form, claim->judgment, &claim->input, &claim->output);
}

static bool receipt_instance(Reader *r, TcJudgments *program, const Form *site, tc_call_evidence *node) {
    uint64_t index;
    bool applied = form_head(r, site, "instance");
    if (applied && site->count < 3) return false;
    if (!receipt_count(applied ? item_of(r, site, 1) : site, SIZE_MAX, &index)) return false;
    node->rule = (size_t)index;
    if (!applied) return true;
    node->nbindings = site->count - 2;
    node->bindings = calloc(node->nbindings, sizeof(*node->bindings));
    if (!node->bindings) return no_memory(r);
    for (uint32_t i = 2; i < site->count; ++i) {
        const Form *entry = item_of(r, site, i);
        if (entry->kind != F_LIST || entry->count != 2) return false;
        const Form *key = item_of(r, entry, 0);
        uint64_t slot;
        if (key->kind == F_STRING && node->rule < program->nrules) {
            tr_term name = tr_string(program->context, word_text(r, key), key->length);
            const JudgmentRuleInfo *info = &program->rule_info[node->rule];
            uint32_t locals = program->rules[node->rule].locals;
            slot = locals;
            for (uint32_t j = 0; j < locals; ++j) {
                if (info->names[j] != name) continue;
                if (slot != locals) return false;
                slot = j;
            }
            if (slot == locals) return false;
        } else if (!receipt_count(key, UINT32_MAX, &slot)) return false;
        tr_term value = receipt_term(r, program, item_of(r, entry, 1));
        if (!value) return false;
        node->bindings[i - 2] = (tc_call_binding){(uint32_t)slot, value};
    }
    return true;
}

static bool receipt_parents(Reader *r, const Form *parents, tc_call_evidence *node) {
    if (!form_head(r, parents, "parents")) return false;
    node->nparents = parents->count - 1;
    if (node->nparents && !(node->parents = calloc(node->nparents, sizeof(*node->parents)))) return no_memory(r);
    for (uint32_t i = 1; i < parents->count; ++i) {
        uint64_t cited;
        if (!receipt_count(item_of(r, parents, i), SIZE_MAX, &cited) || !cited) return false;
        node->parents[i - 1] = (size_t)cited;
    }
    return true;
}

static bool receipt_inference(Reader *r, TcJudgments *program, const Form *form, tc_call_evidence *node) {
    uint64_t first, fresh;
    if (form->count != 7 || !receipt_instance(r, program, item_of(r, form, 2), node)) return false;
    const Form *opening = item_of(r, form, 3);
    const Form *parents = item_of(r, form, 4);
    const Form *reads = item_of(r, form, 5);
    const Form *members = item_of(r, form, 6);
    if (!form_head(r, opening, "fresh") || opening->count != 3 ||
        !receipt_count(item_of(r, opening, 1), UINT32_MAX, &first) ||
        !receipt_count(item_of(r, opening, 2), UINT32_MAX, &fresh) ||
        !receipt_parents(r, parents, node) || !form_head(r, reads, "reads") || !form_head(r, members, "members"))
        return false;
    node->first_name = (uint32_t)first;
    node->nfresh = (uint32_t)fresh;
    node->nreads = reads->count - 1;
    node->nmember_reads = members->count - 1;
    if (node->nreads && !(node->reads = calloc(node->nreads, sizeof(*node->reads)))) return no_memory(r);
    if (node->nmember_reads && !(node->member_reads = calloc(node->nmember_reads, sizeof(*node->member_reads))))
        return no_memory(r);
    for (uint32_t i = 1; i < reads->count; ++i) {
        uint64_t cited;
        if (!receipt_count(item_of(r, reads, i), UINT64_MAX, &cited)) return false;
        node->reads[i - 1] = cited;
    }
    for (uint32_t i = 1; i < members->count; ++i) {
        uint64_t position;
        if (!receipt_count(item_of(r, members, i), UINT32_MAX, &position)) return false;
        node->member_reads[i - 1].position = (uint32_t)position;
    }
    return true;
}

static bool receipt_node(Reader *r, TcTerms *terms, TcJudgments *program,
                          const Form *form, tc_call_evidence *node) {
    if (form->kind != F_LIST || form->count < 3) return false;
    bool inference = form_head(r, form, "inference");
    TcOperandUse use = inference ? TC_INFERENCE_SUBJECT : TC_VALUE;
    if (!receipt_sequent(r, terms, program, item_of(r, form, 1), use, node)) return false;
    if (inference) return receipt_inference(r, program, form, node);
    uint64_t position;
    if (!receipt_count(item_of(r, form, 2), SIZE_MAX, &position)) return false;
    if (form_head(r, form, "assumption") && form->count == 3 && position) {
        node->assumed = true;
        node->rule = TC_CALL_ASSUMED;
        node->assumption = (size_t)position;
        return true;
    }
    if (form_head(r, form, "computed") && (form->count == 4 || form->count == 5)) {
        if (form->count == 5 && !receipt_parents(r, item_of(r, form, 4), node)) return false;
        const Form *proof = item_of(r, form, 3);
        Scope scope = {.receipt_names = form_head(r, proof, "witness"),
                       .receipt_binders = !r->binder && form_head(r, proof, "scope")};
        TcTerm claim = term_of(r, terms, proof, &scope, false);
        scope_free(&scope);
        node->rule = (size_t)position;
        node->produced = claim ? tr_code(program->context, claim) : TR_NONE;
        return node->produced != TR_NONE;
    }
    return false;
}

static bool receipt_derivation(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form,
                               tc_call_evidence **nodes, size_t *count) {
    if (!form_head(r, form, "derivation") || form->count < 2)
        return fail(r, form->line, form->column, "expected a rooted derivation");
    const Form *first = item_of(r, form, 1);
    bool shared = form_head(r, first, "terms");
    uint32_t start = shared ? 2 : 1;
    if (form->count <= start) return fail(r, form->line, form->column, "a derivation needs a root");
    *nodes = calloc(form->count - start, sizeof(**nodes));
    if (!*nodes) return no_memory(r);
    *count = form->count - start;
    ReceiptTable table = {0};
    if (shared) {
        if (!receipt_terms(r, program->context, first, &table)) return false;
        program->reading_terms = &table;
    }
    bool valid = true;
    for (uint32_t i = start; i < form->count; ++i) {
        const Form *node = item_of(r, form, i);
        if (!receipt_node(r, terms, program, node, &(*nodes)[i - start])) {
            valid = fail(r, node->line, node->column, "invalid derivation node");
            break;
        }
    }
    program->reading_terms = NULL;
    if (nodes == &program->receipt) program->shared_receipt = shared;
    return receipt_finish(r, first, &table, valid);
}

static bool judgment_read_lemma(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form,
                                bool parameter) {
    bool shape = parameter ? form->count == 5 || form->count == 6 : form->count == 4;
    const Form *name = shape ? item_of(r, form, 1) : NULL;
    uint64_t captures = 0;
    if (!name || name->kind != F_SYMBOL || judgment_lemma_mode(program, name) != UINT32_MAX ||
        (uint64_t)program->nmodes + program->nlemmas + 1 >= UINT32_MAX)
        return fail(r, form->line, form->column, "lemma needs a new name, a context, and a derivation");
    if (parameter && (judgment_family(program, name) != UINT32_MAX || program->nfamilies == UINT32_MAX ||
                      !receipt_count(item_of(r, form, 2), UINT32_MAX, &captures)))
        return fail(r, form->line, form->column, "parameter needs a new family with a capture count");
    JudgmentLemma *lemmas = judgment_grow(program->lemmas, program->nlemmas, &program->lemma_cap, sizeof(*lemmas));
    if (!lemmas) return no_memory(r);
    program->lemmas = lemmas;
    JudgmentLemma *lemma = &lemmas[program->nlemmas];
    *lemma = (JudgmentLemma){.name = judgment_word(name), .parameter = parameter, .captures = (uint32_t)captures};
    program->check_formation = true;
    const Form *context = item_of(r, form, parameter ? 3 : 2);
    bool ok = lemma->name && receipt_context(r, terms, program, context, &lemma->context, &lemma->ncontext);
    tc_call_evidence claim = {0};
    if (ok && parameter) ok = judgment_parameter_conclusion(r, terms, program, item_of(r, form, 4), &claim);
    if (ok && (!parameter || form->count == 6))
        ok = receipt_derivation(r, terms, program, item_of(r, form, parameter ? 5 : 3), &lemma->body, &lemma->count);
    uint32_t mode = (uint32_t)(program->nmodes + program->nlemmas + 1);
    ++program->nlemmas;
    if (!ok) return fail(r, form->line, form->column, "invalid lemma declaration");
    const tc_call_evidence *root = lemma->body ? &lemma->body[lemma->count - 1] : &claim;
    if (parameter && (root->judgment != claim.judgment || root->input != claim.input || root->output != claim.output))
        return fail(r, form->line, form->column, "the supplied body has a different conclusion");
    if (root->judgment > program->nmodes ||
        (root->judgment < program->nmodes && (program->modes[root->judgment].provider ||
                                              program->modes[root->judgment].command)))
        return fail(r, form->line, form->column, "the lemma needs an ordinary or exact conclusion");
    lemma->conclusion = (JudgmentConclusion){root->judgment, root->input, root->output};
    for (size_t i = 0; i < lemma->ncontext; ++i)
        lemma->parameters += lemma->context[i].family == JUDGMENT_BINDING;
    if (lemma->captures > lemma->parameters)
        return fail(r, form->line, form->column, "the proof parameter captures more variables than its telescope supplies");
    program->proofs |= root->judgment == program->nmodes;
    for (size_t i = 0; i < lemma->count; ++i)
        program->proofs |= lemma->body[i].judgment == program->nmodes;
    if (parameter) {
        JudgmentFamily *families = judgment_grow(program->families, program->nfamilies, &program->family_cap,
                                                  sizeof(*families));
        if (!families) return no_memory(r);
        program->families = families;
        char *label = judgment_word(name);
        if (!label) return no_memory(r);
        program->families[program->nfamilies++] = (JudgmentFamily){label, mode};
    }
    return true;
}

static bool judgment_read_derivation(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form,
                                      bool open) {
    uint32_t position = open ? 2 : 1;
    const Form *observation = form->count == position + 2 ? item_of(r, form, position + 1) : NULL;
    bool observing = observation && form_head(r, observation, "instances");
    bool citations = observing && observation->count >= 4 &&
                     is_word(r, item_of(r, observation, 3), "citations");
    bool occurrences = false, selections = false;
    TcTerm constructors = 0;
    uint32_t computation_fields = citations ? citation_fields(r, observation, 4, &occurrences, &selections,
                                                             &constructors) : 3;
    bool definitions = observing && observation->count == computation_fields + 1 &&
                       is_word(r, item_of(r, observation, computation_fields), "definitions");
    bool computations = observing && (observation->count == computation_fields || definitions) &&
                        is_word(r, item_of(r, observation, 2), "computations");
    bool premise_scopes = observing && (observation->count == 2 || computations) &&
                          is_word(r, item_of(r, observation, 1), "scopes");
    bool instances = observing && (observation->count == 1 || premise_scopes);
    bool pinned = observation && form_head(r, observation, "conclusion") && observation->count == 2;
    const Form *derivation = form->count == position + 1 || instances || pinned ? item_of(r, form, position) : NULL;
    if (program->receipt || !derivation)
        return fail(r, form->line, form->column, open ?
                    "read-sequent needs a context and a derivation" : "read-judgment needs a derivation");
    if (pinned && !judgment_full(r, terms, program, item_of(r, observation, 1), open, &program->expected_root, NULL))
        return false;
    if (form_head(r, derivation, "with-lemmas")) {
        if (derivation->count < 2) return fail(r, derivation->line, derivation->column, "expected a derivation");
        for (uint32_t i = 1; i < derivation->count - 1; ++i) {
            const Form *body = item_of(r, derivation, i);
            bool parameter = form_head(r, body, "parameter");
            if ((!parameter && !form_head(r, body, "lemma")) || (parameter && body->count != 6))
                return fail(r, body->line, body->column, "the certificate needs a supplied proof body");
            if (!judgment_read_lemma(r, terms, program, body, parameter)) return false;
        }
        derivation = item_of(r, derivation, derivation->count - 1);
    }
    program->open_receipt = open;
    program->check_formation |= open;
    if (open && !receipt_context(r, terms, program, item_of(r, form, 1),
                                 &program->receipt_context, &program->nreceipt_context))
        return fail(r, form->line, form->column, "invalid declaration context");
    program->instances = instances;
    program->premise_scopes = premise_scopes;
    program->computations = computations;
    program->computation_citations = computations && citations;
    program->computation_occurrences = computations && occurrences;
    program->computation_selections = computations && selections;
    program->computation_constructors = computations ? constructors : 0;
    program->definitions = computations && definitions;
    if (!receipt_derivation(r, terms, program, derivation, &program->receipt, &program->nreceipt)) return false;
    if (program->receipt[program->nreceipt - 1].judgment == program->nmodes)
        program->proofs = program->check_formation = true;
    return true;
}

typedef struct {
    const tr_ctx *terms;
    const tc_assumption *entries;
    size_t count;
} JudgmentContext;

static bool judgment_declared_name(uint32_t name, void *data) {
    const JudgmentContext *context = data;
    for (size_t i = 0; i < context->count; ++i) {
        const tc_assumption *entry = &context->entries[i];
        if (entry->family == JUDGMENT_BINDING && tr_term_index(context->terms, entry->input) == name) return true;
    }
    return false;
}

static bool judgment_open_context(const tr_ctx *terms, const tc_assumption *entries, size_t count, uint32_t base) {
    JudgmentContext context = {.terms = terms, .entries = entries};
    for (; context.count < count; ++context.count) {
        const tc_assumption *entry = &context.entries[context.count];
        if (entry->family == JUDGMENT_BINDING) {
            uint32_t name = tr_term_index(context.terms, entry->input);
            if (name < base || judgment_declared_name(name, &context)) return false;
        } else if (!tr_term_visit_names(context.terms, entry->input, base, judgment_declared_name, &context))
            return false;
        if (!tr_term_visit_names(context.terms, entry->output, base, judgment_declared_name, &context))
            return false;
    }
    return true;
}

typedef struct {
    tr_state *frame;
    TcOccurrence *places;
    size_t count, capacity;
    uint64_t revision;
    TcTermMemo displays;
} JudgmentEntry;

/* A prefix of the canonical entry order that was actually inspected.
 * Each run of equal rigid heads can be skipped as a unit. Other terms
 * have no head certificate. The prefix never reads ahead of demand. */
typedef struct {
    tr_occ end;
    tr_term label;
    uint32_t head;
    size_t first, past;
} JudgmentPosting;

typedef struct {
    const TcJudgmentStore *host;
    TcProgram *store;
    tr_ctx *context;
    TcTerms *terms;
    uint64_t revision, collections;
    TcTermMemo displays;
    JudgmentPosting *postings;
    size_t seen, capacity;
    bool unindexed;
} JudgmentReadView;

typedef struct {
    JudgmentReadView *view;
    size_t position;
    uint64_t remaining;
    tr_occ ordinal;
    tr_term label;
} JudgmentOccurrenceCursor;

static bool judgment_view_current(const JudgmentReadView *view) {
    return view->host->revision(view->host->ops.store) == view->revision;
}

static bool judgment_read_version(void *data, uint64_t *version) {
    const TcJudgmentStore *host = data;
    *version = host->revision(host->ops.store);
    return true;
}

static tr_verdict judgment_open_read(void *data, uint32_t space, tr_term pattern, void **out) {
    (void)pattern;
    JudgmentReadView *view = data;
    if (!judgment_view_current(view)) return TR_NO_VERDICT;
    if (space != TR_SPACE_DEFAULT) return TR_REFUSED;
    JudgmentOccurrenceCursor *cursor = calloc(1, sizeof(*cursor));
    if (!cursor) return TR_NO_VERDICT;
    cursor->view = view;
    *out = cursor;
    return TR_ADMITTED;
}

static void judgment_note_posting(JudgmentOccurrenceCursor *cursor, size_t position) {
    JudgmentReadView *view = cursor->view;
    if (!view->host->stable_imports || view->unindexed || position != view->seen) return;
    if (cursor->remaining >= UINT64_MAX - cursor->ordinal) { view->unindexed = true; return; }
    JudgmentPosting *entries = judgment_grow(view->postings, position, &view->capacity, sizeof(*entries));
    if (!entries) { view->unindexed = true; return; }
    view->postings = entries;
    tr_term label = cursor->label;
    uint32_t head = tc_rigid_stored_head(view->context, label);
    size_t first = position;
    if (position && head != UINT32_MAX && entries[position - 1].head == head)
        first = entries[position - 1].first;
    entries[position] = (JudgmentPosting){cursor->ordinal + cursor->remaining, label, head, first, position + 1};
    entries[first].past = ++view->seen;
}

static size_t judgment_skip_read(void *data, const tr_state *world, tr_term pattern, size_t limit) {
    JudgmentOccurrenceCursor *cursor = data;
    JudgmentReadView *view = cursor->view;
    if (cursor->remaining || cursor->position >= view->seen || !judgment_view_current(view)) return 0;
    const JudgmentPosting *entries = view->postings;
    const JudgmentPosting *next = entries + cursor->position;
    uint32_t head;
    if (next->head == UINT32_MAX || !tc_rigid_read_head(world, pattern, &head) || next->head == head)
        return 0;
    size_t past = entries[next->first].past;
    tr_occ count = entries[past - 1].end - cursor->ordinal;
    if (count > limit) {
        /* Find the last fully paid position. A cut in a group of copies
         * leaves its remaining copies to the ordinary cursor. */
        size_t lo = cursor->position, hi = past;
        while (lo < hi) {
            size_t mid = lo + (hi - lo) / 2;
            if (entries[mid].end - cursor->ordinal <= limit) lo = mid + 1;
            else hi = mid;
        }
        past = lo;
        if (past == cursor->position) return 0;
        count = entries[past - 1].end - cursor->ordinal;
    }
    cursor->position = past;
    cursor->ordinal += count;
    return (size_t)count;
}

static tr_verdict judgment_next_read(void *data, tr_occ *occurrence, tr_term *label) {
    JudgmentOccurrenceCursor *cursor = data;
    JudgmentReadView *view = cursor->view;
    const TcJudgmentStore *host = view->host;
    if (!judgment_view_current(view)) return TR_NO_VERDICT;
    while (!cursor->remaining) {
        size_t count = host->size(host->ops.store);
        if (!judgment_view_current(view)) return TR_NO_VERDICT;
        if (cursor->position >= count) return TR_REFUSED;
        size_t position = cursor->position++;
        if (position < view->seen) {
            cursor->label = view->postings[position].label;
            cursor->remaining = view->postings[position].end - cursor->ordinal;
            break;
        }
        cursor->remaining = 1;
        if (host->ops.copies) {
            cursor->remaining = host->ops.copies(host->ops.store, position);
            if (!judgment_view_current(view)) return TR_NO_VERDICT;
        }
        if (!cursor->remaining) { view->unindexed = true; continue; }
        TcTerm atom;
        TcStoreStatus status = host->ops.import(host->ops.store, NULL, view->terms, position, &atom);
        if (status != TC_STORE_READY)
            return status == TC_STORE_INTERRUPTED ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
        if (!judgment_view_current(view)) return TR_NO_VERDICT;
        cursor->label = tr_term_of(view->context, atom);
        uint32_t names = 0;
        if (!cursor->label || !tr_term_closed_scope(view->context, cursor->label, &names) || names)
            return TR_NO_VERDICT;
        judgment_note_posting(cursor, position);
    }
    if (cursor->ordinal >= UINT64_MAX - 1) return TR_NO_VERDICT;
    --cursor->remaining;
    *occurrence = ++cursor->ordinal;
    *label = cursor->label;
    if (view->terms->spelling && !tc_memo_get(&view->displays, *occurrence))
        tc_memo_put(&view->displays, *occurrence, cursor->label);
    return TR_ADMITTED;
}

static void judgment_entry_free(JudgmentEntry *entry) {
    if (entry->frame) tr_state_free(entry->frame);
    free(entry->places);
    free(entry->displays.slots);
    *entry = (JudgmentEntry){0};
}

typedef struct {
    TcTerms *terms;
    const ProgramView *program;
    const TcInterpretation *how;
} JudgmentProof;

typedef struct {
    tc_call_producer producer;
    JudgmentProof proof;
    const TcJudgments *declarations;
    const JudgmentLemma *parameter;
    uint32_t mode;
    bool exact;
} JudgmentSource;

typedef struct {
    const tc_call_rule *rules;
    size_t count, first_owned_goals;
    tc_call_rule *owned_rules;
    JudgmentSource *sources;
    uint32_t *calls;
    tr_verdict declarations;
    TcJudgments *program;
    JudgmentProof formation;
    TcTermSupply *proposals;
    TcTerm question;
} JudgmentSites;

/* What the proof engine hears of an operation on the terms of a judgment
 * that did not succeed. Memory that ran out also marks their table. */
static tr_verdict judgment_unread(TcTerms *terms, TcDecision status) {
    if (status == TC_DECIDED_NO_MEMORY) terms->failed = true;
    return status == TC_DECIDED_INTERRUPTED ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
}

/* Canonicalize data after instantiation. A computation, in contrast,
 * owns the representative in which its proof addresses are written. */
static tr_verdict judgment_normalize(void *data, tr_term *term, size_t *work) {
    TcJudgments *program = ((JudgmentSites *)data)->program;
    TcTerms *terms = program->value_terms;
    TcTerm given = tr_term_written(program->context, *term), result;
    if (!given) return TR_NO_VERDICT;
    uint64_t remaining = *work;
    TcDecision status = tc_normalize_value(terms, given, true, &program->value_laws, &result, &remaining);
    *work = remaining;
    if (status != TC_DECIDED_ADMITTED) return judgment_unread(terms, status);
    if (given != result) *term = tr_term_of(program->context, result);
    return *term ? TR_ADMITTED : TR_NO_VERDICT;
}

typedef struct {
    TcCollectionSearch search;
    TcTerm pattern, subject;
} JudgmentMatches;

static void judgment_matches_close(void *data) {
    JudgmentMatches *matches = data;
    tc_collection_search_free(&matches->search);
    free(matches);
}

static tr_verdict judgment_next_view(void *data, tr_term pattern, tr_term input,
                                     size_t *work, void **cursor, tr_term *view) {
    TcJudgments *program = ((JudgmentSites *)data)->program;
    TcTerms *terms = program->value_terms;
    JudgmentMatches *matches = *cursor;
    uint64_t remaining = *work;
    if (!matches) {
        TcTerm syntax = tr_term_written(program->context, pattern);
        if (!syntax) return TR_NO_VERDICT;
        TcDecision simple = tc_positional_patterns(terms, &program->value_laws, syntax, 0, &remaining);
        *work = remaining;
        if (simple == TC_DECIDED_ADMITTED) return TR_ADMITTED;
        if (simple != TC_DECIDED_DECLINED) return judgment_unread(terms, simple);
        matches = calloc(1, sizeof(*matches));
        if (!matches) return judgment_unread(terms, TC_DECIDED_NO_MEMORY);
        *cursor = matches;
        matches->pattern = syntax;
        matches->subject = tr_value_written(program->context, input);
        if (!matches->subject) return TR_NO_VERDICT;
    }
    TcTerm aligned;
    TcDecision status = tc_collection_next(terms, &matches->search, matches->pattern, matches->subject,
                                          &program->value_laws, NULL, 0, &aligned, &remaining);
    *work = remaining;
    if (status == TC_DECIDED_DECLINED) return TR_REFUSED;
    if (status != TC_DECIDED_ADMITTED) return judgment_unread(terms, status);
    *view = tr_term_of(program->context, aligned);
    return *view ? TR_ADMITTED : TR_NO_VERDICT;
}

static bool judgment_entry(TcJudgments *program, TcProgram *store, const TcJudgmentStore *host,
                            JudgmentEntry *entry) {
    entry->frame = tr_state_new(program->context);
    if (!entry->frame) return false;
    tr_state_set_born_ledger(entry->frame, true);
    TcTerms *terms = tc_program_terms(store);
    size_t count;
    const TcTerm *atoms = tc_program_atoms(store, &count);
    if (host && host->revision) entry->revision = host->revision(host->ops.store);
    if (host) count = host->size(host->ops.store);
    for (size_t i = 0; i < count; ++i) {
        TcTerm atom;
        uint64_t copies = 1;
        if (host) {
            if (host->ops.import(host->ops.store, NULL, terms, i, &atom) != TC_STORE_READY) return false;
            if (host->ops.copies) copies = host->ops.copies(host->ops.store, i);
        } else atom = atoms[i];
        tr_term label = tr_term_of(program->context, atom);
        uint32_t names = 0;
        if (!label || !tr_term_closed_scope(program->context, label, &names) || names) return false;
        for (uint64_t copy = 0; copy < copies; ++copy) {
            tr_make make = {.label = label, .id = entry->count + 1};
            tr_firing input = {.makes = &make, .nmakes = 1};
            if (host) {
                TcOccurrence *places = judgment_grow(entry->places, entry->count, &entry->capacity, sizeof(*places));
                if (!places) return false;
                entry->places = places;
                places[entry->count] = i;
            }
            if (tr_fire(entry->frame, &input, NULL) != TR_ADMITTED) return false;
            ++entry->count;
            if (terms->spelling) tc_memo_put(&entry->displays, entry->count, label);
        }
    }
    return !host || !host->revision || host->revision(host->ops.store) == entry->revision;
}

/* The plain text of a term: unknowns, names and bound indices by number.
 * The first field of a tuple is in parentheses if it would otherwise be
 * read as the head: "((a) b)". A literal keeps "(@tuple true b)", since
 * "(true)" is a tuple of its own. */
static void judgment_print_term(FILE *out, const tr_ctx *context, tr_term t) {
    switch (tr_term_kind(context, t)) {
    case TR_CODE: fprintf(out, "%" PRId64, tr_term_code(context, t)); return;
    case TR_BIGNAT: {
        size_t length = 0;
        const char *digits = tr_term_bignum(context, t, &length);
        fwrite(digits, 1, length, out);
        return;
    }
    case TR_NAME: fprintf(out, "@%" PRIu32, tr_term_index(context, t)); return;
    case TR_VAR: fprintf(out, "?%" PRIu32, tr_term_index(context, t)); return;
    case TR_LOCAL: fprintf(out, "$%" PRIu32, tr_term_index(context, t)); return;
    case TR_FRESH: fprintf(out, "#%" PRIu32, tr_term_index(context, t)); return;
    case TR_BVAR: fprintf(out, "^%" PRIu64, tr_bvar_index(context, t)); return;
    case TR_STRING: {
        size_t length = 0;
        const char *text = tr_term_string(context, t, &length);
        fputc('"', out);
        for (size_t i = 0; i < length; ++i) {
            if (text[i] == '"' || text[i] == '\\') fputc('\\', out);
            fputc(text[i], out);
        }
        fputc('"', out);
        return;
    }
    case TR_LAM:
        fputs("(lam ", out);
        judgment_print_term(out, context, tr_term_arg(context, t, 0));
        fputc(')', out);
        return;
    case TR_APP: break;
    }
    const char *head = tr_symbol_name(context, tr_term_symbol(context, t));
    uint32_t count = tr_term_arity(context, t);
    bool marked = strcmp(head, TR_TUPLE) != 0, enclosed = false;
    if (!count && marked) { fputs(head, out); return; }
    if (!marked && count) {
        tr_term first = tr_term_arg(context, t, 0);
        tr_kind kind = tr_term_kind(context, first);
        enclosed = kind == TR_VAR || kind == TR_LOCAL || (kind == TR_APP && !tr_term_arity(context, first) &&
            strcmp(tr_symbol_name(context, tr_term_symbol(context, first)), TR_TUPLE));
        marked = enclosed && kind == TR_APP && tc_literal_class(tr_ctx_table(context), first);
    }
    fputc('(', out);
    if (marked) fputs(head, out);
    for (uint32_t i = 0; i < count; ++i) {
        if (i || marked) fputc(' ', out);
        bool open = !i && enclosed && !marked;
        if (open) fputc('(', out);
        judgment_print_term(out, context, tr_term_arg(context, t, i));
        if (open) fputc(')', out);
    }
    fputc(')', out);
}

#include "tcalc_judgment_names.inc"

static tc_admission_status judgment_commit(TcJudgments *program, TcTerms *terms, const TcJudgmentStore *host,
                                            const JudgmentEntry *entry, tc_admission_view proposal,
                                            const tc_call_report *report, TcSpelling input_names, FILE *out) {
    const tr_firing *firing = &proposal.firing;
    TcOccurrence *taken = calloc(firing->ntakes ? firing->ntakes : 1, sizeof(*taken));
    TcTerm *made = calloc(firing->nmakes ? firing->nmakes : 1, sizeof(*made));
    bool ok = taken && made;
    for (size_t i = 0; ok && i < firing->ntakes; ++i) {
        tr_occ occurrence = firing->takes[i].occ;
        ok = occurrence && occurrence <= entry->count;
        if (ok) taken[i] = entry->places[occurrence - 1];
    }
    for (size_t i = 0; ok && i < firing->nmakes; ++i) {
        if (proposal.make_spaces && proposal.make_spaces[i] != TR_SPACE_DEFAULT) { ok = false; break; }
        made[i] = tr_value_written(program->context, firing->makes[i].label);
        ok = made[i] != 0;
    }
    tc_admission_status status = TC_ADMISSION_UNAVAILABLE;
    if (ok) {
        if (host->revision && host->revision(host->ops.store) != entry->revision) status = TC_ADMISSION_STALE;
        else {
            TcCommitStatus written = host->ops.commit(host->ops.store, terms, taken, firing->ntakes, made, firing->nmakes);
            if (written == TC_COMMIT_DONE) status = TC_ADMISSION_PUBLISHED;
            else if (written == TC_COMMIT_REFUSED) status = TC_ADMISSION_REFUSED;
            else if (written == TC_COMMIT_INTERRUPTED) status = TC_ADMISSION_EXHAUSTED;
        }
    }
    free(taken);
    free(made);
    TcSpelling names = status == TC_ADMISSION_PUBLISHED ?
        judgment_answer_names(terms, program, report, 0, input_names) : 0;
    for (size_t i = 0; status == TC_ADMISSION_PUBLISHED && i < firing->nmakes; ++i) {
        fputs("(published ", out);
        judgment_print_value(terms, program, firing->makes[i].label,
                             tc_spell_child(terms, names, (uint32_t)i+1), out);
        fputs(")\n", out);
    }
    return status;
}

static tr_verdict judgment_formed(TcDecision status, uint64_t remaining) {
    if (status == TC_DECIDED_ADMITTED) return TR_ADMITTED;
    if (status == TC_DECIDED_DECLINED) return TR_REFUSED;
    if (status == TC_DECIDED_INTERRUPTED && !remaining) return TR_BUDGET_EXHAUSTED;
    return TR_NO_VERDICT;
}

static bool judgment_has_ports(const tr_ctx *context, tr_term term, const char *head, uint32_t count) {
    return tr_term_kind(context, term) == TR_APP && tr_term_arity(context, term) == count &&
           !strcmp(tr_symbol_name(context, tr_term_symbol(context, term)), head);
}

/* One derivation has one signature and one arena of terms. Each
 * successful closed judgment argument can be used again at its checked
 * sort. Open arguments still contribute constraints at every site. */
typedef struct {
    TcInferredScope names;
    tc_assumption assumption;
    TcTermMemo *closed;
} JudgmentFormation;

static tr_verdict judgment_fixed_ports(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                       tr_term tuple, TcTerm sorts, uint32_t first, uint32_t count,
                                       JudgmentFormation *checking, uint64_t *remaining) {
    if (!sorts || !count) return TR_ADMITTED;
    TcTerm arguments = tr_value_written(program->context, tuple);
    if (!arguments) return TR_NO_VERDICT;
    if (tc_length(terms, arguments) != (uint64_t)count + 1) return TR_REFUSED;
    bool share = checking && checking->closed && judgment_has_ports(program->context, tuple, "arguments", count);
    for (uint32_t i = 0; i < count; ++i) {
        TcTerm value = tc_item(terms, arguments, i + 1);
        TcTerm sort = tc_item(terms, sorts, first + i + 1);
        uint32_t names;
        bool closed = share && !tc_has_binding(terms, sort) &&
            tr_term_closed_scope(program->context, tr_term_arg(program->context, tuple, i), &names) && !names;
        uint64_t key = ((uint64_t)value << 32) | sort;
        if (closed && tc_memo_get(checking->closed, key)) {
            if (!*remaining) return TR_BUDGET_EXHAUSTED;
            --*remaining;
            continue;
        }
        TcDecision status = tc_infer_formation(terms, formation, value, sort,
                                               checking ? &checking->names : NULL, remaining);
        if (status != TC_DECIDED_ADMITTED) return judgment_formed(status, *remaining);
        if (closed) tc_memo_put(checking->closed, key, sort);
    }
    return TR_ADMITTED;
}

static tr_verdict judgment_formation(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                     const JudgmentMode *mode, tr_term input, tr_term output, JudgmentFormation *checking,
                                     uint64_t *remaining) {
    if (!mode->telescope) {
        tr_verdict result = judgment_fixed_ports(program, terms, formation, input,
                                                 mode->sorts, 0, mode->inputs, checking, remaining);
        return result == TR_ADMITTED && output ? judgment_fixed_ports(program, terms, formation, output,
                                                mode->sorts, mode->inputs, mode->outputs, checking, remaining) : result;
    }
    TcTerm given = mode->inputs ? tr_value_written(program->context, input) : 0;
    TcTerm returned = output && mode->outputs ? tr_value_written(program->context, output) : 0;
    if ((mode->inputs && !given) || (output && mode->outputs && !returned)) return TR_NO_VERDICT;
    if ((given && tc_length(terms, given) != (uint64_t)mode->inputs + 1) ||
        (returned && tc_length(terms, returned) != (uint64_t)mode->outputs + 1)) return TR_REFUSED;
    uint32_t count = mode->inputs + mode->outputs;
    TcTerm small[16];
    TcTerm *arguments = count <= 16 ? small : calloc(count, sizeof(*arguments));
    if (!arguments) return TR_NO_VERDICT;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t position = judgment_port_position(terms, mode, i);
        arguments[i] = position < mode->inputs ? tc_item(terms, given, position + 1) :
            returned ? tc_item(terms, returned, position - mode->inputs + 1) : 0;
    }
    TcDecision status = tc_telescope_formed(terms, formation, mode->telescope, arguments, count,
                                            checking ? &checking->names : NULL, remaining);
    if (arguments != small) free(arguments);
    return judgment_formed(status, *remaining);
}

#include "tcalc_relation_calls.inc"

/* Application of the proof judgment at a closed question, and at
 * the answers to an open one. A compatible observation remains
 * distinct from a request for a declared step, including on replay. */
static tr_term judgment_arguments_of_goal(TcTerms *terms, tr_ctx *context, TcGoal goal) {
    TcTerm sorts = tc_encode_endpoint_sorts(terms, goal.sort, goal.target_sort);
    tr_term op = tr_const(context, goal.path ? "~>*" : goal.step ? "~>" : "=");
    if (op && goal.places == TC_COMPATIBLE_PLACES)
        op = tr_app(context, tr_symbol(context, "compatible", 1), &op);
    tr_term ports[] = {tr_operand_of(context, sorts),
                       tr_operand_of(context, goal.source),
                       op,tr_operand_of(context, goal.target)};
    for (size_t i = 0; i < 4; ++i) if (!ports[i]) return TR_NONE;
    return tr_app(context, tr_symbol(context, "arguments", 4), ports);
}

/* Use a distinct request until an endpoint is known. Every answer
 * becomes an ordinary closed prove sequent before proof checking. */
static bool judgment_listing(const TcJudgments *program, uint32_t mode, tr_term input) {
    return program->listing.source && mode == program->nmodes && program->nqueries &&
           input == program->queries[0].input;
}

/* A closed proof with a condition supplied by an inference is a query
 * of the same prove judgment as an inline premise. The whole derivation
 * is its witness, since a local judgment number has no meaning alone. */
static bool judgment_question(Reader *r, TcTerms *terms, const ProgramView *program,
                              TcDeclarations *d, const Form *form) {
    TcJudgments *js = d->judgments;
    if (!js || !form) return true;
    const Form *claim = form;
    if (form->count == 2 && (form_head(r, form, "check-proof") || form_head(r, form, "read-proof")))
        claim = item_of(r, form, 1);
    bool compatible = form_head(r, claim, "compatible");
    if (compatible) claim = item_of(r, claim, 1);
    bool listing = tc_goal_listing(d->goal);
    if (!listing && !form_head(r, claim, "prove") && !form_head(r, claim, "read-proof")) return true;
    const Form *tree = claim->count == 6 ? item_of(r, claim, 5) : NULL;
    if (tree && !form_head(r, tree, "derivation")) tree = NULL;
    if (!tree && ((!listing && !d->goal.target) || d->goal.witness || d->proof_claim)) return true;
    if (!tree) {
        uint32_t *calls = NULL;
        size_t count = 0;
        if (!relation_dependencies(js, &(JudgmentProof){terms,program,NULL}, &calls, &count))
            return no_memory(r);
        free(calls);
        if (!count) return true;
    }
    js->proofs = js->check_formation = js->proof_question = true;
    js->suggestions = d->proof_suggestions;
    js->assumptions = d->proof_assumptions;
    js->places = compatible ? TC_COMPATIBLE_PLACES : TC_DECLARED_PLACES;
    JudgmentConclusion root = {.mode = (uint32_t)js->nmodes};
    if (listing) {
        js->listing = d->goal;
        root.input = tr_const(js->context, "endpoints");
        if (!root.input) return no_memory(r);
    } else {
        Form statement = *claim;
        statement.count = 5;
        JudgmentReader reader = {.reader = r, .program = js, .terms = terms, .variables.judgment = true};
        bool ok = judgment_proof_signature(&reader, &statement, &root.input, &root.output);
        uint32_t names = 0;
        bool closed = ok && !reader.variables.count && tr_term_closed_scope(js->context, root.input, &names) && !names;
        scope_free(&reader.variables);
        if (!closed) return fail(r, claim->line, claim->column, "a proof question needs closed endpoints");
        if (compatible) {
            tr_term ports[4];
            for (uint32_t i = 0; i < 4; ++i) ports[i] = tr_term_arg(js->context, root.input, i);
            ports[2] = tr_app(js->context, tr_symbol(js->context, "compatible", 1), ports + 2);
            root.input = ports[2] ? tr_app(js->context, tr_symbol(js->context, "arguments", 4), ports) : TR_NONE;
            if (!root.input) return no_memory(r);
        }
    }
    TcTerm question = listing ? d->goal.source : 0;
    if (!listing) {
        TcTerm args = tr_operand_written(js->context, root.input);
        if (!args) return no_memory(r);
        question = tc_item(terms, args, 2);
    }
    js->unavailable_point = tc_unavailable_point(terms, program, question);
    if (tree) {
        js->expected_root = root;
        js->read_question = form_head(r, form, "read-proof");
        if (!receipt_derivation(r, terms, js, tree, &js->receipt, &js->nreceipt)) return false;
    } else if (!judgment_enqueue(r, js, (JudgmentQuery){.mode = root.mode, .input = root.input,
                                                          .expected = root.output, .derive = true,
                                                          .rank = d->proof_rank})) return false;
    d->goal = (TcGoal){0};
    d->proof_claim = 0;
    return true;
}

typedef struct {
    TcProofCursor *cursor;
    JudgmentRelations links;
    TcSpelling parameters;
    uint64_t allowance;
} JudgmentCursorState;

static bool judgment_exact_goal(TcTerms *terms, TcTerm arguments, TcGoal *goal) {
    if (!tc_form_head(terms, arguments, "arguments") || tc_length(terms, arguments) != 5) return false;
    TcTerm op = tc_item(terms, arguments, 3);
    bool compatible = tc_form_head(terms, op, "compatible") && tc_length(terms, op) == 2;
    if (compatible) op = tc_item(terms, op, 1);
    bool path = op == tc_symbol(terms, "~>*", 3);
    *goal = (TcGoal){.source = tc_item(terms, arguments, 2), .target = tc_item(terms, arguments, 4),
                     .step = path || op == tc_symbol(terms, "~>", 2), .path = path,
                     .places = compatible ? TC_COMPATIBLE_PLACES : TC_DECLARED_PLACES};
    return (goal->step || (!compatible && op == tc_symbol(terms, "=", 1))) &&
        tc_decode_endpoint_sorts(terms, tc_item(terms, arguments, 1), &goal->sort, &goal->target_sort) &&
        (goal->step || tc_same_sort(terms, goal->sort, goal->target_sort));
}

/* The arguments of a request as its source reads them. A proof addresses
 * its operands, a computation has values. */
static TcTerm judgment_requested(const JudgmentSource *source, tr_ctx *context, tr_term input) {
    return source->exact ? tr_operand_written(context, input) : tr_value_written(context, input);
}

/* Search and replay instantiate exactly the same observation. No
 * table of ground instances is needed, including under local binders. */
static TcDecision judgment_source_goal(const JudgmentSource *source, TcTerm arguments,
                                       TcGoal *goal, uint64_t *remaining) {
    TcTerms *terms = source->proof.terms;
    if (source->exact)
        return judgment_exact_goal(terms, arguments, goal) ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    const JudgmentMode *mode = &source->declarations->modes[source->mode];
    if (!tc_form_head(terms, arguments, "arguments") ||
        tc_length(terms, arguments) != (uint64_t)mode->inputs + 1) return TC_DECIDED_DECLINED;
    *goal = (TcGoal){.source = tc_item(terms, arguments, mode->inputs),
                     .step = mode->observation == JUDGMENT_STEPS};
    if (!mode->telescope) {
        goal->sort = tc_item(terms, mode->sorts, 1);
        goal->target_sort = tc_item(terms, mode->sorts, 2);
        return TC_DECIDED_ADMITTED;
    }
    TcTerm type = mode->telescope, abstraction;
    TcBinder *binder = NULL;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; i < mode->inputs; ++i) {
        if (!*remaining) { status = TC_DECIDED_INTERRUPTED; break; }
        --*remaining;
        status = tc_function_scope(terms, &binder, type, tc_item(terms, arguments, i + 1),
                                   &goal->sort, &type);
        if (status != TC_DECIDED_ADMITTED) break;
    }
    tc_binder_free(binder);
    if (status != TC_DECIDED_ADMITTED) return status;
    return tc_telescope_field(terms, type, &goal->target_sort, &abstraction)
        ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}

static TcDecision judgment_bindings(TcTerms *terms, tr_ctx *context, const ProgramView *program,
                                    const tc_assumption *bindings, size_t count,
                                    TcInferredScope *scope, uint64_t *remaining) {
    for (size_t i = 0; i < count; ++i) {
        const tc_assumption *binding = &bindings[i];
        if (binding->family != JUDGMENT_BINDING) continue;
        if (tr_term_kind(context, binding->input) != TR_NAME) return TC_DECIDED_DECLINED;
        TcTerm name = tr_value_written(context, binding->input);
        TcTerm sort = tr_value_written(context, binding->output);
        if (!name || !sort) return TC_DECIDED_NO_MEMORY;
        TcDecision status = tc_infer_formation(terms, program, name, sort, scope, remaining);
        if (status != TC_DECIDED_ADMITTED) return status;
    }
    return TC_DECIDED_ADMITTED;
}

static TcDecision judgment_goal_scope(TcTerms *terms, tr_ctx *context, const ProgramView *program,
                                      TcGoal goal, const tc_assumption *bindings, size_t count,
                                      TcInferredScope *scope, uint64_t *remaining) {
    TcDecision status = judgment_bindings(terms, context, program, bindings, count, scope, remaining);
    if (status == TC_DECIDED_ADMITTED)
        status = tc_goal_scope(terms, program, goal, scope, remaining);
    return status;
}

static void judgment_source_close(void *state) {
    JudgmentCursorState *cursor = state;
    tc_proof_cursor_free(cursor->cursor);
    free((void *)cursor->links.caller.name);
    free(cursor);
}

static tc_producer_answer judgment_source_turn(const JudgmentSource *source, JudgmentCursorState *cursor,
                                              const tc_producer_request *request, size_t *work) {
    TcTerms *terms = source->proof.terms;
    tr_ctx *context = tr_state_ctx(request->snapshot);
    uint64_t limit = *work < cursor->allowance ? *work : cursor->allowance;
    uint64_t left = limit;
    TcProofAnswer answer = {0};
    const TcJudgments *js = source->declarations;
    bool listing = source->exact && judgment_listing(js, (uint32_t)js->nmodes, request->input);
    if (!cursor->cursor) {
        TcGoal goal;
        if (listing) goal = js->listing;
        else {
            TcTerm arguments = judgment_requested(source, context, request->input);
            if (!arguments) return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
            answer.status = judgment_source_goal(source, arguments, &goal, &left);
            if (answer.status != TC_DECIDED_ADMITTED) goto settle;
        }
        /* An ordinary inline premise asks whether a proof exists.
         * An explicit family also observes its internal choices. */
        if (!listing && request->derivations && (!source->exact || request->proof_rank ||
            tc_observe_proofs(js->listing.observation)))
            goal.observation = TC_PROOF_WITNESSES;
        TcInferredScope opened = {0};
        answer.status = judgment_goal_scope(terms, context, source->proof.program, goal,
                                             request->context, request->ncontext, &opened, &left);
        if (answer.status == TC_DECIDED_ADMITTED) {
            ProgramView program = *source->proof.program;
            program.proof_rank = request->proof_rank;
            if (!source->exact && js->display && terms->spelling) {
                cursor->parameters = tc_spelling_parameters(terms, goal.source, tc_spelling(terms, goal.source));
                program.displayed = goal.source;
                program.spelling = cursor->parameters;
            }
            if (request->table) {
                cursor->links.source = source;
                cursor->links.calls = (TcJudgmentPremises){.state = &cursor->links,
                    .context = context,
                    .request = relation_request, .ask = relation_replies};
                program.judgments = &cursor->links.calls;
            }
            answer.status = tc_proof_cursor_open(terms, &program, source->proof.how, goal,
                                                 (TcOpenScope){opened.entry, opened.count}, &left, &cursor->cursor);
            if (request->table && answer.status == TC_DECIDED_ADMITTED) {
                cursor->links.caller = (TcOpenScope){opened.entry, opened.count};
                opened.entry = NULL;
            }
        }
        free(opened.entry);
        answer.more = answer.status == TC_DECIDED_ADMITTED;
    } else answer = tc_proof_cursor_next(cursor->cursor, &left);
settle:
    *work -= (size_t)(limit - left);
    if (answer.value) {
        tr_term value = source->exact ? TR_NONE : tr_term_of(context, answer.value);
        tr_term tuple = source->exact ? tr_app(context, tr_symbol(context, "arguments", 0), NULL) :
                        value ? tr_app(context, tr_symbol(context, "arguments", 1), &value) : TR_NONE;
        if (listing) {
            TcGoal edge = js->listing;
            edge.target = answer.value;
            edge.target_sort = answer.sort;
            tuple = judgment_arguments_of_goal(terms, context, edge);
        }
        /* Keep the proof in the term arena. A proof can distinguish an
         * empty application from the bare name of its head. */
        TcTerm claim = number_premises(&cursor->links, answer.claim, work);
        if (!claim) return (tc_producer_answer){.status = *work ? TC_PRODUCER_UNDECIDED : TC_PRODUCER_EXHAUSTED};
        if (!source->exact && js->display && answer.spelling) {
            TcSpelling pair[] = {cursor->parameters, answer.spelling};
            TcSpelling origin = tc_spell(terms, 0, NULL, 0, pair, 2);
            js->display->computations = tc_spell_cons(terms, js->display->computations, claim, origin);
        }
        if (listing && js->returned_names && answer.spelling) {
            TcSpelling kept = tc_spell_cons(terms, *js->returned_names, claim, answer.spelling);
            if (!kept) return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
            *js->returned_names = kept;
        }
        tr_term proof = tr_code(context, claim);
        if (!tuple || !proof) return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
        return (tc_producer_answer){TC_PRODUCER_ANSWER, tuple, proof};
    }
    if (answer.status == TC_DECIDED_INTERRUPTED && !left) {
        if (!*work) return (tc_producer_answer){.status = TC_PRODUCER_EXHAUSTED};
        /* A local work cut yields the request. Increase its next turn so
         * that a single expensive matching round can eventually finish. */
        cursor->allowance = cursor->allowance > UINT64_MAX / 2 ? UINT64_MAX : 2 * cursor->allowance;
        return (tc_producer_answer){.status = TC_PRODUCER_PENDING};
    }
    if (answer.more) return (tc_producer_answer){.status = TC_PRODUCER_PENDING};
    return (tc_producer_answer){.status = answer.status == TC_DECIDED_ADMITTED || answer.status == TC_DECIDED_DECLINED ?
                                TC_PRODUCER_COMPLETE : TC_PRODUCER_UNDECIDED};
}

static tc_producer_answer judgment_source_next(const tc_producer_request *request, void **state,
                                               size_t *work, void *data) {
    JudgmentCursorState *cursor = *state;
    if (!cursor) {
        cursor = calloc(1, sizeof(*cursor));
        if (!cursor) return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
        cursor->allowance = 1;
        *state = cursor;
    }
    cursor->links.turn = request->table;
    tc_producer_answer result = judgment_source_turn(data, cursor, request, work);
    cursor->links.turn = NULL;
    return result;
}

static const char *judgment_name(const TcJudgments *program, uint32_t mode) {
    if (mode < program->nmodes) return program->modes[mode].name;
    if (mode == program->nmodes) return "prove";
    const JudgmentLemma *lemma = judgment_lemma_at(program, mode);
    return lemma ? lemma->name : "?";
}

/* A receipt numbers the terms of its proof, the parts of each before it, in the order in which the
 * proof cites them. The same proof is written the same way, whatever was read before it. */
typedef struct {
    const tr_ctx *context;
    TcTermMemo number;     /* of a term, from 1 */
    tr_term *terms, *open; /* by number, and those met whose parts come first */
    size_t count, terms_capacity, open_capacity;
} ReceiptTerms;

static void receipt_free(ReceiptTerms *cited) {
    free(cited->number.slots);
    free(cited->terms);
    free(cited->open);
}

static bool receipt_push(tr_term **items, size_t count, size_t *capacity, tr_term term) {
    tr_term *grown = judgment_grow(*items, count, capacity, sizeof(*grown));
    if (!grown) return false;
    *items = grown;
    grown[count] = term;
    return true;
}

static bool receipt_cite(ReceiptTerms *cited, tr_term root) {
    const tr_ctx *context = cited->context;
    size_t open = 0;
    if (!root || root > tr_ctx_terms(context) ||
        !receipt_push(&cited->open, open++, &cited->open_capacity, root)) return false;
    while (open) {
        tr_term t = cited->open[open - 1];
        if (tc_memo_get(&cited->number, t)) { --open; continue; }
        size_t parts = open;
        for (uint32_t i = tr_term_arity(context, t); i--;) {
            tr_term part = tr_term_arg(context, t, i);
            if (!tc_memo_get(&cited->number, part) &&
                !receipt_push(&cited->open, open++, &cited->open_capacity, part)) return false;
        }
        if (open > parts) continue;
        tr_kind kind = tr_term_kind(context, t);
        if (kind == TR_VAR || kind == TR_LOCAL || kind == TR_FRESH) return false;
        if (!receipt_push(&cited->terms, cited->count, &cited->terms_capacity, t) ||
            !tc_memo_put(&cited->number, t, (TcTerm)++cited->count)) return false;
        --open;
    }
    return true;
}

static bool receipt_cite_ports(const TcJudgments *program, ReceiptTerms *cited, uint32_t judgment,
                               tr_term input, tr_term output) {
    if (judgment >= program->nmodes || !program->modes[judgment].positions)
        return receipt_cite(cited, input) && receipt_cite(cited, output);
    tr_term sides[] = {input, output};
    for (int side = 0; side < 2; ++side) {
        if (!sides[side] || sides[side] > tr_ctx_terms(program->context)) return false;
        for (uint32_t i = 0; i < tr_term_arity(program->context, sides[side]); ++i)
            if (!receipt_cite(cited, tr_term_arg(program->context, sides[side], i))) return false;
    }
    return true;
}

static bool receipt_cite_nodes(const TcJudgments *program, ReceiptTerms *cited, const tc_call_evidence *nodes,
                               size_t count, bool bindings) {
    for (size_t i = 0; i < count; ++i) {
        const tc_call_evidence *node = &nodes[i];
        if (!receipt_cite_ports(program, cited, node->judgment, node->input, node->output)) return false;
        for (size_t k = 0; k < node->ncontext; ++k) {
            const tc_assumption *fact = &node->context[k];
            if (!receipt_cite_ports(program, cited, fact->judgment, fact->input, fact->output)) return false;
        }
        for (size_t k = 0; bindings && k < node->nbindings; ++k)
            if (!receipt_cite(cited, node->bindings[k].value)) return false;
    }
    return true;
}

static void receipt_quoted(FILE *out, const char *text, size_t length) {
    fputc('"', out);
    for (size_t i = 0; i < length; ++i) {
        unsigned char c = (unsigned char)text[i];
        if (c == '\n') fputs("\\n", out);
        else if (c == '\t') fputs("\\t", out);
        else {
            if (c == '"' || c == '\\') fputc('\\', out);
            fputc(c, out);
        }
    }
    fputc('"', out);
}

static void receipt_print_term(FILE *out, const tr_ctx *context, const ReceiptTerms *cited, tr_term value) {
    if (cited) fprintf(out, "%" PRIu32, tc_memo_get(&cited->number, value));
    else judgment_print_term(out, context, value);
}

static void receipt_print_table(FILE *out, const ReceiptTerms *cited) {
    const tr_ctx *context = cited->context;
    fputs("(terms", out);
    for (size_t i = 0; i < cited->count; ++i) {
        tr_term t = cited->terms[i];
        fputc(' ', out);
        switch (tr_term_kind(context, t)) {
        case TR_APP: {
            const char *name = tr_symbol_name(context, tr_term_symbol(context, t));
            fputs("(app ", out);
            receipt_quoted(out, name, strlen(name));
            for (uint32_t k = 0; k < tr_term_arity(context, t); ++k) {
                fputc(' ', out);
                receipt_print_term(out, context, cited, tr_term_arg(context, t, k));
            }
            fputc(')', out);
            break;
        }
        case TR_LAM:
            fputs("(lam ", out);
            receipt_print_term(out, context, cited, tr_term_arg(context, t, 0));
            fputc(')', out);
            break;
        case TR_BVAR: fprintf(out, "(bound %" PRIu64 ")", tr_bvar_index(context, t)); break;
        case TR_NAME: fprintf(out, "(name %" PRIu32 ")", tr_term_index(context, t)); break;
        case TR_STRING: {
            size_t length;
            const char *text = tr_term_string(context, t, &length);
            receipt_quoted(out, text, length);
            break;
        }
        default: judgment_print_term(out, context, t); break;
        }
    }
    fputc(')', out);
}

static void judgment_print_ordered(FILE *out, const TcJudgments *program, const TcTerms *terms,
                                   const JudgmentMode *mode, tr_term input, tr_term output, const ReceiptTerms *cited) {
    const tr_ctx *context = program->context;
    for (uint32_t i = 0; i < mode->inputs + mode->outputs; ++i) {
        uint32_t position = judgment_port_position(terms, mode, i);
        tr_term value = position < mode->inputs ? tr_term_arg(context, input, position) :
                                                tr_term_arg(context, output, position - mode->inputs);
        fputc(' ', out);
        receipt_print_term(out, context, cited, value);
    }
}

static void judgment_print_ports(FILE *out, const TcJudgments *program, const TcTerms *terms,
                                 uint32_t judgment, tr_term input, tr_term output, const ReceiptTerms *cited) {
    const JudgmentMode *mode = judgment < program->nmodes ? &program->modes[judgment] : NULL;
    if (!mode || !mode->positions) {
        receipt_print_term(out, program->context, cited, input);
        fputc(' ', out);
        receipt_print_term(out, program->context, cited, output);
        return;
    }
    fputs("(arguments", out);
    judgment_print_ordered(out, program, terms, mode, input, output, cited);
    fputc(')', out);
}

static void judgment_print_context_entry(FILE *out, const TcJudgments *program, const TcTerms *terms,
                                         const tc_assumption *fact, const ReceiptTerms *cited) {
    if (fact->family == JUDGMENT_BINDING) fputs("(binding ", out);
    else fprintf(out, "(hypothesis %" PRIu32 " %" PRIu32 " ", fact->family, fact->judgment);
    judgment_print_ports(out, program, terms, fact->judgment, fact->input, fact->output, cited);
    fputc(')', out);
}

static void judgment_print_sequent(FILE *out, const TcJudgments *program, const TcTerms *terms,
                                   const tc_call_evidence *node, const ReceiptTerms *cited) {
    fprintf(out, "(sequent %" PRIu32 " ", node->judgment);
    judgment_print_ports(out, program, terms, node->judgment, node->input, node->output, cited);
    fputs(" (context", out);
    for (size_t i = 0; i < node->ncontext; ++i) {
        fputc(' ', out);
        judgment_print_context_entry(out, program, terms, &node->context[i], cited);
    }
    fputs("))", out);
}

static size_t *judgment_derivation_positions(const tc_call_evidence *evidence, size_t root) {
    size_t *positions = calloc(root, sizeof(*positions));
    if (!positions) return NULL;
    positions[root - 1] = 1;
    for (size_t i = root; i > 0; --i) {
        if (!positions[i - 1]) continue;
        const tc_call_evidence *node = &evidence[i - 1];
        for (size_t p = 0; p < node->nparents; ++p) {
            size_t parent = node->parents[p];
            if (!parent || parent >= i) { free(positions); return NULL; }
            positions[parent - 1] = 1;
        }
    }
    return positions;
}

static tr_verdict judgment_call_formation(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                          uint32_t mode, tr_term input, tr_term output, JudgmentFormation *checking,
                                          uint64_t *remaining) {
    TcInferredScope *scope = &checking->names;
    if (mode < program->nmodes)
        return judgment_formation(program, terms, formation, &program->modes[mode], input, output, checking, remaining);
    tr_ctx *context = program->context;
    const JudgmentLemma *lemma = judgment_lemma_at(program, mode);
    if (lemma) {
        bool choice = lemma->parameter && input == tr_const(context, "proof-arguments");
        tr_term tuple = input;
        if (choice) {
            if (!judgment_has_ports(context, output, "arguments", 1)) return TR_REFUSED;
            tuple = tr_term_arg(context, output, 0);
        }
        bool given = lemma->parameter && !choice && judgment_has_ports(context, tuple, "proof-binding", lemma->captures);
        uint32_t supplied = given ? lemma->captures : lemma->parameters;
        uint32_t count = lemma->parameters;
        if (!lemma->telescope || (!given && !judgment_has_ports(context, tuple, "arguments", count)) ||
            !judgment_has_ports(context, output, "arguments", given ? 0 : choice ? 1 : 2)) return TR_REFUSED;
        TcTerm small[16];
        TcTerm *values = count <= 16 ? small : calloc(count, sizeof(*values));
        if (!values) return TR_NO_VERDICT;
        bool decoded = true;
        for (uint32_t i = 0; decoded && i < count; ++i) {
            values[i] = i < supplied ? tr_value_written(context, tr_term_arg(context, tuple, i)) : 0;
            decoded = i >= supplied || values[i];
        }
        TcDecision status = decoded ? tc_telescope_formed(terms, formation, lemma->telescope, values, count,
                                                          scope, remaining) : TC_DECIDED_INTERRUPTED;
        if (values != small) free(values);
        if (given || choice || status != TC_DECIDED_ADMITTED) return judgment_formed(status, *remaining);
        return judgment_call_formation(program, terms, formation, lemma->conclusion.mode,
                                        tr_term_arg(context, output, 0), tr_term_arg(context, output, 1),
                                        checking, remaining);
    }
    if (judgment_listing(program, mode, input)) {
        input = output;
        output = tr_const(context, "arguments");
    }
    if (mode != program->nmodes || !program->proofs || tr_term_kind(context, output) != TR_APP ||
        tr_term_arity(context, output) || strcmp(tr_symbol_name(context, tr_term_symbol(context, output)), "arguments"))
        return TR_REFUSED;
    TcGoal expected;
    TcTerm arguments = tr_operand_written(context, input);
    if (!arguments || !judgment_exact_goal(terms, arguments, &expected)) return TR_REFUSED;
    TcDecision status = tc_infer_formation(terms, formation, expected.source, expected.sort, scope, remaining);
    if (status == TC_DECIDED_ADMITTED)
        status = tc_infer_formation(terms, formation, expected.target, expected.target_sort, scope, remaining);
    return judgment_formed(status, *remaining);
}

static tr_verdict judgment_context_formation(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                             const tc_assumption *context, size_t count,
                                             JudgmentFormation *checking, uint64_t *remaining) {
    TcInferredScope *scope = &checking->names;
    tc_assumption *formed = &checking->assumption;
    TcDecision bindings = judgment_bindings(terms, program->context, formation, context, count, scope, remaining);
    if (bindings != TC_DECIDED_ADMITTED) return judgment_formed(bindings, *remaining);
    tr_verdict result = TR_ADMITTED;
    for (size_t i = 0; i < count; ++i) {
        const tc_assumption *fact = &context[i];
        if (fact->family == JUDGMENT_BINDING) continue;
        /* Within this derivation a closed assumption of fixed sorts has
         * the same formation under every local extension. Its citations
         * and the contexts retaining it have already been replayed. */
        if (formed->input && formed->family == fact->family && formed->judgment == fact->judgment &&
            formed->input == fact->input && formed->output == fact->output) continue;
        size_t before = scope->count;
        tr_verdict status = judgment_call_formation(program, terms, formation, fact->judgment,
                                                    fact->input, fact->output, checking, remaining);
        if (status == TR_NO_VERDICT) result = status;
        else if (status != TR_ADMITTED) return status;
        else if (before == scope->count && fact->judgment < program->nmodes &&
                 !program->modes[fact->judgment].telescope) {
            uint32_t names;
            if (tr_term_closed_scope(program->context, fact->input, &names) && !names &&
                tr_term_closed_scope(program->context, fact->output, &names) && !names)
                *formed = *fact;
        }
    }
    return result;
}

static tr_verdict judgment_node_formation(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                          const tc_call_evidence *node, JudgmentFormation *checking,
                                          uint64_t *remaining) {
    tr_verdict result = judgment_context_formation(program, terms, formation, node->context, node->ncontext,
                                                   checking, remaining);
    if (result != TR_ADMITTED && result != TR_NO_VERDICT) return result;
    tr_verdict status = judgment_call_formation(program, terms, formation, node->judgment,
                                                node->input, node->output, checking, remaining);
    return status == TR_ADMITTED ? result : status;
}

/* A pending formation problem is determined by the sequent, independently
 * of which rule derived it. Its term identifiers belong to one query. */
static TcTerm judgment_obligation(TcTerms *terms, const tc_call_evidence *node) {
    if (node->ncontext > (UINT32_MAX - 3) / 4) return 0;
    uint32_t length = 3 + 4 * (uint32_t)node->ncontext;
    TcTerm *ids = calloc(length, sizeof *ids);
    if (!ids) return 0;
    ids[0] = tc_integer(terms, node->judgment);
    ids[1] = tc_integer(terms, node->input);
    ids[2] = tc_integer(terms, node->output);
    for (size_t i = 0; i < node->ncontext; ++i) {
        const tc_assumption *fact = &node->context[i];
        ids[3 + 4*i] = tc_integer(terms, fact->family);
        ids[4 + 4*i] = tc_integer(terms, fact->judgment);
        ids[5 + 4*i] = tc_integer(terms, fact->input);
        ids[6 + 4*i] = tc_integer(terms, fact->output);
    }
    TcTerm id = tc_expression(terms, ids, length);
    free(ids);
    return id;
}

static int judgment_obligation_order(const void *left, const void *right) {
    TcTerm a = *(const TcTerm *)left, b = *(const TcTerm *)right;
    return (a > b) - (a < b);
}

/* Equal answers under a binder can impose different sorts on that binder.
 * Retain those alternatives. Private names of a finished subproof do not
 * escape. A pending check contributes its actual operands, once per sequent. */
static TcTerm judgment_requirements(TcTerms *terms, const TcInferredScope *scope,
                                    const uint32_t *visible, size_t count,
                                    const tc_call_evidence *nodes, const size_t *positions, size_t root) {
    if (count > UINT32_MAX || root > UINT32_MAX - count) return 0;
    TcTerm *keys = calloc(count + root, sizeof *keys);
    if (!keys) return 0;
    size_t i = 0, j = 0;
    uint32_t used = 0;
    while (i < scope->count && j < count) {
        TcSortEntry entry = scope->entry[i];
        int64_t name = tc_value(terms, tc_item(terms, entry.name, 1));
        if (name == visible[j]) {
            keys[used++] = tc_expression(terms, (TcTerm[]){entry.name, entry.sort}, 2);
            ++i;
            ++j;
        } else if (name < visible[j]) ++i;
        else ++j;
    }
    uint32_t first = used;
    for (size_t k = 0; k < root; ++k)
        if (positions[k] == 2) keys[used++] = judgment_obligation(terms, &nodes[k]);
    if (used > first) {
        qsort(keys + first, used - first, sizeof *keys, judgment_obligation_order);
        uint32_t end = first + 1;
        for (uint32_t k = end; k < used; ++k)
            if (keys[k] != keys[end - 1]) keys[end++] = keys[k];
        used = end;
    }
    TcTerm key = tc_expression(terms, keys, used);
    free(keys);
    return key;
}

/* A reply is formed only if all of its cited sequents and their assumptions
 * are formed. One fresh name has one sort throughout this derivation. */
static tr_verdict judgment_formation_under(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                            const tc_call_evidence *evidence, size_t root, uint64_t *remaining,
                                            const uint32_t *visible, size_t count, uint32_t *key) {
    if (!program->check_formation) return TR_ADMITTED;
    if (!root) return TR_REFUSED;
    size_t *positions = judgment_derivation_positions(evidence, root);
    if (!positions) return TR_NO_VERDICT;
    TcTermMemo closed = {0};
    JudgmentFormation checking = {.closed = &closed};
    tr_verdict result;
    size_t known;
    do {
        known = checking.names.count;
        result = TR_ADMITTED;
        for (size_t i = 0; i < root; ++i) {
            if (!positions[i]) continue;
            tr_verdict node = judgment_node_formation(program, terms, formation, &evidence[i],
                                                       &checking, remaining);
            if (node == TR_REFUSED || node == TR_BUDGET_EXHAUSTED) { result = node; break; }
            positions[i] = node == TR_NO_VERDICT ? 2 : 1;
            if (node == TR_NO_VERDICT) result = node;
        }
    } while (result == TR_NO_VERDICT && checking.names.count > known);
    if (key && count && (result == TR_ADMITTED || result == TR_NO_VERDICT)) {
        *key = judgment_requirements(terms, &checking.names, visible, count, evidence, positions, root);
        if (!*key) result = TR_NO_VERDICT;
    }
    free(checking.names.entry);
    free(closed.slots);
    free(positions);
    return result;
}

static tr_verdict judgment_derivation_formation(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                                const tc_call_evidence *evidence, size_t root, uint64_t *remaining) {
    return judgment_formation_under(program, terms, formation, evidence, root, remaining, NULL, 0, NULL);
}

/* Keep only the cited subgraph, with references in proof order.
 * The report owns the terms and contexts. Only the parent indices change. */
static bool judgment_slice(const tc_call_report *report, size_t root, TcProofSlice *slice) {
    if (!root || root > report->nevidence) return false;
    size_t *positions = judgment_derivation_positions(report->evidence, root);
    if (!positions) return false;
    size_t count = 0, edges = 0;
    for (size_t i = 0; i < root; ++i) {
        if (!positions[i]) continue;
        size_t arity = report->evidence[i].nparents;
        if (arity > SIZE_MAX - edges) { free(positions); return false; }
        edges += arity;
        positions[i] = ++count;
    }
    slice->nodes = calloc(count, sizeof(*slice->nodes));
    slice->parents = edges ? calloc(edges, sizeof(*slice->parents)) : NULL;
    if (!slice->nodes || (edges && !slice->parents)) {
        tc_proof_slice_free(slice);
        free(positions);
        return false;
    }
    slice->count = count;
    size_t next = 0;
    for (size_t i = 0; i < root; ++i) {
        if (!positions[i]) continue;
        const tc_call_evidence *old = &report->evidence[i];
        tc_call_evidence *node = &slice->nodes[positions[i] - 1];
        *node = *old;
        node->parents = old->nparents ? slice->parents + next : NULL;
        for (size_t p = 0; p < old->nparents; ++p)
            slice->parents[next++] = positions[old->parents[p] - 1];
    }
    free(positions);
    return true;
}

static void judgment_print_site(FILE *out, const TcJudgments *program, const tc_call_evidence *node,
                                const ReceiptTerms *cited) {
    if (!node->nbindings) { fprintf(out, " %zu", node->rule); return; }
    fprintf(out, " (instance %zu", node->rule);
    for (size_t j = 0; j < node->nbindings; ++j) {
        tc_call_binding b = node->bindings[j];
        fputs(" (", out);
        tr_term name = TR_NONE;
        if (node->rule < program->nrules) {
            const JudgmentRuleInfo *info = &program->rule_info[node->rule];
            name = info->names[b.local];
            for (uint32_t i = 0; i < program->rules[node->rule].locals; ++i)
                if (i != b.local && info->names[i] == name) { name = TR_NONE; break; }
        }
        if (name) judgment_print_term(out, program->context, name);
        else fprintf(out, "%" PRIu32, b.local);
        fputc(' ', out);
        receipt_print_term(out, program->context, cited, b.value);
        fputc(')', out);
    }
    fputc(')', out);
}

static bool judgment_write_derivation(FILE *out, const TcJudgments *program, const TcTerms *terms,
                                       const TcProofSlice *slice, bool shared) {
    ReceiptTerms numbered = {.context = program->context};
    const ReceiptTerms *cited = shared ? &numbered : NULL;
    if (shared && !receipt_cite_nodes(program, &numbered, slice->nodes, slice->count, true)) {
        receipt_free(&numbered);
        return false;
    }
    fputs("(derivation", out);
    if (cited) {
        fputc(' ', out);
        receipt_print_table(out, cited);
    }
    for (size_t i = 0; i < slice->count; ++i) {
        const tc_call_evidence *node = &slice->nodes[i];
        fputs(node->assumed ? " (assumption " : node->produced ? " (computed " : " (inference ", out);
        judgment_print_sequent(out, program, terms, node, cited);
        if (node->assumed) fprintf(out, " %zu", node->assumption);
        else if (node->produced) {
            fprintf(out, " %zu ", node->rule);
            tc_print(terms, (TcTerm)tr_term_code(program->context, node->produced), out);
            if (node->nparents) {
                fputs(" (parents", out);
                for (size_t p = 0; p < node->nparents; ++p) fprintf(out, " %zu", node->parents[p]);
                fputc(')', out);
            }
        } else {
            judgment_print_site(out, program, node, cited);
            fprintf(out, " (fresh %" PRIu32 " %" PRIu32 ") (parents", node->first_name, node->nfresh);
            for (size_t p = 0; p < node->nparents; ++p) fprintf(out, " %zu", node->parents[p]);
            fputs(") (reads", out);
            for (size_t j = 0; j < node->nreads; ++j) fprintf(out, " %" PRIu64, node->reads[j]);
            fputs(") (members", out);
            for (size_t j = 0; j < node->nmember_reads; ++j) fprintf(out, " %" PRIu32, node->member_reads[j].position);
            fputc(')', out);
        }
        fputc(')', out);
    }
    fputc(')', out);
    receipt_free(&numbered);
    return !ferror(out);
}

typedef struct {
    TcTerm proof;
    TcSortEntry *opened;
    size_t count;
} JudgmentComputation;

typedef struct {
    const tc_call_rule *rules;
    tr_ctx *context;
    const tc_call_evidence *receipt;
    JudgmentComputation *computations;
    bool computation_citations, computation_occurrences, computation_selections;
    TcTerm computation_constructors;
} JudgmentReplay;

typedef struct {
    size_t binding, nnames;
    tr_term *names;
    size_t *choice;
    tr_term *arguments;
    bool unresolved;
} ProofArguments;

static bool judgment_proof_binding(tr_ctx *context, const JudgmentSource *source, const tc_assumption *fact) {
    return fact->judgment == source->mode &&
           judgment_has_ports(context, fact->input, "proof-binding", source->parameter->captures);
}

static void judgment_proof_arguments_free(void *state) {
    ProofArguments *arguments = state;
    if (!arguments) return;
    free(arguments->names);
    free(arguments->choice);
    free(arguments->arguments);
    free(arguments);
}

static TcDecision judgment_candidate_formed(const JudgmentSource *source, const tc_producer_request *request,
                                             tr_ctx *context, const tr_term *arguments, uint64_t *remaining) {
    uint32_t count = source->parameter->parameters;
    TcTerms *terms = source->proof.terms;
    const ProgramView *program = source->proof.program;
    TcTerm small[16];
    TcTerm *values = count <= 16 ? small : calloc(count, sizeof(*values));
    if (!values) return TC_DECIDED_NO_MEMORY;
    TcInferredScope scope = {0};
    TcDecision status = judgment_bindings(terms, context, program, request->context, request->ncontext,
                                          &scope, remaining);
    for (uint32_t i = 0; status == TC_DECIDED_ADMITTED && i < count; ++i) {
        values[i] = tr_value_written(context, arguments[i]);
        if (!values[i]) status = TC_DECIDED_NO_MEMORY;
    }
    if (status == TC_DECIDED_ADMITTED)
        status = tc_telescope_formed(terms, program, source->parameter->telescope, values, count, &scope, remaining);
    free(scope.entry);
    if (values != small) free(values);
    return status;
}

static void judgment_advance_arguments(ProofArguments *cursor, uint32_t missing) {
    for (uint32_t i = missing; i > 0; --i) {
        if (++cursor->choice[i - 1] < cursor->nnames) return;
        cursor->choice[i - 1] = 0;
    }
    ++cursor->binding;
}

static tc_producer_answer judgment_proof_arguments(const tc_producer_request *request, void **state,
                                                    size_t *work, void *data) {
    const JudgmentSource *source = data;
    tr_ctx *context = tr_state_ctx(request->snapshot);
    if (request->input != tr_const(context, "proof-arguments"))
        return (tc_producer_answer){.status = TC_PRODUCER_COMPLETE};
    uint32_t count = source->parameter->parameters, captures = source->parameter->captures;
    uint32_t missing = count - captures;
    bool defined_here = source->parameter->body && !captures;
    ProofArguments *cursor = *state;
    if (!cursor) {
        cursor = calloc(1, sizeof(*cursor));
        if (!cursor) return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
        *state = cursor;
        cursor->names = calloc(request->ncontext ? request->ncontext : 1, sizeof(*cursor->names));
        cursor->choice = calloc(missing ? missing : 1, sizeof(*cursor->choice));
        cursor->arguments = calloc(count ? count : 1, sizeof(*cursor->arguments));
        if (!cursor->names || !cursor->choice || !cursor->arguments)
            return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
        for (size_t i = request->ncontext; i > 0; --i)
            if (request->context[i - 1].family == JUDGMENT_BINDING)
                cursor->names[cursor->nnames++] = request->context[i - 1].input;
    }
    if (missing && !cursor->nnames) return (tc_producer_answer){.status = TC_PRODUCER_COMPLETE};
    while (cursor->binding < request->ncontext || (defined_here && cursor->binding == request->ncontext)) {
        size_t selected = cursor->binding;
        const tc_assumption *fact = selected < request->ncontext ? &request->context[selected] : NULL;
        if (fact && !judgment_proof_binding(context, source, fact)) { ++cursor->binding; continue; }
        if (!*work) return (tc_producer_answer){.status = TC_PRODUCER_EXHAUSTED};
        uint64_t remaining = --*work;
        for (uint32_t i = 0; i < captures; ++i) cursor->arguments[i] = tr_term_arg(context, fact->input, i);
        for (uint32_t i = 0; i < missing; ++i) cursor->arguments[captures + i] = cursor->names[cursor->choice[i]];
        judgment_advance_arguments(cursor, missing);
        TcDecision status = judgment_candidate_formed(source, request, context, cursor->arguments, &remaining);
        *work = (size_t)remaining;
        if (status == TC_DECIDED_DECLINED) continue;
        if (status == TC_DECIDED_INTERRUPTED && *work) {
            cursor->unresolved = true;
            continue;
        }
        if (status != TC_DECIDED_ADMITTED)
            return (tc_producer_answer){.status = *work ? TC_PRODUCER_UNDECIDED : TC_PRODUCER_EXHAUSTED};
        TcTerm citation = tc_integer(source->proof.terms, fact ? (int64_t)selected + 1 : 0);
        tr_term tuple = tr_app(context, tr_symbol(context, "arguments", count), cursor->arguments);
        tr_term output = tuple ? tr_app(context, tr_symbol(context, "arguments", 1), &tuple) : TR_NONE;
        if (!output || !citation) return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
        return (tc_producer_answer){TC_PRODUCER_ANSWER, output, tr_code(context, citation)};
    }
    return (tc_producer_answer){.status = cursor->unresolved ? TC_PRODUCER_UNDECIDED : TC_PRODUCER_COMPLETE};
}

static tr_verdict judgment_replay_arguments(const JudgmentSource *source, const tc_call_evidence *node, tr_ctx *context) {
    if (node->input != tr_const(context, "proof-arguments") ||
        !judgment_has_ports(context, node->output, "arguments", 1)) return TR_REFUSED;
    TcTerms *terms = source->proof.terms;
    TcTerm citation = (TcTerm)tr_term_code(context, node->produced);
    if (tc_kind(terms, citation) != TC_INTEGER) return TR_REFUSED;
    int64_t slot = tc_value(terms, citation);
    tr_term arguments = tr_term_arg(context, node->output, 0);
    uint32_t count = source->parameter->parameters, captures = source->parameter->captures;
    if (!judgment_has_ports(context, arguments, "arguments", count)) return TR_REFUSED;
    if (!slot) return source->parameter->body && !captures ? TR_ADMITTED : TR_REFUSED;
    if (slot < 1 || (uint64_t)slot > node->ncontext) return TR_REFUSED;
    const tc_assumption *fact = &node->context[slot - 1];
    if (!judgment_proof_binding(context, source, fact)) return TR_REFUSED;
    for (uint32_t i = 0; i < captures; ++i)
        if (tr_term_arg(context, arguments, i) != tr_term_arg(context, fact->input, i)) return TR_REFUSED;
    for (uint32_t i = captures; i < count; ++i) {
        tr_term name = tr_term_arg(context, arguments, i);
        JudgmentContext scope = {context, node->context, node->ncontext};
        if (tr_term_kind(context, name) != TR_NAME ||
            !judgment_declared_name(tr_term_index(context, name), &scope)) return TR_REFUSED;
    }
    return TR_ADMITTED;
}

static tr_verdict judgment_replay_computation(const tc_call_evidence *node, size_t *work, void *data) {
    const JudgmentReplay *replay = data;
    const JudgmentSource *source = replay->rules[node->rule].producer->data;
    TcTerms *terms = source->proof.terms;
    tr_ctx *context = replay->context;
    if (source->parameter) return judgment_replay_arguments(source, node, context);
    TcTerm arguments = judgment_requested(source, context, node->input);
    TcGoal expected;
    if (!arguments || tr_term_kind(context, node->produced) != TR_CODE ||
        tr_term_kind(context, node->output) != TR_APP) return TR_REFUSED;
    uint64_t remaining = *work;
    TcDecision formed = judgment_source_goal(source, arguments, &expected, &remaining);
    *work = (size_t)remaining;
    if (formed != TC_DECIDED_ADMITTED) return judgment_formed(formed, remaining);
    uint32_t fields = tr_term_arity(context, node->output);
    if ((source->exact ? fields != 0 : fields != 1) ||
        strcmp(tr_symbol_name(context, tr_term_symbol(context, node->output)), "arguments")) return TR_REFUSED;
    int64_t code = tr_term_code(context, node->produced);
    if (code <= 0 || (uint64_t)code >= terms->nodes) return TR_REFUSED;
    TcTerm claim = (TcTerm)code;
    TcInferredScope opened = {0};
    TcDecision status = judgment_goal_scope(terms, context, source->proof.program, expected,
                                             node->context, node->ncontext, &opened, &remaining);
    TcOpenScope scope = {opened.entry, opened.count};
    if (status == TC_DECIDED_ADMITTED &&
        (tc_form_head(terms, claim, "witness") || tc_binder_tag(terms, claim) == TC_BINDER_APPLY)) {
        /* A witness may cite the sequent's names directly. Its boundary and
         * closure are determined by the judgment, then checked as usual. */
        if (!source->exact)
            expected.target = tr_value_written(context, tr_term_arg(context, node->output, 0));
        if (!expected.target) status = TC_DECIDED_DECLINED;
        else {
            claim = tc_close_proof_claim(terms, expected, scope, claim);
            if (!claim) status = TC_DECIDED_NO_MEMORY;
        }
    } else if (status == TC_DECIDED_ADMITTED) {
        TcTerm written;
        status = tc_open_premise_proof(terms, claim, scope, &written);
        if (status == TC_DECIDED_ADMITTED) {
            TcTerm from, to;
            TcTerm separator = expected.path ? tc_symbol(terms, "~>*", 3) :
                               expected.step ? tc_symbol(terms, "~>", 2) : tc_symbol(terms, "=", 1);
            bool wrapped = tc_form_head(terms, written, "compatible") && tc_length(terms, written) == 2;
            if (wrapped) written = tc_item(terms, written, 1);
            if (wrapped != (expected.places == TC_COMPATIBLE_PLACES) ||
                !tc_form_head(terms, written, "prove") || tc_length(terms, written) != 6 ||
                !tc_decode_endpoint_sorts(terms, tc_item(terms, written, 1), &from, &to) ||
                !tc_same_sort(terms, from, expected.sort) || !tc_same_sort(terms, to, expected.target_sort) ||
                tc_item(terms, written, 3) != separator) {
                status = TC_DECIDED_DECLINED;
            } else {
                TcTerm left = tc_item(terms, written, 2), right = tc_item(terms, written, 4);
                bool same = source->exact ? left == expected.source && right == expected.target :
                    tr_term_of(context, left) == tr_term_of(context, expected.source) &&
                    tr_term_of(context, right) == tr_term_arg(context, node->output, 0);
                if (!same) status = TC_DECIDED_DECLINED;
            }
        }
    }
    TcTerm checked = 0;
    TcJudgmentPremises calls = {.context = context, .count = node->nparents};
    ProgramView program = *source->proof.program;
    program.proof_occurrences = replay->computation_occurrences;
    program.proof_selections = replay->computation_selections;
    program.proof_constructors = replay->computation_constructors;
    if (status == TC_DECIDED_ADMITTED && calls.count) {
        calls.children = calloc(calls.count, sizeof(*calls.children));
        if (!calls.children) status = TC_DECIDED_NO_MEMORY;
        for (size_t i = 0; status == TC_DECIDED_ADMITTED && i < calls.count; ++i) {
            size_t id = node->parents[i];
            if (!id || id > (size_t)(node - replay->receipt)) { status = TC_DECIDED_DECLINED; break; }
            status = child_fact(source, scope, node, &replay->receipt[id - 1], &calls.children[i], &remaining);
        }
        program.judgments = &calls;
    }
    if (status == TC_DECIDED_ADMITTED)
        status = tc_check_proof_claim(terms, &program, source->proof.how, claim, &remaining,
                                      replay->computations ? &checked : NULL, replay->computation_citations);
    free(calls.children);
    if (status == TC_DECIDED_ADMITTED && replay->computations)
        replay->computations[node - replay->receipt] = (JudgmentComputation){checked, opened.entry, opened.count};
    else free(opened.entry);
    *work = (size_t)remaining;
    return status == TC_DECIDED_ADMITTED ? TR_ADMITTED : status == TC_DECIDED_DECLINED ? TR_REFUSED :
           status == TC_DECIDED_INTERRUPTED && !remaining ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
}

static tr_verdict judgment_unconditional_edge(TcTerms *terms, const ProgramView *formation, TcTerm edge) {
    if (tc_form_head(terms, edge, "structural") && tc_length(terms, edge) == 2) return TR_ADMITTED;
    if (tc_form_head(terms, edge, "symmetry") && tc_length(terms, edge) == 3)
        edge = tc_item(terms, edge, 2);
    uint32_t fields = tc_length(terms, edge);
    if (fields != 4 && fields != 5) return TR_NO_VERDICT;
    TcTerm action = tc_item(terms, edge, 0), label = tc_item(terms, edge, 1);
    TcDirection direction = action == tc_symbol(terms, "forward", 7) ? TC_FORWARD :
                           action == tc_symbol(terms, "reverse", 7) ? TC_REVERSE : TC_REWRITE;
    TcKind kind = tc_kind(terms, label);
    if (direction == TC_REWRITE || (kind != TC_SYMBOL && kind != TC_STRING)) return TR_NO_VERDICT;
    size_t length;
    const char *name = tc_bytes(terms, label, &length);
    bool found = false;
    for (size_t i = 0; i < formation->rules; ++i) {
        const TcStoredRule *rule = &formation->rule[i];
        const char *declared = formation->name + rule->name;
        if (rule->direction != direction || strlen(declared) != length || memcmp(declared, name, length))
            continue;
        if (fields != 4 || !rule->contextual || rule->reads || rule->takes != 1 || rule->makes != 1 ||
            rule->tells || rule->check_count)
            return TR_NO_VERDICT;
        found = true;
    }
    return found ? TR_ADMITTED : TR_REFUSED;
}

static tr_verdict judgment_structural_computation(const TcJudgments *program, TcTerms *terms,
                                                   const ProgramView *formation, const tc_call_evidence *node) {
    if (node->judgment != program->nmodes) return TR_NO_VERDICT;
    TcGoal goal;
    TcTerm input = tr_operand_written(program->context, node->input);
    if (!input || !judgment_exact_goal(terms, input, &goal) || goal.step)
        return TR_NO_VERDICT;
    TcTerm proof = (TcTerm)tr_term_code(program->context, node->produced);
    if (tc_form_head(terms, proof, "scope")) {
        proof = tc_item(terms, proof, 2);
        while (tc_binder_tag(terms, proof) == TC_BINDER_LAMBDA && tc_length(terms, proof) == 2)
            proof = tc_item(terms, proof, 1);
    }
    if (tc_form_head(terms, proof, "prove") && tc_length(terms, proof) == 6)
        proof = tc_item(terms, proof, 5);
    if (!tc_form_head(terms, proof, "witness")) return TR_NO_VERDICT;
    uint32_t length = tc_length(terms, proof);
    if (length == 1) return goal.source == goal.target ? TR_ADMITTED : TR_NO_VERDICT;
    for (uint32_t i = 1; i < length; ++i) {
        tr_verdict edge = judgment_unconditional_edge(terms, formation, tc_item(terms, proof, i));
        if (edge != TR_ADMITTED) return edge;
    }
    return TR_ADMITTED;
}

/* These derivations are closed under typed substitution and hypothesis
 * substitution. Tests that inspect the store or a term's representative
 * need premises that can be checked at the application site. */
static tr_verdict judgment_structural_body(const TcJudgments *program, TcTerms *terms,
                                           const ProgramView *formation, const tc_call_rule *rules,
                                           size_t nsites, const tc_call_evidence *body, size_t count,
                                           bool checked_apartness) {
    for (size_t i = 0; i < count; ++i) {
        const tc_call_evidence *node = &body[i];
        if (node->assumed) continue;
        if (node->rule >= nsites || rules[node->rule].judgment != node->judgment) return TR_REFUSED;
        if (node->produced) {
            tr_verdict computation = judgment_structural_computation(program, terms, formation, node);
            if (computation != TR_ADMITTED) return computation;
            continue;
        }
        const tc_call_rule *rule = &rules[node->rule];
        for (size_t j = 0; j < rule->ngoals; ++j) {
            const tc_call_goal *goal = &rule->goals[j];
            if (goal->kind == TC_CALL_EQUATION ||
                (checked_apartness && goal->kind == TC_CALL_APART)) continue;
            if (goal->kind != TC_CALL_PREMISE) return TR_NO_VERDICT;
            for (size_t k = 0; k < goal->as.call.nscope; ++k)
                if (goal->as.call.scope[k].kind != TC_SCOPE_WITH) return TR_NO_VERDICT;
        }
    }
    return TR_ADMITTED;
}

/* A proof under schematic parameters is a rule for every instantiation.
 * The computed root uses the proof engine's schematic checks. Its judgment
 * dependencies need the same substitution test as the body of a lemma.
 * For example, a test x != A may hold for a rigid x and fail at x := A. */
static bool judgment_schematic(const TcJudgments *program, const TcTerms *terms) {
    return program->proof_question && program->assumptions &&
           tc_length(terms, tc_item(terms, program->assumptions, 0)) > 1;
}

static tr_term judgment_abstract_parameters(tr_ctx *context, tr_term value,
                                             const tr_term *names, const tr_term *locals, uint32_t count) {
    for (uint32_t i = count; i > 0 && value; --i) value = tc_abstract_of(context, names[i - 1], value);
    return count && value ? tr_beta_reduce(context, value, locals, count) : value;
}

static bool judgment_lemma_rule(TcJudgments *program, TcTerms *terms, JudgmentLemma *lemma,
                                uint32_t mode, tc_call_rule *rule) {
    tr_ctx *context = program->context;
    uint32_t count = lemma->parameters;
    tr_term *names = calloc(count ? count : 1, sizeof(*names));
    tr_term *locals = calloc(count ? count : 1, sizeof(*locals));
    TcSortEntry *scope = calloc(count ? count : 1, sizeof(*scope));
    bool assumed = lemma->parameter && !lemma->body;
    size_t premises = lemma->ncontext - count + assumed;
    tc_call_goal *goals = premises ? calloc(premises, sizeof(*goals)) : NULL;
    bool ok = names && locals && scope && (!premises || goals);
    uint32_t parameter = 0;
    for (size_t i = 0; ok && i < lemma->ncontext; ++i) {
        const tc_assumption *entry = &lemma->context[i];
        if (entry->family != JUDGMENT_BINDING) continue;
        names[parameter] = entry->input;
        locals[parameter] = tr_local(context, parameter);
        scope[parameter] = (TcSortEntry){tr_value_written(context, entry->input),
                                        tr_value_written(context, entry->output)};
        ok = locals[parameter] && scope[parameter].name && scope[parameter].sort;
        ++parameter;
    }
    TcTerm result[] = {tc_symbol(terms, "result", 6), tc_symbol(terms, "Proof", 5)};
    if (ok) lemma->telescope = tc_close_telescope(terms, (TcOpenScope){scope, count}, tc_expression(terms, result, 2));
    ok = ok && lemma->telescope;
    size_t port = 0;
    if (ok && assumed) {
        tr_term binding = tr_app(context, tr_symbol(context, "proof-binding", lemma->captures), locals);
        tr_term unit = tr_app(context, tr_symbol(context, "arguments", 0), NULL);
        goals[port++] = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {
            .judgment = mode, .input = binding, .output = unit}};
        ok = binding && unit;
    }
    for (size_t i = 0; ok && i < lemma->ncontext; ++i) {
        const tc_assumption *entry = &lemma->context[i];
        if (entry->family == JUDGMENT_BINDING) continue;
        tr_term input = judgment_abstract_parameters(context, entry->input, names, locals, count);
        tr_term output = judgment_abstract_parameters(context, entry->output, names, locals, count);
        goals[port++] = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {
            .judgment = entry->judgment, .input = input, .output = output}};
        ok = input && output;
    }
    if (ok) {
        tr_term claim[] = {
            judgment_abstract_parameters(context, lemma->conclusion.input, names, locals, count),
            judgment_abstract_parameters(context, lemma->conclusion.output, names, locals, count),
        };
        tr_term input = tr_app(context, tr_symbol(context, "arguments", count), locals);
        tr_term output = claim[0] && claim[1] ? tr_app(context, tr_symbol(context, "arguments", 2), claim) : TR_NONE;
        ok = input && output;
        if (ok) *rule = (tc_call_rule){.judgment = mode, .locals = count, .input = input, .output = output,
                                     .goals = goals, .ngoals = premises};
    }
    free(scope);
    free(locals);
    free(names);
    if (!ok) free(goals);
    return ok;
}

typedef struct {
    tr_term **instances;
    tc_premise_instance_view *premises;
    size_t count, capacity;
} JudgmentObservationRecord;

static bool judgment_record_instance(void *data, size_t at, size_t rule,
                                     const tr_term *values, uint32_t count) {
    (void)rule;
    if (!count) return true;
    JudgmentObservationRecord *record = data;
    tr_term *copy = calloc(count, sizeof(*copy));
    if (!copy) return false;
    memcpy(copy, values, (size_t)count * sizeof(*values));
    record->instances[at] = copy;
    return true;
}

static bool judgment_record_premise(void *data, const tc_premise_instance_view *view) {
    JudgmentObservationRecord *record = data;
    tc_premise_instance_view *premises = judgment_grow(record->premises, record->count,
                                                       &record->capacity, sizeof(*premises));
    if (!premises) return false;
    record->premises = premises;
    tc_assumption *withs = view->nwiths ? calloc(view->nwiths, sizeof(*withs)) : NULL;
    if (view->nwiths && !withs) return false;
    if (withs) memcpy(withs, view->withs, view->nwiths * sizeof(*withs));
    tc_premise_instance_view saved = *view;
    saved.withs = withs;
    premises[record->count++] = saved;
    return true;
}

typedef struct {
    JudgmentObservationRecord observations;
    JudgmentComputation *computations;
    size_t count;
} JudgmentReading;

static void judgment_reading_free(JudgmentReading *reading) {
    JudgmentObservationRecord *record = &reading->observations;
    for (size_t i = 0; i < reading->count; ++i) {
        if (record->instances) free(record->instances[i]);
        if (reading->computations) free(reading->computations[i].opened);
    }
    for (size_t i = 0; i < record->count; ++i) free((void *)record->premises[i].withs);
    free(record->instances);
    free(record->premises);
    free(reading->computations);
}

/* Only a stable difference can discharge an inequality for all
 * substitutions. Descend through the same ordinary constructor or a
 * native binder. A free operand, an application or a collection can
 * change shape, so a difference there needs separate evidence. */
static tr_verdict judgment_apart(void *data, tr_term left, tr_term right, size_t *work) {
    JudgmentSites *sites = data;
    TcTerms *terms = sites->formation.terms;
    const ProgramView *syntax = sites->formation.program;
    tr_ctx *ctx = sites->program->context;
    TcTerm x = tr_value_written(ctx, left);
    TcTerm y = tr_value_written(ctx, right);
    if (!x || !y) return TR_NO_VERDICT;
    uint32_t *stack = NULL;
    size_t size = 0, capacity = 0;
    tr_verdict status = TR_NO_VERDICT;
    for (;;) {
        if (!*work) { status = TR_BUDGET_EXHAUSTED; break; }
        --*work;
        if (x != y) {
            uint32_t n = tc_length(terms, x), m = tc_length(terms, y);
            TcTerm a = n ? tc_item(terms, x, 0) : x;
            TcTerm b = m ? tc_item(terms, y, 0) : y;
            bool objects = tc_constructor(syntax, a) && tc_constructor(syntax, b);
            bool bodies = n == 2 && m == 2 && tc_binder_tag(terms, x) == TC_BINDER_LAMBDA &&
                          tc_binder_tag(terms, y) == TC_BINDER_LAMBDA;
            if (objects && a != b) { status = TR_ADMITTED; break; }
            if (bodies || (objects && n == m && !tc_element_sort(terms, syntax, a))) {
                for (uint32_t i = n; i > 1; --i) {
                    if (!*work) { status = TR_BUDGET_EXHAUSTED; goto done; }
                    --*work;
                    if (!tc_push_u32(realloc, &stack, &size, &capacity, tc_item(terms, x, i - 1)) ||
                        !tc_push_u32(realloc, &stack, &size, &capacity, tc_item(terms, y, i - 1)))
                        goto done;
                }
            }
        }
        if (!size) break;
        y = stack[--size];
        x = stack[--size];
    }
done:
    free(stack);
    return status;
}

/* The caller and its proved premise may write different orders of a set
 * or bag. Form both questions in their common scope. The proof itself
 * must still use its own addresses, its declared rule and its parents. */
static tr_verdict judgment_answers(void *data, tr_term request, const tc_call_evidence *reply, size_t *work) {
    const JudgmentSites *sites = data;
    TcTerms *terms = sites->formation.terms;
    const ProgramView *program = sites->formation.program;
    tr_ctx *context = sites->program->context;
    TcTerm given = tr_operand_written(context, request);
    TcTerm issued = tr_operand_written(context, reply->input);
    TcGoal asked, proved;
    if (!given || !issued || !judgment_exact_goal(terms, given, &asked) ||
        !judgment_exact_goal(terms, issued, &proved) || asked.step != proved.step ||
        asked.path != proved.path || asked.places != proved.places ||
        !tc_same_sort(terms, asked.sort, proved.sort) ||
        !tc_same_sort(terms, asked.target_sort, proved.target_sort)) return TR_REFUSED;

    uint64_t remaining = *work;
    TcInferredScope opened = {0};
    TcDecision status = judgment_goal_scope(terms, context, program, asked, reply->context,
                                            reply->ncontext, &opened, &remaining);
    if (status == TC_DECIDED_ADMITTED)
        status = tc_goal_scope(terms, program, proved, &opened, &remaining);
    TcOpenScope scope = {opened.entry, opened.count};
    if (status == TC_DECIDED_ADMITTED) status = tc_form_goal(terms, program, &asked, scope, &remaining);
    if (status == TC_DECIDED_ADMITTED) status = tc_form_goal(terms, program, &proved, scope, &remaining);
    free(opened.entry);
    *work = (size_t)remaining;
    if (status != TC_DECIDED_ADMITTED) return judgment_formed(status, remaining);
    return asked.source == proved.source && asked.target == proved.target ? TR_ADMITTED : TR_REFUSED;
}

static bool judgment_same_sort(void *data, tr_term left, tr_term right) {
    const JudgmentSites *sites = data;
    TcTerms *terms = sites->formation.terms;
    tr_ctx *context = sites->program->context;
    TcTerm a = tr_value_written(context, left);
    TcTerm b = tr_value_written(context, right);
    return a && b && tc_same_sort(terms, a, b);
}

static TcInputViews judgment_views(JudgmentSites *sites) {
    TcJudgments *program = sites->program;
    TcInputViews views = {.data = sites, .computation = (uint32_t)program->nmodes,
                          .answers = judgment_answers, .same_sort = judgment_same_sort};
    if (program->value_terms) {
        views.next = judgment_next_view;
        views.close = judgment_matches_close;
        views.normalize = judgment_normalize;
    }
    if (judgment_schematic(program, sites->formation.terms))
        views.apart = judgment_apart;
    return views;
}

/* Filter an unsupported rule instance before the answer table chooses
 * its representative. A later rule can prove the same output uniformly.
 * Typed replay checks the complete prefix with its supplied rule table. */
static tr_verdict judgment_premise_allowed(const JudgmentSites *sites, const tc_call_evidence *node) {
    if (!sites->rules || node->judgment == sites->program->nmodes ||
        !judgment_schematic(sites->program, sites->formation.terms)) return TR_ADMITTED;
    return judgment_structural_body(sites->program, sites->formation.terms, sites->formation.program,
                                    sites->rules, sites->count, node, 1, true);
}

/* A child can discard all of its arguments in its conclusion. Check its
 * sequent before sharing that answer with callers, so a badly sorted
 * suggestion cannot occupy the place of a later well-sorted witness. */
static tr_verdict judgment_answer_formed(const tc_call_evidence *node, size_t *work, const void *data) {
    const JudgmentSites *sites = data;
    tr_verdict allowed = judgment_premise_allowed(sites, node);
    if (allowed != TR_ADMITTED) return allowed;
    JudgmentFormation checking = {0};
    uint64_t remaining = *work;
    tr_verdict result = judgment_node_formation(sites->program, sites->formation.terms, sites->formation.program,
                                                node, &checking, &remaining);
    free(checking.names.entry);
    *work = (size_t)remaining;
    return result;
}

static tr_verdict judgment_history(const tc_call_evidence *history, size_t root, const uint32_t *visible,
                                   size_t nvisible, size_t *work, const void *data, uint32_t *key) {
    const JudgmentSites *sites = data;
    if (!root) return TR_REFUSED;
    tr_verdict allowed = judgment_premise_allowed(sites, &history[root - 1]);
    if (allowed != TR_ADMITTED) return allowed;
    uint64_t remaining = *work;
    tr_verdict status = judgment_formation_under(sites->program, sites->formation.terms, sites->formation.program,
                                                history, root, &remaining, visible, nvisible, key);
    *work = (size_t)remaining;
    return status;
}

static tc_call_formation judgment_formation_checks(const JudgmentSites *sites) {
    if (!sites->program->check_formation) return (tc_call_formation){0};
    return (tc_call_formation){.data = sites, .formed = judgment_answer_formed,
                              .requirements = judgment_history};
}

static tr_verdict judgment_replay_typed(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                       const tr_state *frame, const tc_call_rule *rules, size_t nsites,
                                       const tc_call_evidence *proof, size_t count, const tc_assumption *scope,
                                       size_t nscope, uint64_t *budget, JudgmentReading *reading) {
    tc_replay_observer observer = {0};
    if (reading) {
        reading->count = count;
        reading->observations.instances = calloc(count, sizeof(*reading->observations.instances));
        if (program->computations) reading->computations = calloc(count, sizeof(*reading->computations));
        if (!reading->observations.instances || (program->computations && !reading->computations)) return TR_NO_VERDICT;
        observer = (tc_replay_observer){.observe = judgment_record_instance, .data = &reading->observations,
            .premise = program->premise_scopes ? judgment_record_premise : NULL};
    }
    JudgmentSites sites = {.program = program, .formation = {terms, formation, NULL}};
    observer.formation = judgment_formation_checks(&sites);
    JudgmentReplay replay = {rules, program->context, proof, reading ? reading->computations : NULL,
                              program->computation_citations, program->computation_occurrences,
                              program->computation_selections, program->computation_constructors};
    size_t work = (size_t)*budget;
    tr_verdict status = tc_replay_with_views(frame, rules, nsites, proof, count, scope, nscope,
                          tc_set_providers, tc_set_nproviders, judgment_replay_computation,
                          &replay, &work, &observer, judgment_views(&sites));
    *budget = work;
    if (status == TR_ADMITTED && count > 1 && judgment_schematic(program, terms))
        status = judgment_structural_body(program, terms, formation, rules, nsites, proof, count - 1, true);
    return status == TR_ADMITTED ? judgment_derivation_formation(program, terms, formation, proof, count, budget) : status;
}

static tr_verdict judgment_prepare_lemmas(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                          tc_call_rule *sites, size_t *nsites, uint64_t budget,
                                          JudgmentReading *definitions, FILE *out) {
    tr_state *frame = tr_state_new(program->context);
    if (!frame) return TR_NO_VERDICT;
    tr_verdict outcome = TR_ADMITTED;
    for (size_t i = 0; i < program->nlemmas; ++i) {
        JudgmentLemma *lemma = &program->lemmas[i];
        const char *declaration = lemma->parameter ? "parameter" : "lemma";
        tr_verdict structural = judgment_structural_body(program, terms, formation, sites, *nsites,
                                                          lemma->body, lemma->count, false);
        if (structural != TR_ADMITTED) {
            if (out) fprintf(out, "(%s %s %s)\n", declaration, lemma->name,
                             structural == TR_NO_VERDICT ? "needs-obligations" : "invalid");
            outcome = structural;
            break;
        }
        tr_verdict verdict = TR_REFUSED;
        if (judgment_open_context(program->context, lemma->context, lemma->ncontext, 0)) {
            if (lemma->body) {
                verdict = judgment_replay_typed(program, terms, formation, frame, sites, *nsites, lemma->body,
                            lemma->count, lemma->context, lemma->ncontext, &budget, definitions ? &definitions[i] : NULL);
            } else {
                JudgmentContext context = {program->context, lemma->context, lemma->ncontext};
                tc_call_evidence claim = {.judgment = lemma->conclusion.mode, .input = lemma->conclusion.input,
                    .output = lemma->conclusion.output, .context = lemma->context, .ncontext = lemma->ncontext};
                if (tr_term_visit_names(program->context, claim.input, 0, judgment_declared_name, &context) &&
                    tr_term_visit_names(program->context, claim.output, 0, judgment_declared_name, &context))
                    verdict = judgment_derivation_formation(program, terms, formation, &claim, 1, &budget);
            }
        }
        if (verdict == TR_ADMITTED) {
            if (judgment_lemma_rule(program, terms, lemma, (uint32_t)(program->nmodes + 1 + i), &sites[*nsites])) {
                ++*nsites;
                if (out) fprintf(out, "(%s %s %s)\n", declaration, lemma->name, lemma->body ? "checked" : "assumed");
                continue;
            }
            verdict = TR_NO_VERDICT;
        }
        const char *value = verdict == TR_REFUSED ? "invalid" : verdict == TR_BUDGET_EXHAUSTED ? "incomplete" : "undecided";
        if (out) fprintf(out, "(%s %s %s)\n", declaration, lemma->name, value);
        outcome = verdict;
        break;
    }
    tr_state_free(frame);
    return outcome;
}

static bool judgment_prepare_parameter_calls(TcJudgments *program, JudgmentProof proof,
                                              tc_call_rule *sites, size_t *nsites, JudgmentSource *sources) {
    tr_ctx *context = program->context;
    for (size_t i = 0; i < program->nlemmas; ++i) {
        const JudgmentLemma *lemma = &program->lemmas[i];
        if (!lemma->parameter) continue;
        uint32_t mode = (uint32_t)(program->nmodes + 1 + i);
        JudgmentSource *source = sources++;
        *source = (JudgmentSource){.producer = {.next = judgment_proof_arguments, .close = judgment_proof_arguments_free, .data = source},
                                  .proof = proof, .parameter = lemma, .mode = mode};
        sites[(*nsites)++] = (tc_call_rule){.judgment = mode, .producer = &source->producer};
        tr_term input = tr_local(context, 0), output = tr_local(context, 1), values = tr_local(context, 2);
        tr_term arguments = tr_app(context, tr_symbol(context, "arguments", 1), &values);
        tr_term claim = tr_app(context, tr_symbol(context, "arguments", 2), (tr_term[]){input, output});
        tc_call_goal *goals = calloc(2, sizeof(*goals));
        if (!goals) return false;
        goals[0] = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {
            .judgment = mode, .input = tr_const(context, "proof-arguments"), .output = arguments}};
        goals[1] = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {
            .judgment = mode, .input = values, .output = claim}};
        sites[(*nsites)++] = (tc_call_rule){.judgment = lemma->conclusion.mode, .locals = 3,
            .input = input, .output = output, .goals = goals, .ngoals = 2, .origin = lemma};
    }
    return true;
}

static bool receipt_cite_reading(const TcJudgments *program, ReceiptTerms *cited,
                                 const tc_call_evidence *proof, const JudgmentReading *reading) {
    const JudgmentObservationRecord *record = &reading->observations;
    for (size_t i = 0; i < reading->count; ++i) {
        const tc_call_evidence *node = &proof[i];
        if (node->assumed || node->produced || node->rule >= program->nrules || !record->instances[i]) continue;
        for (uint32_t j = 0; j < program->rules[node->rule].locals; ++j) {
            tr_term value = record->instances[i][j];
            if (value && !receipt_cite(cited, value)) return false;
        }
    }
    for (size_t i = 0; i < record->count; ++i) {
        const tc_premise_instance_view *view = &record->premises[i];
        for (size_t k = 0; k < view->nwiths; ++k) {
            const tc_assumption *fact = &view->withs[k];
            if (!receipt_cite_ports(program, cited, fact->judgment, fact->input, fact->output)) return false;
        }
    }
    return true;
}

static void judgment_print_instances(FILE *out, const TcJudgments *program, const tc_call_evidence *proof,
                                     size_t count, tr_term *const *instances, const ReceiptTerms *cited) {
    fputs("(instances", out);
    for (size_t i = 0; i < count; ++i) {
        const tc_call_evidence *node = &proof[i];
        if (node->assumed || node->produced || node->rule >= program->nrules) continue;
        const tc_call_rule *rule = &program->rules[node->rule];
        const tr_term *names = program->rule_info[node->rule].names;
        const tr_term *values = instances[i];
        fprintf(out, " (instance %zu %zu (", i + 1, node->rule);
        bool first = true;
        for (uint32_t j = 0; j < rule->locals; ++j) {
            if (!values || !values[j]) continue;
            if (!first) fputc(' ', out);
            first = false;
            fputc('(', out);
            judgment_print_term(out, program->context, names[j]);
            fputc(' ', out);
            receipt_print_term(out, program->context, cited, values[j]);
            fputc(')', out);
        }
        fputs("))", out);
    }
    fputc(')', out);
}

static void judgment_print_premises(FILE *out, const TcJudgments *program, const TcTerms *terms,
                                    const JudgmentObservationRecord *record, const ReceiptTerms *cited) {
    fputs("(premises", out);
    for (size_t i = 0; i < record->count; ++i) {
        const tc_premise_instance_view *view = &record->premises[i];
        fprintf(out, " (premise %zu %zu %zu (openings", view->node + 1, view->port + 1, view->cited);
        for (size_t j = 0; j < view->nopenings; ++j)
            fprintf(out, " @%" PRIu32, view->first_fresh + view->openings[j]);
        fputs(") (changes", out);
        size_t with = 0;
        for (size_t j = 0; j < view->nchanges; ++j) {
            const tc_scope *change = &view->changes[j];
            if (change->kind == TC_SCOPE_WITH) {
                const tc_assumption *fact = &view->withs[with++];
                fputs(" (with ", out);
                judgment_print_context_entry(out, program, terms, fact, cited);
                fputc(')', out);
            } else {
                fputs(" (reset", out);
                for (size_t k = 0; k < change->nfamilies; ++k) fprintf(out, " %" PRIu32, change->families[k]);
                fputc(')', out);
            }
        }
        fputs("))", out);
    }
    fputc(')', out);
}

static void judgment_print_computations(FILE *out, const TcTerms *terms,
                                        const JudgmentComputation *computations, size_t count) {
    fputs("(computations", out);
    for (size_t i = 0; i < count; ++i) {
        const JudgmentComputation *entry = &computations[i];
        if (!entry->proof) continue;
        fprintf(out, " (computation %zu (openings", i + 1);
        for (size_t j = 0; j < entry->count; ++j) {
            fputc(' ', out);
            tc_print(terms, entry->opened[j].name, out);
        }
        fputs(") ", out);
        tc_print(terms, entry->proof, out);
        fputc(')', out);
    }
    fputc(')', out);
}

static void judgment_print_reading(FILE *out, const TcJudgments *program, const TcTerms *terms,
                                   const tc_call_evidence *proof, const JudgmentReading *reading, char separator,
                                   const ReceiptTerms *cited) {
    judgment_print_instances(out, program, proof, reading->count, reading->observations.instances, cited);
    fputc(separator, out);
    if (program->premise_scopes) {
        judgment_print_premises(out, program, terms, &reading->observations, cited);
        fputc(separator, out);
    }
    if (reading->computations) {
        judgment_print_computations(out, terms, reading->computations, reading->count);
        fputc(separator, out);
    }
}

/* A short proof question has the same verdict as its checked root.
 * The word "refused" is reserved for exhausted search without an answer. */
static void judgment_proof_status(FILE *out, const TcJudgments *js, tr_verdict status, bool stale,
                                  bool replay, uint64_t used) {
    TcGoal goal = js->listing;
    goal.places = js->places;
    const char *answer = stale ? "stale" :
        status == TR_BUDGET_EXHAUSTED ? "unfinished" : status == TR_NO_VERDICT ? "undecided" :
        status == TR_ADMITTED ? (goal.source ? "complete" : replay ? "checked" : "proved") :
        replay ? "invalid-witness" : "refused";
    tc_print_goal_status(out, goal, js->assumptions != 0, false, answer, used);
}

/* The requested sequent extends the declared signature with free
 * names. A child sequent or an assignment cannot extend it further. */
static TcTerm judgment_free_context(TcJudgments *program, TcTerms *terms, tr_term input, tr_term output,
                                     const tc_assumption *context, size_t count) {
    if (count > (UINT32_MAX - 3) / 2) return 0;
    TcTerm small[8];
    size_t capacity = 2 * count + 3;
    TcTerm *values = capacity <= 8 ? small : calloc(capacity, sizeof(*values));
    if (!values) return 0;
    uint32_t length = 0;
    if (judgment_listing(program, (uint32_t)program->nmodes, input)) {
        /* The request of a listing names no term. Its question is the goal
         * to be listed, whose target is given or open. */
        values[length++] = program->listing.sort;
        values[length++] = program->listing.source;
        if (program->listing.target) values[length++] = program->listing.target;
    } else {
        values[length++] = tr_term_written(program->context, input);
        if (output) values[length++] = tr_term_written(program->context, output);
    }
    for (size_t i = 0; i < count; ++i) {
        const tc_assumption *fact = &context[i];
        if (fact->input) values[length++] = tr_term_written(program->context, fact->input);
        if (fact->output) values[length++] = tr_term_written(program->context, fact->output);
    }
    bool valid = true;
    for (uint32_t i = 0; i < length; ++i) valid &= values[i] != 0;
    TcTerm result = valid ? tc_expression(terms, values, length) : 0;
    if (values != small) free(values);
    return result;
}

static void judgment_replay(TcJudgments *program, TcProgram *store, ProgramView *formation,
                            const tc_call_rule *rules, size_t nsites, const TcJudgmentStore *host,
                            JudgmentEntry *entry, uint64_t budget, const JudgmentReading *definitions, FILE *out) {
    uint64_t initial = budget;
    tr_verdict status = TR_REFUSED;
    bool stale = false;
    JudgmentReading reading = {0};
    TcTerms *terms = tc_program_terms(store);
    const tc_call_evidence *root = &program->receipt[program->nreceipt - 1];
    const JudgmentMode *mode = judgment_interface(program, root->judgment);
    const JudgmentConclusion *expected = &program->expected_root;
    bool matches = !expected->input || root->judgment == expected->mode;
    tr_term input = root->input, output = root->output;
    if (expected->input && matches && root->judgment < program->nmodes && program->value_terms) {
        JudgmentSites sites = {.program = program};
        size_t work = (size_t)budget;
        tr_verdict result = TR_ADMITTED;
        if (input != expected->input) result = judgment_normalize(&sites, &input, &work);
        if (result == TR_ADMITTED && output != expected->output)
            result = judgment_normalize(&sites, &output, &work);
        budget = work;
        matches = result == TR_ADMITTED;
        if (!matches) status = result;
    }
    matches = matches && (!expected->input || output == expected->output);
    if (expected->input && matches && input != expected->input) {
        matches = false;
        /* A computed proof answers the formed question. Its endpoints
         * can have reduced applications that were present in the request.
         * The rule, scope, direction and data ports remain exact. */
        if (program->proof_question && root->judgment == program->nmodes) {
            JudgmentSites sites = {.program = program, .formation = {terms, formation, NULL}};
            size_t work = (size_t)budget;
            tr_verdict result = judgment_answers(&sites, expected->input, root, &work);
            budget = work;
            matches = result == TR_ADMITTED;
            if (!matches) status = result;
        }
    }
    if (program->unavailable_point) status = TR_NO_VERDICT;
    else if (matches && mode && !mode->provider && !mode->command) {
        formation->question_input = judgment_free_context(program, terms, root->input, root->output,
                                                          program->receipt_context, program->nreceipt_context);
        formation->question_output = 0;
        formation->reading_witness = true;
        if (!formation->question_input ||
            !judgment_entry(program, store, host, entry)) status = TR_NO_VERDICT;
        else {
            if (program->open_receipt)
                status = judgment_open_context(program->context, program->receipt_context, program->nreceipt_context,
                                                tr_names(entry->frame)) ? TR_ADMITTED : TR_REFUSED;
            else if (root->judgment == program->nmodes) status = TR_ADMITTED; /* typed replay checks both endpoints */
            else status = judgment_formation(program, terms, formation, mode, root->input, root->output, NULL, &budget);
            if (status == TR_ADMITTED)
                status = judgment_replay_typed(program, terms, formation, entry->frame, rules, nsites,
                            program->receipt, program->nreceipt, program->receipt_context, program->nreceipt_context,
                            &budget, program->instances ? &reading : NULL);
            stale = host && host->revision && host->revision(host->ops.store) != entry->revision;
        }
    }
    if (terms->failed) {   /* no answer: judgments_answer reports it */
        judgment_reading_free(&reading);
        return;
    }
    if (program->proof_question) {
        if (program->read_question && !stale && status == TR_ADMITTED) {
            TcProofSlice slice = {.nodes = program->receipt, .count = program->nreceipt};
            fputs(program->assumptions ? "(conditional-proof-reading " : "(proof-reading ", out);
            if (!judgment_write_derivation(out, program, terms, &slice, program->shared_receipt))
                status = TR_NO_VERDICT;
            fputs(")\n", out);
        }
        judgment_proof_status(out, program, status, stale, true, initial - budget);
        return;
    }
    ReceiptTerms numbered = {.context = program->context};
    const ReceiptTerms *cited = NULL;
    if (!stale && status == TR_ADMITTED && program->shared_receipt) {
        bool ok = receipt_cite_nodes(program, &numbered, root, 1, false) &&
                  (!program->instances || receipt_cite_reading(program, &numbered, program->receipt, &reading));
        for (size_t i = 0; ok && program->definitions && definitions && i < program->nlemmas; ++i)
            ok = receipt_cite_reading(program, &numbered, program->lemmas[i].body, &definitions[i]);
        if (ok) cited = &numbered;
        else status = TR_NO_VERDICT;
    }
    const char *word = stale ? "stale" : status == TR_ADMITTED ? "checked" : status == TR_REFUSED ? "invalid" :
                       status == TR_BUDGET_EXHAUSTED ? "incomplete" : "undecided";
    fprintf(out, "(%s %s", program->open_receipt ? "sequent-proof" : "judgment-proof", word);
    if (!stale && status == TR_ADMITTED) {
        if (cited) {
            fputs(" (shared ", out);
            receipt_print_table(out, cited);
            fputc(' ', out);
            judgment_print_sequent(out, program, terms, root, cited);
            fputc(')', out);
        } else if (program->open_receipt) {
            fputc(' ', out);
            judgment_print_sequent(out, program, terms, root, NULL);
        } else {
            fprintf(out, " (%s ", judgment_name(program, root->judgment));
            judgment_print_term(out, program->context, root->input);
            fputc(' ', out);
            judgment_print_term(out, program->context, root->output);
            fputc(')', out);
        }
    }
    fputs(")\n", out);
    if (!stale && status == TR_ADMITTED && program->instances) {
        judgment_print_reading(out, program, terms, program->receipt, &reading, '\n', cited);
        if (program->definitions) {
            fputs("(definitions", out);
            for (size_t i = 0; definitions && i < program->nlemmas; ++i) {
                if (!definitions[i].count) continue;
                fprintf(out, " (definition %zu ", i);
                judgment_print_reading(out, program, terms, program->lemmas[i].body, &definitions[i], ' ', cited);
                fputc(')', out);
            }
            fputs(")\n", out);
        }
    }
    receipt_free(&numbered);
    judgment_reading_free(&reading);
}

static void judgment_free_readings(JudgmentReading *readings, size_t count) {
    for (size_t i = 0; readings && i < count; ++i) judgment_reading_free(&readings[i]);
    free(readings);
}

/* A result can hide its parameters. Check every assigned field in its
 * own sort before sharing the answer, and again on independent replay. */
static tr_verdict judgment_parameters_formed(const void *data, size_t rule,
                                              const tc_assumption *context, size_t ncontext,
                                              const tr_term *values, uint32_t count, size_t *work) {
    const JudgmentSites *sites = data;
    TcJudgments *program = sites->program;
    TcTerms *terms = sites->formation.terms;
    ProgramView local = *sites->formation.program;
    if (sites->question) {
        local.question_input = sites->question;
        local.question_output = 0;
        local.reading_witness = true;
    }
    const ProgramView *formation = &local;
    if (rule >= program->nrules || count != program->rules[rule].parameters) return TR_REFUSED;
    TcTerm type = program->rule_info[rule].telescope;
    TcTerm *fields = calloc(count, sizeof(*fields));
    if (!fields) return TR_NO_VERDICT;
    TcInferredScope scope = {0};
    uint64_t remaining = *work;
    TcDecision status = judgment_bindings(terms, program->context, formation, context, ncontext, &scope, &remaining);
    for (uint32_t i = 0; i < count && status == TC_DECIDED_ADMITTED; ++i) {
        fields[i] = tr_value_written(program->context, values[i]);
        if (!fields[i]) status = TC_DECIDED_INTERRUPTED;
    }
    if (status == TC_DECIDED_ADMITTED)
        status = tc_telescope_formed(terms, formation, type, fields, count, &scope, &remaining);
    free(scope.entry);
    free(fields);
    *work = (size_t)remaining;
    return judgment_formed(status, remaining);
}

/* A ground question fixes the answer being sought. Infinite streams
 * belong only to positive searches with a declared formation judgment. */
static bool judgment_enumerates(const TcJudgments *program, JudgmentQuery query) {
    const JudgmentMode *mode = judgment_interface(program, query.mode);
    return (query.expected || program->listing.source) && !mode->command &&
        (program->check_formation || mode->sorts || mode->telescope);
}

/* Instantiating a field may determine the next one. An unresolved
 * value occupies its place in the prefix, so independent later domains
 * are still usable. A caller with a custom theory may change heads. */
static tr_verdict judgment_domain(void *data, size_t rule, const tr_state *world,
                                  const tr_term *locals, uint32_t before, size_t *work, TcTerm *sort) {
    JudgmentSites *sites = data;
    TcJudgments *program = sites->program;
    TcTerms *terms = sites->formation.terms;
    *sort = 0;
    if (tr_state_has_theory(world) || tr_state_rational(world) || tr_state_eta(world) ||
        tr_state_pair_eta(world) || tr_state_bubble_count(world)) return TR_ADMITTED;
    if (rule >= program->nrules || before >= program->rules[rule].parameters) return TR_NO_VERDICT;
    TcTerm type = program->rule_info[rule].telescope;
    if (!type) return TR_ADMITTED;
    if (*work < before) return TR_BUDGET_EXHAUSTED;
    TcTerm small[16];
    TcTerm *prefix = before <= 16 ? small : calloc(before, sizeof(*prefix));
    if (!prefix) return TR_NO_VERDICT;
    tr_verdict result = TR_ADMITTED;
    for (uint32_t i = 0; i < before; ++i) {
        tr_term field;
        result = tr_resolve_checked(world, locals[i], &field);
        if (result != TR_ADMITTED) break;
        uint32_t names;
        prefix[i] = 0;
        if (field && tr_term_closed_scope(program->context, field, &names)) {
            prefix[i] = tr_value_written(program->context, field);
            if (!prefix[i]) { result = TR_NO_VERDICT; break; }
        }
    }
    if (result == TR_ADMITTED) {
        uint64_t remaining = *work;
        TcDecision status = tc_telescope_domain(terms, type, prefix, before, sort, &remaining);
        *work = (size_t)remaining;
        result = status == TC_DECIDED_DECLINED ? TR_NO_VERDICT : judgment_formed(status, remaining);
    }
    if (prefix != small) free(prefix);
    return result;
}

static tr_verdict judgment_candidate(void *data, size_t index, TcTerm sort, bool contextual,
                                     size_t *work, tr_term *closed) {
    JudgmentSites *sites = data;
    tr_ctx *context = sites->program->context;
    /* Identity is the first projection in a nonempty context. */
    if (!index) {
        *closed = tr_lam(context, tr_bvar(context, 0));
        return *closed ? TR_ADMITTED : TR_NO_VERDICT;
    }
    TcTerm value;
    uint64_t remaining = *work;
    ProgramView local = *sites->formation.program;
    local.question_input = sites->question;
    local.question_output = 0;
    TcDecision status = tc_term_at(sites->formation.terms, &local, &sites->proposals,
                                   index - 1, sort, contextual, &value, &remaining);
    *work = (size_t)remaining;
    if (status == TC_DECIDED_DECLINED) return TR_REFUSED;
    if (status != TC_DECIDED_ADMITTED) return remaining ? TR_NO_VERDICT : TR_BUDGET_EXHAUSTED;
    *closed = tr_term_of(context, value);
    return *closed ? TR_ADMITTED : TR_NO_VERDICT;
}

static tc_query_cursor *judgment_open_search(tr_state *frame, JudgmentSites *sites, JudgmentQuery query,
                                              size_t budget, const tc_call_reader *reader,
                                              const tc_call_provider *providers, size_t nproviders,
                                              bool (*current)(void *)) {
    bool generate = judgment_enumerates(sites->program, query);
    sites->question = 0;
    if (generate || query.candidates) {
        sites->question = judgment_free_context(sites->program, sites->formation.terms, query.input,
                                                query.expected, query.context, query.ncontext);
        if (!sites->question) return NULL;
    }
    /* A proof of each endpoint and all proofs of each endpoint are
     * different observations. The table already keeps a checked witness
     * per answer, including answers reached on different resumptions. */
    bool forest = query.rank || !sites->program->proof_question ||
                  tc_observe_proofs(sites->program->listing.observation);
    tc_query_candidates offered = {
        .values = query.candidates, .formation = judgment_formation_checks(sites),
        .derivations = query.derive && forest, .rank = query.rank};
    /* A listing may never close. Share its budget between generating a
     * prefix and checking it, so even an infinite producer can return
     * checked edges. Replay receives all unspent work as well. */
    if (sites->program->listing.source) budget -= budget / 2;
    tc_query_cursor *cursor = tc_query_open_under(frame, sites->rules, sites->count, query.mode,
        query.input, query.context, query.ncontext, budget, reader, providers, nproviders, current, offered);
    tc_query_input_views(cursor, judgment_views(sites));
    if (generate && cursor) {
        /* Each query has its own support, even when the rules and
         * their judgment index are reused by the next query. */
        tc_term_supply_free(sites->proposals);
        sites->proposals = NULL;
        TcArgumentStream source = {.domain = judgment_domain, .at = judgment_candidate};
        tc_query_enumerate_arguments(cursor, query.expected, source, sites);
    }
    return cursor;
}

static void judgment_sites_close(JudgmentSites *sites) {
    tc_term_supply_free(sites->proposals);
    for (size_t i = sites->first_owned_goals; i < sites->count; ++i)
        free((void *)sites->owned_rules[i].goals);
    free(sites->calls);
    free(sites->sources);
    free(sites->owned_rules);
}

static bool judgment_sites_open(TcJudgments *program, JudgmentProof proof_view, uint64_t budget,
                                JudgmentReading *definitions, FILE *out, JudgmentSites *result) {
    TcTerms *terms = proof_view.terms;
    size_t nsites = program->nrules, nobservations = program->proofs;
    for (size_t i = 0; i < program->nmodes; ++i)
        nobservations += program->modes[i].observation != JUDGMENT_RULES;
    size_t nparameters = 0;
    for (size_t i = 0; i < program->nlemmas; ++i) nparameters += program->lemmas[i].parameter;
    tc_call_rule *sites = NULL;
    JudgmentSource *sources = NULL;
    if (nobservations || program->nlemmas || program->check_parameters) {
        if (nobservations > SIZE_MAX - nsites || program->nlemmas > SIZE_MAX - nsites - nobservations ||
            nparameters > (SIZE_MAX - nsites - nobservations - program->nlemmas) / 2) return false;
        sites = calloc(nsites + nobservations + program->nlemmas + 2 * nparameters, sizeof(*sites));
        size_t count = nobservations + nparameters;
        sources = count ? calloc(count, sizeof(*sources)) : NULL;
        if (!sites || (count && !sources)) { free(sites); free(sources); return false; }
        if (nsites) memcpy(sites, program->rules, nsites * sizeof(*sites));
        for (size_t i = 0; i < program->nrules; ++i) {
            if (!program->rule_info[i].telescope) continue;
            sites[i].check_parameters = judgment_parameters_formed;
            sites[i].parameter_data = result;
        }
        size_t next = 0;
        for (size_t i = 0; i < program->nmodes; ++i) {
            const JudgmentMode *mode = &program->modes[i];
            if (mode->observation == JUDGMENT_RULES) continue;
            JudgmentSource *source = &sources[next++];
            *source = (JudgmentSource){.producer = {.next = judgment_source_next, .close = judgment_source_close, .data = source},
                .proof = proof_view, .mode = (uint32_t)i};
            sites[nsites++] = (tc_call_rule){.judgment = (uint32_t)i, .producer = &source->producer};
        }
        if (program->proofs) {
            JudgmentSource *source = &sources[next];
            *source = (JudgmentSource){.producer = {.next = judgment_source_next, .close = judgment_source_close, .data = source},
                                       .proof = proof_view, .exact = true};
            sites[nsites++] = (tc_call_rule){.judgment = (uint32_t)program->nmodes, .producer = &source->producer};
        }
    }
    *result = (JudgmentSites){.rules = sites ? sites : program->rules, .count = nsites,
                               .first_owned_goals = nsites, .owned_rules = sites, .sources = sources,
                               .declarations = TR_ADMITTED, .program = program, .formation = proof_view};
    if (nobservations) {
        size_t ncalls = 0;
        if (!relation_dependencies(program, &proof_view, &result->calls, &ncalls)) {
            judgment_sites_close(result);
            return false;
        }
        for (size_t i = 0; i < nobservations; ++i) {
            sources[i].declarations = program;
            sources[i].producer.calls = result->calls;
            sources[i].producer.ncalls = ncalls;
        }
    }
    if (program->nlemmas)
        result->declarations = judgment_prepare_lemmas(program, terms, proof_view.program, sites,
                                                        &result->count, budget, definitions, out);
    if (result->declarations == TR_ADMITTED && nparameters &&
        !judgment_prepare_parameter_calls(program, proof_view, sites, &result->count, sources + nobservations)) {
        judgment_sites_close(result);
        return false;
    }
    return true;
}

static tr_verdict judgment_check_input(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                       JudgmentQuery query, uint64_t *remaining) {
    if (program->unavailable_point) return TR_NO_VERDICT;
    if (judgment_listing(program, query.mode, query.input)) {
        TcInferredScope opened = {0};
        TcDecision status = tc_goal_scope(terms, formation, program->listing, &opened, remaining);
        free(opened.entry);
        return judgment_formed(status, *remaining);
    }
    if (!query.open && query.mode < program->nmodes)
        return judgment_formation(program, terms, formation, &program->modes[query.mode], query.input,
                                  query.expected, NULL, remaining);
    JudgmentContext context = {program->context, query.context, query.ncontext};
    if (!judgment_open_context(program->context, query.context, query.ncontext, 0) ||
        !tr_term_visit_names(program->context, query.input, 0, judgment_declared_name, &context) ||
        !tr_term_visit_names(program->context, query.expected, 0, judgment_declared_name, &context))
        return TR_REFUSED;
    tc_call_evidence node = {.judgment = query.mode, .input = query.input, .output = query.expected,
                             .context = query.context, .ncontext = query.ncontext};
    JudgmentFormation checking = {0};
    tr_verdict status;
    if (query.mode == JUDGMENT_BINDING) {
        status = judgment_context_formation(program, terms, formation, query.context, query.ncontext,
                                            &checking, remaining);
        if (status == TR_ADMITTED) {
            TcTerm value = tr_value_written(program->context, query.input);
            TcTerm sort = tr_value_written(program->context, query.expected);
            TcDecision decision = value && sort ? tc_infer_formation(terms, formation, value, sort, &checking.names, remaining)
                                                : TC_DECIDED_NO_MEMORY;
            status = judgment_formed(decision, *remaining);
        }
    } else {
        status = judgment_node_formation(program, terms, formation, &node, &checking, remaining);
    }
    free(checking.names.entry);
    return status;
}

static void judgment_write_refusal(FILE *out, const char *name, tr_verdict formed) {
    fprintf(out, "(queried %s %s)\n", name, formed == TR_REFUSED ? "refused" :
            formed == TR_BUDGET_EXHAUSTED ? "incomplete" : "undecided");
}

static void judgment_write_formation(FILE *out, const TcJudgments *program, const TcTerms *terms,
                                     JudgmentQuery query) {
    if (query.mode == JUDGMENT_BINDING) {
        fputs("(formed-term ", out);
        judgment_print_term(out, program->context, query.expected);
        fputc(' ', out);
        judgment_print_term(out, program->context, query.input);
        fputs(")\n", out);
        return;
    }
    const JudgmentMode *mode = judgment_interface(program, query.mode);
    fprintf(out, "(formed-judgment (%s", mode->name);
    judgment_print_ordered(out, program, terms, mode, query.input, query.expected, NULL);
    fputs("))\n", out);
}

/* A borrowed query's frame contains the bindings. Occurrences live in
 * the borrowed store. Reconstruct their original numbering when the
 * selected proof uses a read or a negative premise. */
static tr_verdict judgment_check_slice(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                       const tr_state *frame, const JudgmentReadView *view,
                                       const tc_call_rule *rules, size_t nrules, const TcProofSlice *slice,
                                       JudgmentQuery query, uint64_t *remaining, bool *stale) {
    JudgmentEntry entry = {0};
    if (view) {
        for (size_t i = 0; i < slice->count; ++i) {
            if (!slice->nodes[i].nreads && !slice->nodes[i].nabsences) continue;
            if (!judgment_view_current(view) || !judgment_entry(program, view->store, view->host, &entry) ||
                entry.revision != view->revision) {
                *stale = !judgment_view_current(view);
                judgment_entry_free(&entry);
                return TR_NO_VERDICT;
            }
            frame = entry.frame;
            break;
        }
    }
    tr_verdict status = judgment_replay_typed(program, terms, formation, frame, rules, nrules,
                                              slice->nodes, slice->count, query.context, query.ncontext,
                                              remaining, NULL);
    judgment_entry_free(&entry);
    if (view && !judgment_view_current(view)) {
        *stale = true;
        return TR_NO_VERDICT;
    }
    return status;
}

/* A plain selection filters root ordinals in place. A ranked
 * selection retains each checked slice with its own parent ordinals.
 * Both views borrow their terms and contexts from the call report. */
typedef struct {
    tc_call_report view;
    size_t **blocks;
    size_t roots, nodes;
    const char *extent;
} JudgmentSelection;

static void judgment_selection_free(JudgmentSelection *selection) {
    if (!selection->extent) return;
    for (size_t i = 0; i < selection->view.nanswers; ++i) free(selection->blocks[i]);
    free(selection->blocks);
    free(selection->view.evidence);
    free(selection->view.answers);
}

static bool judgment_retain_proof(JudgmentSelection *selection, TcProofSlice *slice) {
    tc_call_report *out = &selection->view;
    if (out->nanswers == selection->roots) {
        size_t cap = selection->roots ? selection->roots * 2 : 8;
        if (cap <= selection->roots || cap > SIZE_MAX / sizeof(size_t *) || cap > SIZE_MAX / sizeof(size_t))
            return false;
        size_t **blocks = realloc(selection->blocks, cap * sizeof *blocks);
        if (!blocks) return false;
        selection->blocks = blocks;
        size_t *answers = realloc(out->answers, cap * sizeof *answers);
        if (!answers) return false;
        out->answers = answers;
        selection->roots = cap;
    }
    if (slice->count > SIZE_MAX - out->nevidence) return false;
    size_t end = out->nevidence + slice->count;
    if (end > selection->nodes) {
        size_t cap = selection->nodes <= SIZE_MAX / 2 ? selection->nodes * 2 : end;
        if (cap < end) cap = end;
        if (cap > SIZE_MAX / sizeof(tc_call_evidence)) return false;
        tc_call_evidence *nodes = realloc(out->evidence, cap * sizeof *nodes);
        if (!nodes) return false;
        out->evidence = nodes;
        selection->nodes = cap;
    }
    for (size_t j = 0; j < slice->count; ++j) {
        tc_call_evidence node = slice->nodes[j];
        for (size_t k = 0; k < node.nparents; ++k) node.parents[k] += out->nevidence;
        out->evidence[out->nevidence + j] = node;
    }
    selection->blocks[out->nanswers] = slice->parents;
    slice->parents = NULL;
    out->nevidence = end;
    out->answers[out->nanswers++] = end;
    return true;
}

static bool judgment_select_answers(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                  JudgmentQuery query, const tr_state *frame, uint64_t *remaining,
                                  tc_call_report *result, const tc_call_rule *rules,
                                  const JudgmentReadView *view, bool *stale, JudgmentSelection *selection) {
    const JudgmentMode *mode = judgment_interface(program, query.mode);
    bool publish = mode->command;
    bool ok = true;
    tc_call_report *out = &selection->view;
    bool listing = program->listing.source != 0;
    if (listing) {
        /* The observed tuple is the exact question, now with both
         * endpoints. No consumer or printed proof uses the private key. */
        tr_term empty = tr_const(program->context, "arguments");
        if (!empty) return false;
        for (size_t i = 0; i < result->nevidence; ++i) {
            tc_call_evidence *node = &result->evidence[i];
            if (!judgment_listing(program, node->judgment, node->input)) continue;
            node->input = node->output;
            node->output = empty;
        }
    }
    bool ranked = query.rank || (listing && tc_observe_proofs(program->listing.observation));
    bool replay = ranked || query.candidates || judgment_enumerates(program, query) ||
                  judgment_schematic(program, terms);
    if (ranked) selection->extent = "pending";
    else { *out = *result; out->nanswers = 0; }
    tr_verdict unchecked = TR_REFUSED;
    TcProofFamily *family = NULL;
    size_t height = query.rank ? query.rank : 1;
    if (ranked && result->nanswers) {
        family = tc_proofs_open(result, query.expected, height, remaining);
        if (!family) {
            if (*remaining) return false;
            unchecked = TR_BUDGET_EXHAUSTED;
        }
    }
    /* A bounded family includes all shorter trees. An open enumeration
     * emits each tree only in the first layer that contains it. */
    for (;;) {
        for (size_t j = 0; j < result->nanswers && (!publish || result->verdict == TR_ADMITTED); ++j) {
            if (*stale || unchecked == TR_BUDGET_EXHAUSTED || !ok) break;
            size_t root = result->answers[j];
            const tc_call_evidence *reply = &result->evidence[root - 1];
            if (query.expected && reply->output != query.expected) continue;
            size_t count = ranked ? tc_proofs_count(family, root) : 1;
            for (size_t choice = 0; choice < count; ++choice) {
                TcProofSlice slice = {0};
                if (ranked) {
                    if (!tc_proofs_select(family, root, choice, remaining, &slice)) {
                        if (*remaining) ok = false;
                        else unchecked = TR_BUDGET_EXHAUSTED;
                        break;
                    }
                    if (listing && !query.rank && slice.height < height) {
                        tc_proof_slice_free(&slice);
                        continue;
                    }
                } else if (replay && !judgment_slice(result, root, &slice)) return false;
                tr_verdict formed = TR_ADMITTED;
                if (replay)
                    formed = judgment_check_slice(program, terms, formation, frame, view, rules, result->nrules,
                                                   &slice, query, remaining, stale);
                else if (program->check_formation && !publish)
                    formed = judgment_derivation_formation(program, terms, formation, result->evidence,
                                                           result->answers[j], remaining);
                else if (!program->check_formation && !query.expected)
                    formed = judgment_fixed_ports(program, terms, formation, reply->output, mode->sorts,
                                                   mode->inputs, mode->outputs, NULL, remaining);
                if (formed != TR_ADMITTED) {
                    tc_proof_slice_free(&slice);
                    if (formed != TR_REFUSED && unchecked != TR_BUDGET_EXHAUSTED) unchecked = formed;
                    if (*stale || formed == TR_BUDGET_EXHAUSTED) break;
                    continue;
                }
                if (ranked) ok = judgment_retain_proof(selection, &slice);
                else out->answers[out->nanswers++] = root;
                tc_proof_slice_free(&slice);
                if (!ok) break;
            }
        }
        if (!ok || *stale || !listing || query.rank || !family || tc_proofs_complete(family) ||
            unchecked == TR_BUDGET_EXHAUSTED) break;
        if (height == SIZE_MAX || !tc_proofs_extend(family, ++height, remaining)) {
            if (*remaining) ok = false;
            else unchecked = TR_BUDGET_EXHAUSTED;
            break;
        }
    }
    bool answered = out->nanswers != 0;
    if (ranked) {
        bool limited = unchecked == TR_BUDGET_EXHAUSTED || result->verdict == TR_BUDGET_EXHAUSTED;
        bool pending = unchecked == TR_NO_VERDICT || result->verdict == TR_NO_VERDICT ||
                       (family && !tc_proofs_complete(family));
        selection->extent = limited ? "incomplete" : pending ? "pending" : "complete";
        if (limited) unchecked = TR_BUDGET_EXHAUSTED;
        else if (pending) unchecked = TR_NO_VERDICT;
        tc_proofs_close(family);
    }
    tr_verdict observed = result->verdict;
    if (listing) {
        /* Only formed questions reach answer selection. Exhausting a
         * valid empty listing succeeds. Input refusal is reported before
         * this point and cannot certify a terminal state. */
        if (unchecked != TR_REFUSED) observed = unchecked;
        else if (observed == TR_REFUSED) observed = TR_ADMITTED;
    } else if (query.expected) {
        if (answered) observed = TR_ADMITTED;
        else if (unchecked == TR_BUDGET_EXHAUSTED) observed = TR_BUDGET_EXHAUSTED;
        else if (observed == TR_ADMITTED) observed = unchecked;
    } else if ((mode->sorts || program->check_formation) &&
               (observed == TR_ADMITTED || observed == TR_REFUSED)) {
        if (unchecked != TR_REFUSED) observed = unchecked;
        else if (!answered) observed = TR_REFUSED;
    }
    out->verdict = observed;
    return ok;
}

static bool judgment_print_proof(TcJudgments *program, TcTerms *terms, const tc_call_report *result,
                                 size_t root, FILE *out) {
    TcProofSlice slice = {0};
    if (!judgment_slice(result, root, &slice)) return false;
    bool ok = true;
    TcGoal listing = program->listing;
    bool edge = tc_lists_claims(listing);
    bool compatible = listing.places == TC_COMPATIBLE_PLACES;
    if (listing.source) {
        const tc_call_evidence *reply = &slice.nodes[slice.count - 1];
        TcTerm args = tr_operand_written(program->context, reply->input);
        TcGoal actual;
        ok = args && judgment_exact_goal(terms, args, &actual);
        if (ok && edge) {
            fputs(listing.path ? "(reached " : "(edge ", out);
            if (compatible) fputs("(compatible ", out);
            fputs("(prove ", out);
            tc_print(terms, tc_item(terms, args, 1), out);
            fputc(' ', out);
            tc_print(terms, actual.source, out);
            fputs(listing.path ? " ~>* " : listing.step ? " ~> " : " = ", out);
        } else if (ok) fputs(compatible ? "(compatible-successor " : "(successor ", out);
        if (ok) {
            if (edge) tc_print(terms, actual.target, out);
            else {
                TcTerm claim = (TcTerm)tr_term_code(program->context, reply->produced);
                TcSpelling labels = program->returned_names ?
                    tc_spell_get(terms, *program->returned_names, claim, 0, 0) : 0;
                tc_print_spelling(terms, actual.target, labels, out);
            }
            fputc(' ', out);
        }
    }
    if (ok) ok = judgment_write_derivation(out, program, terms, &slice, false);
    if (listing.source && ok)
        fputs(edge ? (compatible ? ")))" : "))") : ")", out);
    if (ok) fputc('\n', out);
    tc_proof_slice_free(&slice);
    return ok && !ferror(out);
}

static bool judgment_print_result(TcJudgments *program, TcTerms *terms, JudgmentQuery query,
                                  const tr_state *frame, const JudgmentSelection *selection,
                                  const tc_call_rule *rules, bool stale, uint64_t used, FILE *out) {
    const tc_call_report *result = &selection->view;
    if (program->proof_question) {
        if (!stale) {
            for (size_t i = 0; i < result->nanswers; ++i)
                if (!judgment_print_proof(program, terms, result, result->answers[i], out)) return false;
        }
        judgment_proof_status(out, program, result->verdict, stale, false, used);
        return !ferror(out);
    }
    const JudgmentMode *mode = judgment_interface(program, query.mode);
    const char *name = mode->name;
    bool publish = mode->command;
    TcSpelling products = 0;
    int status_code = 0;
    for (size_t j = 0; j < result->nanswers; ++j) {
        const tc_call_evidence *reply = &result->evidence[result->answers[j] - 1];
        TcProofSlice slice = {0};
        if (query.derive && !judgment_slice(result, result->answers[j], &slice)) return false;
        fprintf(out, "(answer %s ", name);
        if (query.shared) fprintf(out, "(root %zu))\n", slice.count);
        else {
            TcSpelling labels = judgment_answer_names(terms, program, result, j, query.input_names);
            if (publish && !j) products = labels;
            judgment_print_value(terms, program, reply->output, labels, out);
            fprintf(out, " (evidence %zu))\n", result->answers[j]);
        }
        if (query.derive && (!judgment_write_derivation(out, program, terms, &slice, query.shared) ||
                             fputc('\n', out) == EOF))
            status_code = 1;
        tc_proof_slice_free(&slice);
    }
    if (query.rank)
        fprintf(out, "(proofs %s %s (rank %zu) (count %zu))\n", name,
                stale ? "stale" : selection->extent, query.rank, result->nanswers);
    for (size_t j = 0; !query.shared && j < result->nevidence; ++j) {
        const tc_call_evidence *proof = &result->evidence[j];
        const JudgmentLemma *lemma = judgment_lemma_at(program, proof->judgment);
        const char *label = "assumption";
        if (!proof->assumed) {
            if (proof->produced) label = judgment_name(program, proof->judgment);
            else if (lemma) label = lemma->name;
            else if (proof->rule < program->nrules) label = program->rule_info[proof->rule].label;
            else label = ((const JudgmentLemma *)rules[proof->rule].origin)->name;
        }
        fprintf(out, "(evidence %zu %s (parents", j + 1, label);
        for (size_t k = 0; k < proof->nparents; ++k) fprintf(out, " %zu", proof->parents[k]);
        fputc(')', out);
        if (proof->produced) {
            fputs(" (proof ", out);
            tc_print(terms, (TcTerm)tr_term_code(program->context, proof->produced), out);
            fputc(')', out);
        }
        for (size_t k = 0; k < proof->nmember_reads; ++k) {
            const tc_call_member_read *read = &proof->member_reads[k];
            fprintf(out, " (member-read %zu %" PRIu32 " ", read->goal, read->position);
            judgment_print_term(out, program->context, read->collection);
            fputc(' ', out);
            judgment_print_term(out, program->context, read->member);
            fputc(')', out);
        }
        for (size_t k = 0; k < proof->nabsences; ++k) {
            const tc_call_absence *empty = &proof->absences[k];
            fprintf(out, " (absent %zu %s ", empty->goal, judgment_name(program, empty->judgment));
            judgment_print_term(out, program->context, empty->input);
            fputs(" (context", out);
            for (size_t c = 0; c < empty->ncontext; ++c) {
                const tc_assumption *fact = &empty->context[c];
                fprintf(out, " (%s ", fact->family == JUDGMENT_BINDING ? "binding" : program->families[fact->family].name);
                judgment_print_term(out, program->context, fact->input);
                fputc(' ', out);
                judgment_print_term(out, program->context, fact->output);
                fputc(')', out);
            }
            fputs("))", out);
        }
        fputs(")\n", out);
    }
    for (size_t j = 0; j < result->commit.nmade; ++j) {
        tr_term atom;
        if (!tr_present(frame, result->commit.made[j], &atom)) continue;
        fputs("(published ", out);
        judgment_print_value(terms, program, atom, tc_spell_child(terms, products, (uint32_t)j+1), out);
        fputs(")\n", out);
    }
    tr_verdict observed = result->verdict;
    const char *status = stale ? "stale"
                       : observed == TR_ADMITTED ? (publish ? "published" : "answered")
                       : observed == TR_REFUSED ? "refused"
                       : observed == TR_BUDGET_EXHAUSTED ? "incomplete" : "undecided";
    fprintf(out, "(%s %s %s)\n", publish ? "fired" : "queried", name, status);
    return status_code == 0 && !ferror(out);
}

typedef struct {
    JudgmentReadView view;
    tr_state *frame;
    tc_query_cursor *cursor;
} JudgmentBorrow;

static bool judgment_borrow_current(void *view) {
    return judgment_view_current(view);
}

static bool judgment_borrow_start(JudgmentBorrow *borrow, JudgmentQuery query,
                                  JudgmentSites *sites, size_t budget,
                                  const tc_call_provider *providers, size_t nproviders) {
    borrow->frame = tr_state_new(borrow->view.context);
    if (!borrow->frame) return false;
    tc_call_reader reader = {
        .view = &borrow->view, .open = judgment_open_read, .next = judgment_next_read, .close = free};
    borrow->cursor = judgment_open_search(borrow->frame, sites, query, budget, &reader,
                                          providers, nproviders, judgment_borrow_current);
    if (borrow->view.host->stable_imports)
        tc_query_use_index(borrow->cursor, judgment_skip_read);
    return borrow->cursor != NULL;
}

static void judgment_view_release(JudgmentReadView *view) {
    free(view->postings);
    free(view->displays.slots);
    *view = (JudgmentReadView){0};
}

struct TcJudgmentRead {
    TcJudgments program_view;
    JudgmentDisplay display;
    TcJudgments *program;
    JudgmentQuery query;
    TcInterpretation how;
    ProgramView formation;
    TcJudgmentStore host;
    JudgmentSites sites;
    JudgmentBorrow borrow;
    tc_call_report report;
    JudgmentSelection selected;
    const tc_call_rule *rules;
    uint64_t remaining;
    tr_verdict formed;
    TcJudgmentReadStatus status;
    bool printed;
};

/* Both the batch driver and the external cursor enter here. A batch
 * borrows the sites it prepared for the whole program. An independent
 * cursor owns its sites, which remain valid until its last observation. */
static bool judgment_read_start(TcJudgmentRead *read, JudgmentSites *sites) {
    TcTerms *terms = read->borrow.view.terms;
    /* A question can assume hypotheses. The declarations of SITES have
     * been checked before any of those assumptions became visible. */
    read->formation.proof_suggestions = read->program->suggestions;
    read->formation.proof_assumptions = read->program->assumptions;
    if (read->program->display) read->program->display->reads = &read->borrow.view.displays;
    read->rules = sites->rules;
    read->formed = sites->declarations;
    if (read->formed == TR_ADMITTED)
        read->formed = judgment_check_input(read->program, terms, &read->formation,
                                            read->query, &read->remaining);
    if (terms->failed) return false;
    if (read->formed != TR_ADMITTED || read->query.form_only) {
        read->status = TC_JUDGMENT_READ_FINISHED;
        return true;
    }
    size_t work = (size_t)(read->program->proof_question ? read->remaining : read->how.budget);
    return judgment_borrow_start(&read->borrow, read->query, sites, work,
                                 tc_set_providers, tc_set_nproviders);
}

static void judgment_read_init(TcJudgmentRead *read, TcJudgments *program, TcProgram *store,
                               const TcInterpretation *how, const TcJudgmentStore *host,
                               JudgmentQuery query) {
    *read = (TcJudgmentRead){.program = program, .query = query, .how = *how,
        .formation = tc_program_view(store), .host = *host, .remaining = how->budget};
    TcTerms *terms = tc_program_terms(store);
    read->borrow.view = (JudgmentReadView){
        .host = &read->host, .store = store, .context = program->context, .terms = terms,
        .revision = host->revision(host->ops.store), .collections = terms->collections};
}

static TcJudgmentRead *judgment_open_view(TcJudgments *program, TcProgram *store,
                                          const TcInterpretation *how, const TcJudgmentStore *host,
                                          JudgmentQuery query, const ProgramView *formation) {
    TcJudgmentRead *read = calloc(1, sizeof(*read));
    if (!read) return NULL;
    judgment_read_init(read, program, store, how, host, query);
    read->program_view = *program;
    read->display.initial = store;
    read->program_view.display = &read->display;
    read->program = program = &read->program_view;
    read->formation = *formation;
    JudgmentProof proof = {read->borrow.view.terms, &read->formation, &read->how};
    if (!judgment_sites_open(program, proof, how->budget, NULL, NULL, &read->sites)) {
        free(read);
        return NULL;
    }
    if (!judgment_read_start(read, &read->sites)) {
        tc_judgment_read_close(read);
        return NULL;
    }
    return read;
}

static TcJudgmentRead *judgment_read_query(TcJudgments *program, TcProgram *store,
                                          const TcInterpretation *how, const TcJudgmentStore *host,
                                          JudgmentQuery query) {
    if (!program || !store || !how || !host || !host->revision || !host->size ||
        !host->ops.import || program->nreceipt) return NULL;
    if (query.mode != JUDGMENT_BINDING && judgment_interface(program, query.mode)->command) return NULL;
    ProgramView formation = tc_program_view(store);
    for (size_t i = 0; i < formation.rules; ++i)
        if (!formation.rule[i].contextual) return NULL;
    return judgment_open_view(program, store, how, host, query, &formation);
}

TcJudgmentRead *tc_judgment_read_open(TcJudgments *program, TcProgram *store,
                                     const TcInterpretation *how, const TcJudgmentStore *host,
                                     size_t query_index) {
    if (!program || query_index >= program->nqueries) return NULL;
    return judgment_read_query(program, store, how, host, program->queries[query_index]);
}

static tr_term judgment_scoped_tuple(TcTerms *terms, tr_ctx *context, const TcTerm *args, uint32_t n) {
    tr_term small[8];
    tr_term *parts = n <= 8 ? small : calloc(n, sizeof(*parts));
    if (!parts) return TR_NONE;
    tr_term tuple = TR_NONE;
    for (uint32_t i = 0; i < n; ++i) {
        if (!tc_ground(terms, args[i])) goto done;
        parts[i] = tr_term_of(context, args[i]);
        if (!parts[i]) goto done;
    }
    tuple = tr_app(context, tr_symbol(context, "arguments", n), parts);
done:
    if (parts != small) free(parts);
    return tuple;
}

TcJudgmentRead *tc_judgment_read_goal(TcJudgments *program, TcProgram *store,
                                     const TcInterpretation *how, const TcJudgmentStore *host,
                                     const TcJudgmentGoal *goal) {
    if (!program || !store || !goal || !goal->name || (goal->count && !goal->arguments) ||
        (goal->suggestions && !goal->suggested)) return NULL;
    uint32_t mode = 0;
    while (mode < program->nmodes && strcmp(program->modes[mode].name, goal->name)) ++mode;
    if (mode == program->nmodes) return NULL;
    const JudgmentMode *signature = &program->modes[mode];
    if (!judgment_call_signature(signature, goal->count)) return NULL;
    TcTerms *terms = tc_program_terms(store);
    tr_term tuple = judgment_scoped_tuple(terms, program->context, goal->arguments, goal->count);
    tr_term candidates = goal->suggestions ?
        judgment_scoped_tuple(terms, program->context, goal->suggested, goal->suggestions) : TR_NONE;
    JudgmentConclusion claim = {.mode = mode};
    TcSpelling labels = 0;
    if (!judgment_call_terms(NULL, terms, program, signature, tuple, goal->spellings, &claim, &labels) ||
        !judgment_closed_call(program, &claim, false) ||
        (goal->suggestions && !judgment_closed_tuple(program->context, candidates, false))) return NULL;
    JudgmentQuery query = {.mode = mode, .input = claim.input, .expected = claim.output,
                           .input_names = labels, .derive = true, .candidates = candidates,
                           .shared = goal->shared};
    return judgment_read_query(program, store, how, host, query);
}

bool tc_judgment_read_current(const TcJudgmentRead *read) {
    return read && !read->printed && read->status != TC_JUDGMENT_READ_INVALIDATED &&
           read->status != TC_JUDGMENT_READ_FAILED && judgment_view_current(&read->borrow.view);
}

TcJudgmentReadStatus tc_judgment_read_advance(TcJudgmentRead *read, size_t turns, size_t *work_used) {
    if (work_used) *work_used = 0;
    if (!read) return TC_JUDGMENT_READ_INVALIDATED;
    if (read->printed || read->status == TC_JUDGMENT_READ_FAILED) return read->status;
    if (!tc_judgment_read_current(read)) return read->status = TC_JUDGMENT_READ_INVALIDATED;
    if (read->status == TC_JUDGMENT_READ_FINISHED || !turns) return read->status;
    size_t spent = 0;
    tc_query_status status = tc_query_advance(read->borrow.cursor, turns, &spent);
    if (work_used) *work_used = spent;
    if (read->program->proof_question)
        read->remaining = spent <= read->remaining ? read->remaining - spent : 0;
    if (status == TC_QUERY_PAUSED) return TC_JUDGMENT_READ_PAUSED;
    if (status == TC_QUERY_UNAVAILABLE || read->borrow.view.terms->failed) return read->status = TC_JUDGMENT_READ_FAILED;
    if (status == TC_QUERY_STALE || !tc_query_take_report(read->borrow.cursor, &read->report))
        return read->status = TC_JUDGMENT_READ_INVALIDATED;
    bool stale = false;
    if (!judgment_select_answers(read->program, read->borrow.view.terms, &read->formation,
            read->query, read->borrow.frame, &read->remaining, &read->report,
            read->rules, &read->borrow.view, &stale, &read->selected) || read->borrow.view.terms->failed)
        return read->status = TC_JUDGMENT_READ_FAILED;
    return read->status = stale || !judgment_view_current(&read->borrow.view)
        ? TC_JUDGMENT_READ_INVALIDATED : TC_JUDGMENT_READ_FINISHED;
}

bool tc_judgment_read_result(const TcJudgmentRead *read, TcJudgmentResult *result) {
    if (!result || !tc_judgment_read_current(read) || read->status != TC_JUDGMENT_READ_FINISHED)
        return false;
    tr_verdict status = read->formed != TR_ADMITTED ? read->formed : read->selected.view.verdict;
    *result = (TcJudgmentResult){
        .verdict = read->formed == TR_ADMITTED && read->query.form_only ? TC_JUDGMENT_FORMED :
                   status == TR_ADMITTED ? TC_JUDGMENT_ANSWERED :
                   status == TR_REFUSED ? TC_JUDGMENT_REFUSED :
                   status == TR_BUDGET_EXHAUSTED ? TC_JUDGMENT_INCOMPLETE : TC_JUDGMENT_UNDECIDED,
        .answers = read->selected.view.nanswers, .evidence = read->selected.view.nevidence};
    return true;
}

bool tc_judgment_read_answer(const TcJudgmentRead *read, size_t index, TcJudgmentAnswer *answer) {
    TcJudgmentResult result;
    if (!answer || !tc_judgment_read_result(read, &result) || index >= result.answers) return false;
    size_t proof = read->selected.view.answers[index];
    TcTerm arguments = tr_value_written(read->program->context, read->selected.view.evidence[proof - 1].output);
    if (!arguments || !tc_judgment_read_current(read)) return false;
    *answer = (TcJudgmentAnswer){arguments, proof};
    return true;
}

bool tc_judgment_read_evidence(const TcJudgmentRead *read, size_t ordinal, TcJudgmentEvidence *out) {
    TcJudgmentResult result;
    if (!out || !ordinal || !tc_judgment_read_result(read, &result) || ordinal > result.evidence)
        return false;
    const tc_call_evidence *proof = &read->selected.view.evidence[ordinal - 1];
    *out = (TcJudgmentEvidence){.parents = proof->parents, .parent_count = proof->nparents,
        .reads = proof->reads, .read_count = proof->nreads, .absence_count = proof->nabsences,
        .first_name = proof->first_name, .fresh_count = proof->nfresh, .assumed = proof->assumed};
    return true;
}

bool tc_judgment_write_answer(const TcJudgmentRead *read, size_t index, FILE *out) {
    TcJudgmentResult result;
    if (!out || !tc_judgment_read_result(read, &result) || index >= result.answers) return false;
    const tc_call_report *report = &read->selected.view;
    TcProofSlice slice = {0};
    if (!judgment_slice(report, report->answers[index], &slice)) return false;
    bool ok = judgment_write_derivation(out, read->program, read->borrow.view.terms, &slice, true);
    tc_proof_slice_free(&slice);
    return ok && tc_judgment_read_current(read);
}

bool tc_judgment_read_print(TcJudgmentRead *read, FILE *out) {
    if (!read || !out || read->printed || read->status == TC_JUDGMENT_READ_PAUSED ||
        read->status == TC_JUDGMENT_READ_FAILED) return false;
    if (!tc_judgment_read_current(read)) read->status = TC_JUDGMENT_READ_INVALIDATED;
    read->printed = true;
    const char *name = read->query.mode == JUDGMENT_BINDING ? "form-term" : judgment_name(read->program, read->query.mode);
    uint64_t used = read->how.budget - read->remaining;
    if (read->program->proof_question && (read->status == TC_JUDGMENT_READ_INVALIDATED || read->formed != TR_ADMITTED))
        judgment_proof_status(out, read->program, read->formed, read->status == TC_JUDGMENT_READ_INVALIDATED, false, used);
    else if (read->status == TC_JUDGMENT_READ_INVALIDATED) fprintf(out, "(queried %s stale)\n", name);
    else if (read->formed != TR_ADMITTED) judgment_write_refusal(out, name, read->formed);
    else if (read->query.form_only)
        judgment_write_formation(out, read->program, read->borrow.view.terms, read->query);
    else return judgment_print_result(read->program, read->borrow.view.terms, read->query,
                                      read->borrow.frame, &read->selected, read->rules, false, used, out);
    return !ferror(out);
}

static void judgment_read_release(TcJudgmentRead *read) {
    judgment_selection_free(&read->selected);
    tc_call_report_free(&read->report);
    tc_query_close(read->borrow.cursor);
    tr_state_free(read->borrow.frame);
}

void tc_judgment_read_close(TcJudgmentRead *read) {
    if (!read) return;
    judgment_read_release(read);
    judgment_view_release(&read->borrow.view);
    judgment_sites_close(&read->sites);
    free(read);
}

/* The explorer lends the actual source state for the lifetime of one
 * question. Each occurrence, including each equal copy, has its own
 * position. No answer or cursor is retained when the state changes. */
typedef struct {
    const TcTerm *atoms;
    size_t count;
} JudgmentState;

static size_t state_size(void *state) {
    return ((JudgmentState *)state)->count;
}

static uint64_t state_revision(void *state) {
    (void)state;
    return 0; /* immutable throughout this read */
}

static TcStoreStatus state_import(void *data, TcDecideScope *scope, TcTerms *terms,
                                  TcOccurrence at, TcTerm *atom) {
    (void)scope;
    (void)terms;
    const JudgmentState *state = data;
    if (at >= state->count) return TC_STORE_INVALIDATED;
    *atom = state->atoms[at];
    return TC_STORE_READY;
}

static TcContextMoves *judgment_state_moves(const ProgramView *formation, const TcInterpretation *how,
                                            TcGoal goal, const TcTerm *atoms, size_t count, uint64_t *remaining) {
    JudgmentState state = {atoms, count};
    TcJudgmentStore source = {.ops = {.store = &state, .import = state_import},
                              .size = state_size, .revision = state_revision, .stable_imports = true};
    TcProgram *store = how->conditions->program;
    TcTerms *terms = tc_program_terms(store);
    TcJudgments js = *how->conditions->declarations;
    TcSpelling names = 0;
    js.returned_names = &names;
    js.proof_question = js.proofs = js.check_formation = true;
    js.listing = goal;
    JudgmentQuery query = {.mode = (uint32_t)js.nmodes, .input = tr_const(js.context, "endpoints"), .derive = true};
    if (!query.input) return NULL;
    js.queries = &query;
    js.nqueries = 1;
    TcInterpretation run = *how;
    run.budget = *remaining;
    run.conditions = NULL;
    TcJudgmentRead *read = judgment_open_view(&js, store, &run, &source, query, formation);
    if (!read) return NULL;
    while (tc_judgment_read_advance(read, SIZE_MAX, NULL) == TC_JUDGMENT_READ_PAUSED) {}
    *remaining = read->remaining;
    TcContextMoves *moves = calloc(1, sizeof(*moves));
    if (moves) {
        TcJudgmentResult result;
        moves->status = TC_DECIDED_INTERRUPTED;
        if (read->formed == TR_ADMITTED && tc_judgment_read_result(read, &result) &&
            (result.verdict == TC_JUDGMENT_ANSWERED || result.verdict == TC_JUDGMENT_REFUSED)) {
            moves->status = result.answers ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
            const tc_call_report *report = &read->selected.view;
            for (size_t i = 0; i < result.answers; ++i) {
                const tc_call_evidence *root = &report->evidence[report->answers[i] - 1];
                TcTerm args = tr_operand_written(js.context, root->input);
                TcGoal edge;
                if (!args || !judgment_exact_goal(terms, args, &edge)) {
                    moves->status = TC_DECIDED_INTERRUPTED;
                    break;
                }
                TcTerm claim = (TcTerm)tr_term_code(js.context, root->produced);
                TcContextMove item = {.value = edge.target, .sort = edge.target_sort,
                    .spelling = tc_spell_get(terms, names, claim, 0, tc_spelling(terms, edge.target))};
                if (!tc_record_move(&moves, item, NULL)) {
                    tc_contextual_free(moves);
                    moves = NULL;
                    break;
                }
            }
        }
    }
    tc_judgment_read_close(read);
    return moves;
}

/* Only judgments reachable from an actual guard can depend on a
 * store read. The initial agenda has one slot for each declared mode,
 * including the observations made by inline proof premises. */
static bool state_reads(const TcJudgments *program, uint32_t *agenda, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        for (size_t j = 0; j < program->nrules; ++j) {
            const tc_call_rule *rule = &program->rules[j];
            if (rule->judgment != agenda[i]) continue;
            for (size_t k = 0; k < rule->ngoals; ++k) {
                const tc_call_goal *p = &rule->goals[k];
                uint32_t call;
                switch (p->kind) {
                case TC_CALL_READ: return true;
                case TC_CALL_PREMISE:
                case TC_CALL_ABSENT: call = p->as.call.judgment; break;
                case TC_CALL_EACH: call = p->as.each.judgment; break;
                default: continue;
                }
                if (call >= program->nmodes) continue;
                size_t a = 0;
                while (a < count && agenda[a] != call) ++a;
                if (a == count) agenda[count++] = call;
            }
        }
    }
    return false;
}

bool tc_state_conditions(TcConditions *conditions, TcJudgments *declarations, TcProgram *program,
                         TcInterpretation *how, bool *commands) {
    *commands = declarations->nqueries || declarations->nreceipt;
    if (*commands) return true;
    ProgramView view = tc_program_view(program);
    JudgmentProof proof = {tc_program_terms(program), &view, how};
    if (declarations->nlemmas) {
        /* Validate before the first state, even in an empty store.
         * Only a failed declaration needs the diagnostic reader. */
        JudgmentSites sites = {0};
        if (!judgment_sites_open(declarations, proof, how->budget, NULL, NULL, &sites)) return false;
        *commands = sites.declarations != TR_ADMITTED;
        judgment_sites_close(&sites);
        if (*commands) return true;
    }
    uint32_t *calls = NULL;
    size_t ncalls = 0;
    if (!relation_dependencies(declarations, &proof, &calls, &ncalls)) return false;
    if (ncalls) {
        *conditions = (TcConditions){.declarations = declarations, .program = program,
            .live = state_reads(declarations, calls, ncalls), .answers = judgment_state_moves};
        how->conditions = conditions;
    }
    free(calls);
    return true;
}

/* The exit status of the questions, their answers written to `out`. A failed table has no more. */
static int judgments_answer(TcJudgments *program, TcProgram *store, const TcInterpretation *how,
                            const TcJudgmentStore *host, FILE *out, FILE *err) {
    uint64_t budget = how->budget;
    TcTerms *terms = tc_program_terms(store);
    TcSpelling returned = 0;
    TcJudgments listing = *program;
    JudgmentDisplay display = {.initial = store};
    listing.display = &display;
    if (listing.listing.source && !listing.returned_names) listing.returned_names = &returned;
    program = &listing;
    ProgramView formation = tc_program_view(store);
    for (size_t i = 0; i < formation.rules && (program->nqueries || program->nreceipt); ++i) {
        if (formation.rule[i].contextual) continue;
        fputs("error: an explicit query program uses a command to advance its store\n", err);
        return 2;
    }
    const tc_call_provider *providers = tc_set_providers;
    size_t nproviders = tc_set_nproviders;
    JudgmentReading *definitions = program->definitions && program->nlemmas ?
        calloc(program->nlemmas, sizeof(*definitions)) : NULL;
    if (program->definitions && program->nlemmas && !definitions) return 1;
    JudgmentSites sites = {0};
    if (!judgment_sites_open(program, (JudgmentProof){terms, &formation, how}, budget, definitions, out, &sites)) {
        judgment_free_readings(definitions, program->nlemmas);
        return 1;
    }
    if (sites.declarations != TR_ADMITTED) {
        judgment_free_readings(definitions, program->nlemmas);
        judgment_sites_close(&sites);
        return ferror(out) ? 1 : 0;
    }
    /* A question can assume hypotheses. The declarations above must
     * have been checked before any of those assumptions became visible. */
    formation.proof_suggestions = program->suggestions;
    formation.proof_assumptions = program->assumptions;
    const tc_call_rule *rules = sites.rules;
    size_t nsites = sites.count;
    JudgmentEntry entry = {0};
    if (program->nreceipt) {
        judgment_replay(program, store, &formation, rules, nsites, host, &entry, budget, definitions, out);
        judgment_free_readings(definitions, program->nlemmas);
        judgment_entry_free(&entry);
        judgment_sites_close(&sites);
        return ferror(out) ? 1 : 0;
    }
    JudgmentReadView retained = {0};
    int status_code = 0;
    for (size_t i = 0; i < program->nqueries; ++i) {
        if (host) judgment_entry_free(&entry);
        JudgmentQuery query = program->queries[i];
        const JudgmentMode *mode = judgment_interface(program, query.mode);
        const char *name = mode ? mode->name : "form-term";
        bool publish = mode && mode->command;
        if (host && host->revision && !publish) {
            TcJudgmentRead read;
            judgment_read_init(&read, program, store, how, host, query);
            /* A read batch can share validated imported terms and their
             * ordinal index. Requests, evidence and fuel are query-local. */
            if (retained.host && retained.revision == read.borrow.view.revision &&
                retained.collections == terms->collections) {
                read.borrow.view = retained;
                retained = (JudgmentReadView){0};
            } else judgment_view_release(&retained);
            if (!judgment_read_start(&read, &sites)) status_code = 1;
            else {
                while (tc_judgment_read_advance(&read, SIZE_MAX, NULL) == TC_JUDGMENT_READ_PAUSED) {}
                if (!tc_judgment_read_print(&read, out)) status_code = 1;
            }
            judgment_read_release(&read);
            if (host->stable_imports && read.status == TC_JUDGMENT_READ_FINISHED) {
                retained = read.borrow.view;
                retained.host = host;
            } else judgment_view_release(&read.borrow.view);
            if (status_code) break;
            continue;
        }
        judgment_view_release(&retained);
        uint64_t remaining = budget;
        tr_verdict formed = judgment_check_input(program, terms, &formation, query, &remaining);
        if (terms->failed) break;
        if (formed != TR_ADMITTED) {
            if (program->proof_question) judgment_proof_status(out, program, formed, false, false, budget - remaining);
            else judgment_write_refusal(out, name, formed);
            continue;
        }
        if (query.form_only) {
            judgment_write_formation(out, program, terms, query);
            continue;
        }
        display.reads = &entry.displays;
        if (!entry.frame && !judgment_entry(program, store, host, &entry)) {
            if (terms->failed) break;
            fputs("error: could not read the entry store as closed terms\n", err);
            status_code = 2;
            break;
        }
        tc_call_report result;
        bool stale = false;
        if (publish) {
            sites.question = 0;
            tc_prepared_admission *proposal = NULL;
            tr_firing_ext authority = {.has_budget = true, .budget = budget};
            tc_admission_options options = {
                .formation = judgment_formation_checks(&sites),
                .authority = host ? &authority : NULL, .providers = providers, .nproviders = nproviders,
                .version = host && host->revision ? judgment_read_version : NULL, .version_data = (void *)host};
            tc_admission_status status = tc_prepare_admission(entry.frame, rules, nsites,
                query.mode, query.input, (size_t)budget, &options, &proposal, &result);
            if (host && host->revision && host->revision(host->ops.store) != entry.revision)
                status = TC_ADMISSION_STALE;
            if (status == TC_ADMISSION_PREPARED) {
                tr_verdict review = judgment_derivation_formation(program, terms, &formation, result.evidence,
                                                                  result.answers[0], &remaining);
                if (!host) status = tc_publish_admission(entry.frame, proposal, review, &result.commit);
                else if (review != TR_ADMITTED)
                    status = review == TR_REFUSED ? TC_ADMISSION_REFUSED : review == TR_BUDGET_EXHAUSTED ?
                             TC_ADMISSION_EXHAUSTED : TC_ADMISSION_UNAVAILABLE;
                else {
                    tc_admission_view view;
                    status = tc_check_admission(entry.frame, proposal);
                    if (status == TC_ADMISSION_PREPARED)
                        status = tc_admission_inspect(proposal, &view) ?
                            judgment_commit(program, terms, host, &entry, view, &result, query.input_names, out) :
                            TC_ADMISSION_UNAVAILABLE;
                }
            }
            stale = status == TC_ADMISSION_STALE;
            result.verdict = status == TC_ADMISSION_PUBLISHED ? TR_ADMITTED :
                             status == TC_ADMISSION_REFUSED ? TR_REFUSED :
                             status == TC_ADMISSION_EXHAUSTED ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
            tc_prepared_admission_free(proposal);
        } else {
            size_t work = (size_t)(program->proof_question ? remaining : budget);
            tc_query_cursor *cursor = judgment_open_search(entry.frame, &sites, query, work,
                                                          NULL, providers, nproviders, NULL);
            if (!cursor) { status_code = 1; break; }
            tc_query_status progress;
            do {
                size_t spent;
                progress = tc_query_advance(cursor, SIZE_MAX, &spent);
                if (program->proof_question) remaining = spent <= remaining ? remaining - spent : 0;
            } while (progress == TC_QUERY_PAUSED);
            bool finished = tc_query_take_report(cursor, &result);
            tc_query_close(cursor);
            if (!finished) { status_code = 1; break; }
        }
        JudgmentSelection selected = {0};
        if (!judgment_select_answers(program, terms, &formation, query, entry.frame, &remaining,
                                     &result, rules, NULL, &stale, &selected) || terms->failed ||
            !judgment_print_result(program, terms, query, entry.frame, &selected, rules, stale, budget - remaining, out))
            status_code = 1;
        judgment_selection_free(&selected);
        tc_call_report_free(&result);
    }
    judgment_view_release(&retained);
    judgment_entry_free(&entry);
    judgment_sites_close(&sites);
    judgment_free_readings(definitions, program->nlemmas);
    return status_code ? status_code : ferror(out) ? 1 : 0;
}

int tc_judgments_run_on(TcJudgments *program, TcProgram *store, const TcInterpretation *how,
                        const TcJudgmentStore *host, FILE *out, FILE *err) {
    int status = judgments_answer(program, store, how, host, out, err);
    if (!tc_program_terms(store)->failed) return status;
    fputs("error: out of memory\n", err);
    return 1;
}

int tc_judgments_run(TcJudgments *program, TcProgram *store, const TcInterpretation *how, FILE *out, FILE *err) {
    return tc_judgments_run_on(program, store, how, NULL, out, err);
}
