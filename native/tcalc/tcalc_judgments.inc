/* Premised rules share the ordinary reader's terms and lexical binders.
 * The inference frontier owns pending work. Each view retains its entry
 * authority, including queries whose only observation is absence. */
#include "tcalc_frontier.h"
#include "tcalc_proofs.h"
#include "tcalc_term_memo.h"
#include "tcalc_premises.h"
#include "tcalc_natural.h"

typedef enum { JUDGMENT_RULES, JUDGMENT_STEPS, JUDGMENT_EQUATIONS, JUDGMENT_PATHS } JudgmentObservation;

typedef struct {
    char *name;
    uint32_t inputs, outputs;
    TcTerm sorts, telescope, positions;
    JudgmentObservation observation;
    bool provider, command, quoted;
    bool first; /* one answer is wanted, the first in the order of the inferences */
    bool supplied_first;
    uint32_t computed; /* the first way to compute its answers, counted from one, or zero */
} JudgmentMode;

/* The public fields of a proof constructor, in source order. The
 * implementation of the operation lives in the Transform program. */
typedef struct {
    char *label;
    uint32_t mode, parameters, inputs, children;
    TcTerm telescope;
    uint32_t *position;
    TcTerm *child;
} ProofPort;
/* A way to compute the answers of a judgment, see tcalc_computed.inc. */
enum { COMPUTED_TAKEN = 3 + TC_NATURAL_IN };
typedef struct {
    TcNaturalOperation operation;
    tr_term pattern;               /* of the input */
    tr_term taken[COMPUTED_TAKEN]; /* the unknowns in it that the operation takes, digits before numbers */
    uint32_t answer;               /* the operator of the output */
    uint32_t next;                 /* another way for this judgment, counted from one, or zero */
} JudgmentComputed;
typedef struct { TcNatural in[TC_NATURAL_IN], out[TC_NATURAL_OUT]; } JudgmentNumbers;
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
    bool own_names; /* its derivation can have the steps of each question under names of its own */
    bool only_answers; /* nobody reads the steps on which the answers rest */
    uint32_t unknowns; /* the locals 0, 1, ... in the input and in what is expected */
    tr_term asked;     /* a tuple with the names that they have in the question */
    bool in_order; /* keep first-answer premises in source order for this question */
    TcRefusedQuestions *refused; /* for what the search refuses, or NULL */
} JudgmentQuery;
/* An entry in its two forms. `shows` says that its text has the parts of the
 * value. */
typedef struct { EntryTerm term; bool used, shows; } ReceiptCell;
/* The entries of a derivation, numbered from one, or those of a table that was
 * read before it, which has this name. `ready` are the parts that the present
 * entry has in place, in their order. An entry that was released has no value,
 * and so many of them stood before the first one. */
typedef struct {
    ReceiptCell *cells;
    uint64_t first, released;
    uint32_t count;
    TcTerm outside;
    const EntryTerm *ready;
} ReceiptTable;
typedef struct { const tc_context *value; bool used; } ReceiptContext;
typedef struct { ReceiptContext *entries; uint32_t count; } ReceiptContexts;
/* Whether each step by an inference is checked, or its text has not been looked at yet, or its text shows that it keeps
 * the sorts, see judgment_text_keeps_sorts. */
typedef enum { SORTS_CHECKED, SORTS_NOT_USED, SORTS_USED_ONCE, SORTS_KEPT } JudgmentSorts;
typedef struct {
    char *label;
    tr_term *names;
    TcTerm telescope;
    TcSpelling result_names, request_names, scope_names, collection_names;
    size_t allowance; /* the units before the later inferences are taken, or zero */
    JudgmentSorts sorts;
} JudgmentRuleInfo;
typedef struct { uint32_t mode; tr_term input, output; } JudgmentConclusion;
typedef struct {
    char *name;
    const tc_assumption *context;
    size_t ncontext;
    tc_call_evidence *body;
    const tc_context **body_contexts;
    size_t count;
    JudgmentConclusion conclusion;
    uint32_t parameters, captures;
    TcTerm telescope;
    TcTerm label;  /* of a line of a session, in place of the name */
    bool only_cited;   /* a line that no question looks for */
    bool parameter;
    bool sequents;     /* a hypothesis is a sequent, see JUDGMENT_SEQUENT */
    uint64_t deeper;   /* the hypotheses that its proof uses below more assumptions or names, see JUDGMENT_PLACE */
    tr_term *outer;    /* names that are none of its own: whoever cites it gives them behind the others */
    uint32_t nouter;
} JudgmentLemma;

/* A set of hypotheses has a bit for each, by its place among them. The last bit stands for all from there on. */
#define JUDGMENT_PLACE(place) (UINT64_C(1) << ((place) < 63 ? (place) : 63))

/* Lexical declarations occupy a separate part of the call context. They
 * have no callable judgment and cannot be supplied by with or reset. */
#define JUDGMENT_BINDING TC_CALL_BINDING

/* In the place of a judgment: the assumption is a sequent with names or
 * hypotheses of its own. Its input is one term for all of it, see
 * judgment_close_sequent, and its family is that of the conclusion. No step
 * takes it as it stands. */
#define JUDGMENT_SEQUENT (UINT32_MAX - 1)

/* Display information belongs to one run. A read observes the
 * occurrence already inspected by its cursor, never a later store. */
typedef struct {
    const TcProgram *initial;
    const TcTermMemo *reads;
    TcSpelling computations;
} JudgmentDisplay;

struct TcJudgments {
    ProofPort *proof_ports;
    size_t nproof_ports, proof_port_cap;
    bool signature_only; /* port names may be quoted in a separate type table */
    bool confirmation;  /* the generated query image has a complete alternative to ordered choice */
    tr_ctx *context;
    /* The laws of values. A program that writes a collection of terms with
     * unknowns or bound names puts each instance in form again. */
    TcTerms *value_terms;
    ProgramView value_laws;
    bool open_collections, written;   /* written: a derivation has terms that are not their own values */
    JudgmentMode *modes;
    size_t nmodes, mode_cap;
    JudgmentFamily *families;
    size_t nfamilies, family_cap;
    tc_carrier *carriers;
    size_t ncarriers, carrier_cap;
    tc_call_rule *rules;
    JudgmentRuleInfo *rule_info;
    size_t nrules, rule_cap, info_cap;
    JudgmentComputed *computed;
    size_t ncomputed, computed_cap;
    JudgmentNumbers *numbers; /* those with which it computes */
    TcTerm digit[2];          /* the terms for a single digit, zero and one, or nothing */
    JudgmentQuery *queries;
    size_t nqueries, query_cap;
    JudgmentLemma *lemmas;
    size_t nlemmas, lemma_cap;
    tc_contexts *contexts; /* of the derivations that were read */
    tc_call_evidence *receipt;
    const tc_context **receipt_contexts;
    size_t nreceipt;
    JudgmentConclusion expected_root;
    const tc_assumption *receipt_context;
    size_t nreceipt_context;
    bool allowances; /* some inference has one */
    bool first_answers; /* are wanted in some mode */
    bool first_order; /* its operations and judgments are about terms and functions of terms */
    bool proofs, check_formation, open_receipt, instances, premise_scopes, computations, definitions;
    bool computation_citations, computation_occurrences, computation_selections, check_parameters;
    bool every_instance;   /* what is derived has to hold at all values of its names */
    /* The lines of a session, whose inferences stand from this place on. */
    const JudgmentLemma *lines;
    size_t nlines, first_line;
    TcTerm computation_constructors;
    ReceiptTable *reading_terms;
    ReceiptContexts *reading_contexts;
    bool shared_receipt;
    bool proof_question, read_question, unavailable_point;
    TcGoal listing;
    TcPlaces places;
    TcTerm suggestions, assumptions;
    TcSpelling *returned_names;
    JudgmentDisplay *display;
    /* What a later command is read with: the word for a binder, whether
     * decimals are numbers, and whether a value is a collection. */
    char *binder;
    bool doubles, collections;
};

static void *judgment_grow(void *array, size_t count, size_t *capacity, size_t width) {
    return count < *capacity ? array : tc_memory_more(array, capacity, width);
}

/* Room for a part of an answer. Where the machine has none the table says so,
 * and the question ends with that instead of a verdict. */
static void *judgment_room(TcTerms *terms, size_t count, size_t size) {
    void *room = tc_memory_zero(count, size);
    if (!room) terms->failed = true;
    return room;
}

/* One more item of a list that an answer depends on. */
static bool judgment_keep(TcTerms *terms, TcTerm **items, size_t *count, size_t *capacity, TcTerm item) {
    if (tc_push_u32(tc_memory_bytes, items, count, capacity, item)) return true;
    terms->failed = true;
    return false;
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

static void judgment_free_derivation(tc_call_evidence *nodes, const tc_context **contexts, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        free(nodes[i].parents);
        free(nodes[i].reads);
        free(nodes[i].member_reads);
        free(nodes[i].bindings);
    }
    free(nodes);
    free(contexts);
}

void tc_judgments_free(TcJudgments *program) {
    if (!program) return;
    for (size_t i = 0; i < program->nproof_ports; ++i) {
        free(program->proof_ports[i].label);
        free(program->proof_ports[i].position);
        free(program->proof_ports[i].child);
    }
    free(program->proof_ports);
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
        judgment_free_derivation(lemma->body, lemma->body_contexts, lemma->count);
    }
    free(program->lemmas);
    judgment_free_derivation(program->receipt, program->receipt_contexts, program->nreceipt);
    tc_contexts_free(program->contexts);
    free((void *)program->receipt_context);
    for (size_t i = 0; i < program->nqueries; ++i) free((void *)program->queries[i].context);
    for (size_t i = 0; program->numbers && i < TC_NATURAL_IN; ++i) tc_natural_free(&program->numbers->in[i]);
    for (size_t i = 0; program->numbers && i < TC_NATURAL_OUT; ++i) tc_natural_free(&program->numbers->out[i]);
    free(program->numbers); free(program->computed);
    free(program->modes); free(program->families); free(program->carriers); free(program->rules);
    free(program->rule_info); free(program->queries); free(program->binder);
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

/* Quotation protects a judgment from any special meaning at its call
 * site. Lookup uses its declared name, including for typed ports. */
static Form judgment_name_form(const Reader *r, const Form *word) {
    Form name = *word;
    if (name.kind == F_STRING) {
        const char *text = word_text(r, &name);
        if (name.length && !memchr(text, 0, name.length)) {
            name.text = text;
            name.kind = F_SYMBOL;
        }
    }
    return name;
}

static uint32_t judgment_head_mode(const Reader *r, const TcJudgments *program, const Form *form) {
    if (form->kind != F_LIST || !form->count) return UINT32_MAX;
    Form name = judgment_name_form(r, item_of(r, form, 0));
    return judgment_mode(program, &name);
}

/* A quoted head is a declared judgment. An unquoted prove can name
 * one too, except in the actual (prove SORT LEFT RELATION RIGHT) form. */
static uint32_t judgment_call_mode(const Reader *r, const TcJudgments *program, const Form *call) {
    uint32_t declared = judgment_head_mode(r, program, call);
    if (form_head(r, call, "prove")) {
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

/* The line that this inference cites, or NULL. */
static const JudgmentLemma *judgment_line_at(const TcJudgments *program, size_t rule) {
    return rule >= program->first_line && rule - program->first_line < program->nlines ?
        &program->lines[rule - program->first_line] : NULL;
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
            (!equation || tc_item(terms, mode.sorts, 1) == tc_item(terms, mode.sorts, 2));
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
            if (!lifted || lifted != domain) return false;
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
                                 : "a mode is (mode J (in ...) [(out ...)] [(sorts SORT ...) or (telescope TYPE)] [(observe ~>|~>*|=)] [(first (NAME UNITS) ...)])";
    if (form->count < 3) return fail(r, form->line, form->column, shape);
    const Form *head = item_of(r, form, 1);
    bool quoted = head->kind == F_STRING && form_head(r, form, "ports");
    Form port = quoted ? judgment_name_form(r, head) : *head;
    if (port.kind != F_SYMBOL) return fail(r, form->line, form->column, shape);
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
        else if (relation && is_word(r, relation, "~>*")) observation = JUDGMENT_PATHS;
        else if (relation && is_word(r, relation, "=")) observation = JUDGMENT_EQUATIONS;
        if (!judgment_observation_ports(terms, (JudgmentMode){
                .inputs = inputs, .outputs = outputs, .sorts = sorts, .telescope = telescope,
                .positions = positions, .observation = observation}))
            return fail(r, field->line, field->column, "a computed judgment needs one input and output at the observation's sorts");
    }
    bool first = !provider && form->count > end && form_head(r, item_of(r, form, end), "first");
    const Form *order = first ? item_of(r, form, end) : NULL;
    bool supplied = order && order->count > 1 && is_word(r, item_of(r, order, 1), "supplied");
    end += first;
    if (form->count > end) {
        const Form *extra = item_of(r, form, end);
        return fail(r, extra->line, extra->column, shape);
    }
    const Form *name = &port;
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
        .observation = observation, .provider = provider, .first = first, .supplied_first = supplied, .quoted = quoted};
    program->first_answers |= first;
    program->check_formation |= sorts != 0 || telescope != 0;
    return true;
}

/* The allowances in the (first ...) of a mode, once its inferences are read. */
static bool judgment_allowances(Reader *r, TcJudgments *program, const Form *form) {
    const Form *first = item_of(r, form, form->count - 1);
    if (!form_head(r, first, "first")) return true;
    uint32_t mode = judgment_mode(program, item_of(r, form, 1));
    uint32_t start = mode < program->nmodes && program->modes[mode].supplied_first ? 2 : 1;
    for (uint32_t i = start; i < first->count; ++i) {
        const Form *entry = item_of(r, first, i);
        const Form *name = entry->kind == F_LIST && entry->count == 2 ? item_of(r, entry, 0) : NULL;
        const Form *units = name ? item_of(r, entry, 1) : NULL;
        if (!name || (name->kind != F_SYMBOL && name->kind != F_STRING) || units->kind != F_INTEGER || units->value <= 0)
            return fail(r, entry->line, entry->column, "an allowance is (NAME UNITS), UNITS positive");
        bool known = false;
        for (size_t j = 0; j < program->nrules; ++j) {
            JudgmentRuleInfo *info = &program->rule_info[j];
            if (program->rules[j].judgment != mode || strlen(info->label) != name->end - name->begin ||
                memcmp(info->label, r->text + name->begin, name->end - name->begin)) continue;
            info->allowance = (uint64_t)units->value > SIZE_MAX ? SIZE_MAX : (size_t)units->value;
            program->allowances = known = true;
        }
        if (!known) return fail(r, name->line, name->column, "no inference of this judgment has this name");
    }
    return true;
}

static bool judgment_family_decl(Reader *r, TcJudgments *program, const Form *form) {
    if (form->count != 3) return fail(r, form->line, form->column, "a family is (family F J)");
    Form family = *item_of(r, form, 1), judgment = *item_of(r, form, 2);
    if (program->signature_only) {
        family = judgment_name_form(r, &family);
        judgment = judgment_name_form(r, &judgment);
    }
    const Form *name = &family;
    if (name->kind != F_SYMBOL) return fail(r, form->line, form->column, "a family is (family F J)");
    bool proof = form_head(r, &judgment, "prove") && judgment.count == 1;
    uint32_t mode = proof ? (uint32_t)program->nmodes : judgment_mode(program, &judgment);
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
    uint32_t fresh, depth;   /* names opened by the rule, and the premises around the one that is read */
    TcTerm proof_sort;
} JudgmentReader;

static tr_term judgment_term(JudgmentReader *r, const Form *form) {
    r->variables.judgment_value = !r->proof_sort;
    TcTerm term = term_of(r->reader, r->terms, form, &r->variables, true);
    r->variables.judgment_value = false;
    return r->proof_sort ? tr_operand_of(r->program->context, term) : tr_term_of(r->program->context, term);
}

static tr_term judgment_tuple(JudgmentReader *r, const Form *form, uint32_t first, uint32_t count,
                               const char *head) {
    tr_ctx *context = r->program->context;
    tr_term small[8];
    tr_term *items = count <= 8 ? small : judgment_room(r->terms, count, sizeof(*items));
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
            if (!labels && count < UINT32_MAX) labels = judgment_room(r->terms, (size_t)count + 1, sizeof *labels);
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
    return sort;
}

static bool judgment_has_ports(const tr_ctx *context, tr_term term, const char *head, uint32_t count) {
    return tr_term_kind(context, term) == TR_APP && tr_term_arity(context, term) == count &&
           !strcmp(tr_symbol_name(context, tr_term_symbol(context, term)), head);
}

/* The calculus itself reads the sort of a fresh name and the annotation of
 * a proof question. Contexts and questions are compared by number, so both
 * are in form there. Given an open pattern of a rule, they are written as
 * the pattern can match them. */
static TcDecision judgment_sort_form(TcTerms *terms, tr_ctx *context, bool question,
                                     tr_term pattern, tr_term *value) {
    if (question && !judgment_has_ports(context, *value, "arguments", 4)) return TC_DECIDED_ADMITTED;
    if (question && pattern && !judgment_has_ports(context, pattern, "arguments", 4)) return TC_DECIDED_DECLINED;
    tr_term written = question ? tr_term_arg(context, *value, 0) : *value;
    TcTerm sort = tr_value_written(context, written), form = 0;
    if (!sort) return TC_DECIDED_NO_MEMORY;
    if (!pattern) form = question ? tc_endpoint_form(terms, sort) : tc_sort_form(terms, sort);
    else if (!question) form = tc_sort_view(terms, sort, pattern, TC_NULLARY_SOLVED);
    else {
        TcDecision status = tc_endpoint_view(terms, sort, tr_term_arg(context, pattern, 0), TC_NULLARY_SOLVED, &form);
        if (status != TC_DECIDED_ADMITTED) return status;
    }
    if (!form) return TC_DECIDED_NO_MEMORY;
    if (form == sort) return TC_DECIDED_ADMITTED;
    if (question) {
        tr_term ports[4];
        for (uint32_t i = 0; i < 4; ++i) ports[i] = tr_term_arg(context, *value, i);
        ports[0] = tr_operand_of(context, form);
        *value = ports[0] ? tr_app(context, tr_term_symbol(context, *value), ports) : TR_NONE;
    } else *value = tr_term_of(context, form);
    return *value ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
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
    r->proof_sort = tc_endpoint_form(r->terms, annotation);
    *input = r->proof_sort ? judgment_arguments(r, form, 1, 4) : TR_NONE;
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

static bool judgment_premise(JudgmentReader *r, const Form *form) {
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

static bool judgment_goal(JudgmentReader *r, const Form *form) {
    if (r->depth == TC_PREMISE_DEPTH)
        return fail(r->reader, form->line, form->column, "premises nest at most 1024 deep");
    ++r->depth;
    bool ok = judgment_premise(r, form);
    --r->depth;
    return ok;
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
        /* A mode without outputs can say of which sorts the arguments are.
         * They stand in the order of the declaration. */
        JudgmentMode *mode = &program->modes[found];
        if (mode->provider || mode->outputs || mode->first || mode->observation != JUDGMENT_RULES || mode->inputs != inputs)
            return fail(source, name->line, name->column, "conflicting command mode");
        mode->command = true;
        mode->positions = 0;
        return true;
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
            sorts[i] = term_of(source, terms, item_of(source, field, 1), &r->variables, true);
            r->variables.parameter_sort = false;
            if (!sorts[i] || !premise_term_in_scope(terms, sorts[i], i, 0)) {
                free(sorts);
                return fail(source, field->line, field->column, "invalid parameter sort");
            }
        }
        bool named = var->kind == F_VARIABLE && var->length > 1 && !spelled("$_", var->text, var->length);
        uint32_t slot = named ? scope_index(&r->variables, var->text, var->length) : i + 1;
        if (slot != i) {
            free(sorts);
            return slot == UINT32_MAX ? no_memory(source) :
                fail(source, var->line, var->column, "expected distinct rule parameters");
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
        uint32_t mode = judgment_head_mode(source, program, head);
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
        /* A compiler may retain the conclusion of an inference whose
         * premises it cannot search. The marker has no derivation.
         * Match the input before reporting that coverage is open. */
        if (!admission && start + 1 == bar && is_word(source, premise, "...")) {
            ok = judgment_add_goal(&r, (tc_call_goal){.kind = TC_CALL_CUTOFF});
            continue;
        }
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
                result_names, r.request_names, r.scope_names, r.collection_names, 0, SORTS_CHECKED};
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

/* The arguments that were read have to be closed terms, with names only where
 * a context can declare them. */
static bool judgment_expect_closed(Reader *r, const Form *form, tr_ctx *context, const Scope *read,
                                   const JudgmentConclusion *claim, bool open) {
    const tr_term tuples[] = {claim->input, claim->output};
    const char *wrong = read->count ? "an argument here has no unknown" : NULL;
    for (size_t i = 0; !wrong && i < 2; ++i) {
        uint32_t names = 0;
        if (tuples[i] && !tr_term_closed_scope(context, tuples[i], &names)) wrong = "a term here has no loose index";
        else if (names && !open) wrong = "a name here needs a context that declares it";
    }
    return !wrong || fail(r, form->line, form->column, wrong);
}

static bool judgment_closed_call(TcJudgments *program, const JudgmentConclusion *claim, bool open) {
    return judgment_closed_tuple(program->context, claim->input, open) &&
           judgment_closed_tuple(program->context, claim->output, open);
}

/* A question can have unknowns. `$x` in it asks what x is. */
static bool judgment_unknowns(Reader *source, TcJudgments *program, const Form *form, const Scope *read, JudgmentQuery *query) {
    tr_ctx *context = program->context;
    if (!read->count) return true;
    tr_term *names = calloc(read->count, sizeof(*names));
    if (!names) return no_memory(source);
    for (uint32_t i = 0; i < read->count; ++i) names[i] = tr_string(context, read->name[i], read->length[i]);
    query->unknowns = read->count;
    query->asked = tr_app(context, tr_symbol(context, "arguments", read->count), names);
    free(names);
    return query->asked || fail(source, form->line, form->column, "a question with too many unknowns");
}

/* With `asked` the arguments can have unknowns. */
static bool judgment_full(Reader *source, TcTerms *terms, TcJudgments *program, const Form *call,
                          bool open, JudgmentConclusion *claim, TcSpelling *input_names, JudgmentQuery *asked) {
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
    if (ok && asked && !proof && r.variables.count) ok = judgment_unknowns(source, program, call, &r.variables, asked);
    else ok = ok && judgment_expect_closed(source, call, program->context, &r.variables, claim, open);
    scope_free(&r.variables);
    return ok || fail(source, call->line, call->column, "a full judgment needs closed arguments");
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
    if (judgment_sort_form(terms, program->context, false, TR_NONE, &sort) != TC_DECIDED_ADMITTED)
        return no_memory(source);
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
        JudgmentQuery unknown = {0};
        if (!judgment_full(source, terms, program, item_of(source, form, position), open, &claim, &input_names,
                           form_only ? NULL : &unknown)) return false;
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
                               .candidates = candidates, .shared = shared, .rank = rank,
                               .unknowns = unknown.unknowns, .asked = unknown.asked};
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
    JudgmentQuery query = {.mode = mode, .input = input, .input_names = input_names,
                           .expected = output, .derive = derive, .shared = shared};
    bool closed = input && (r.variables.count ? !publish && judgment_unknowns(source, program, form, &r.variables, &query) :
        tr_term_closed_scope(program->context, input, &names) && !names &&
        (!exact || (output && tr_term_closed_scope(program->context, output, &names) && !names)));
    scope_free(&r.variables);
    if (!closed) return fail(source, form->line, form->column, "query inputs and expected outputs must be closed");
    return judgment_enqueue(source, program, query);
}

static bool receipt_count(const Form *form, uint64_t maximum, uint64_t *value) {
    if (form->kind != F_INTEGER || form->value < 0 || (uint64_t)form->value > maximum) return false;
    *value = (uint64_t)form->value;
    return true;
}

/* False if the table has no such entry, and no value if it was released. */
static bool receipt_known(ReceiptTable *table, uint64_t number, EntryTerm *entry) {
    *entry = (EntryTerm){0};
    if (number < table->first) return table->first - number <= table->released;
    if (number - table->first >= table->count) return false;
    ReceiptCell *cell = &table->cells[number - table->first];
    cell->used = true;
    *entry = cell->term;
    return true;
}

/* Positions in a shared receipt are one based and local to this derivation.
 * The table grows after each definition, so every edge points backwards.
 * The term universe retains sharing across all later operand reads. */
static bool receipt_reference(Reader *r, ReceiptTable *table, const Form *form, EntryTerm *entry) {
    uint64_t number;
    if (!receipt_count(form, INT64_MAX, &number) ||
        !(table->outside ? r->outside->entry(r->outside->data, table->outside, number, entry) :
                           receipt_known(table, number, entry))) return false;
    return entry->value || fail(r, form->line, form->column, "this entry was released");
}

static bool receipt_entry(Reader *r, tr_ctx *context, ReceiptTable *table, const Form *form, EntryTerm *entry);

/* A term by its number in the table, or written in place as an entry is. The
 * parts of an entry are asked for in the order of its text. */
static bool receipt_part(Reader *r, tr_ctx *context, ReceiptTable *table, const Form *form, EntryTerm *part) {
    if (form->kind == F_INTEGER) return receipt_reference(r, table, form, part);
    if (form->kind != F_LIST || !table->ready) return receipt_entry(r, context, table, form, part);
    *part = *table->ready++;
    return true;
}

static bool receipt_unfinished(Reader *r, const Form *form) {
    return r->terms->failed || tc_memory_short() ? no_memory(r) :
           fail(r, form->line, form->column, "the budget is too small for this entry");
}

/* The sort of a part, zero if nothing says it. If its text does not, then a
 * constructor does. */
static bool receipt_sort(Reader *r, tr_ctx *context, const Form *form, const EntryTerm *part, TcTerm *sort) {
    ProgramView program = tc_program_view(r->outside->program);
    *sort = part->sort ? part->sort :
            tc_formation_sort(r->terms, &program, tr_term_written(context, part->value), NULL, 0, &r->work);
    return *sort || r->work || receipt_unfinished(r, form);
}

/* A term that is written as a sort. */
static bool receipt_sort_value(Reader *r, tr_ctx *context, const Form *form, tr_term term, TcTerm *sort) {
    TcBinder *binder = NULL;
    *sort = tr_term_written(context, term);
    TcDecision status = tc_computed_sort(r->terms, &binder, sort, &r->work);
    tc_binder_free(binder);
    return status == TC_DECIDED_ADMITTED || receipt_unfinished(r, form);
}

/* The members of a set have no order in a value. */
static tr_term receipt_value(Reader *r, tr_ctx *context, const Form *form, tr_term term) {
    TcTerm written = term ? tr_value_written(context, term) : 0;
    if (!written || tc_kind(r->terms, written) != TC_EXPRESSION || !tc_length(r->terms, written)) return term;
    TcTerm value = collection_value(r, r->terms, form, written, NULL);
    return value == written ? term : value ? tr_term_of(context, value) : TR_NONE;
}

/* (abstract ARGUMENT BODY) binds a new variable at each place of the closed
 * term ARGUMENT in BODY. (at ABSTRACTION ARGUMENT) is its body with the closed
 * term ARGUMENT at each place of its variable. Both speak of the values of
 * their parts and make a value: the members of a set in it have no order. */
static bool receipt_variable(Reader *r, tr_ctx *context, ReceiptTable *table, const Form *form, EntryTerm *made) {
    bool at = form_head(r, form, "at");
    EntryTerm first, second;
    if (!receipt_part(r, context, table, item_of(r, form, 1), &first) ||
        !receipt_part(r, context, table, item_of(r, form, 2), &second)) return false;
    uint32_t names;
    const char *wrong = at && tr_term_kind(context, first.value) != TR_LAM ? "expected an abstraction" :
                        !tr_term_closed_scope(context, second.value, &names) ||
                        (!at && !tr_term_closed_scope(context, first.value, &names)) ? "a term here has no loose index" : NULL;
    if (wrong) return fail(r, form->line, form->column, wrong);
    uint64_t unbounded = UINT64_MAX, *work = r->outside ? &r->work : &unbounded;
    TcTerm value;
    if (at) {
        tr_term body = tr_subst_bvar_within(context, tr_term_arg(context, first.value, 0), 0, second.value, work);
        value = body ? tr_value_written(context, body) : 0;
    } else
        value = tc_binder_abstract_within(r->terms, tr_value_written(context, first.value),
                                          tr_value_written(context, second.value), work);
    if (value && r->collections) {
        r->open_collections = true;
        if (tc_normalize_value(r->terms, value, false, &r->value_laws, &value, work) != TC_DECIDED_ADMITTED) value = 0;
    }
    if (!value) return *work && !tc_memory_short() ? false : receipt_unfinished(r, form);
    TcTerm argument, body;
    if (at && first.sort) {
        TcBinder *binder = NULL;
        TcDecision status = tc_function_scope(r->terms, &binder, first.sort, tr_value_written(context, second.value),
                                              &argument, &made->sort, work);
        tc_binder_free(binder);
        if (status == TC_DECIDED_INTERRUPTED) return receipt_unfinished(r, form);
        if (status != TC_DECIDED_ADMITTED) made->sort = 0;
    } else if (!at && r->outside) {
        if (!receipt_sort(r, context, form, &first, &argument) || !receipt_sort(r, context, form, &second, &body)) return false;
        TcTerm below = argument && body ?
            tc_binder_abstract_within(r->terms, tr_value_written(context, first.value), body, work) : 0;
        if (!below && !*work) return receipt_unfinished(r, form);
        made->sort = below ? tc_abstraction_sort(r->terms, argument, tc_item(r->terms, below, 1)) : 0;
    }
    made->written = made->value = tr_term_of(context, value);
    return made->value != TR_NONE;
}

/* A contiguous prefix of earlier entries, in binding order. Only
 * positions actually used by the body are read. Like at, instantiation
 * consumes closed values and never inherits an unchecked sort. */
typedef struct {
    Reader *reader;
    tr_ctx *context;
    TcTerm table;
    uint64_t first;
} ReceiptScope;

static TcTerm receipt_image(const void *data, uint32_t position) {
    const ReceiptScope *row = data;
    Reader *r = row->reader;
    EntryTerm entry;
    if (!r->work) return 0;
    --r->work;
    if (!r->outside->entry(r->outside->data, row->table, row->first + position, &entry) || !entry.value)
        return 0;
    return tr_value_written(row->context, entry.value);
}

static bool receipt_instantiate(Reader *r, tr_ctx *context, ReceiptTable *table, const Form *form, EntryTerm *made) {
    const Form *name = item_of(r, form, 1);
    uint64_t first, count;
    if (name->kind != F_SYMBOL || !receipt_count(item_of(r, form, 2), INT64_MAX, &first) ||
        !receipt_count(item_of(r, form, 3), UINT32_MAX, &count) || first > INT64_MAX - count)
        return fail(r, form->line, form->column, "expected (instantiate TABLE FIRST COUNT BODY)");
    EntryTerm body;
    if (!receipt_part(r, context, table, item_of(r, form, 4), &body)) return false;
    TcTerm source = tr_term_written(context, body.value), result = 0;
    if (!source || !r->work) return receipt_unfinished(r, form);
    --r->work;
    ReceiptScope row = {r, context, tc_symbol(r->terms, name->text, name->length), first};
    TcBinder *binder = tc_binder_new(r->terms);
    if (!binder || !row.table) { tc_binder_free(binder); return no_memory(r); }
    TcDecision status = tc_binder_substitute_projection(binder, source, (uint32_t)count, receipt_image, &row, &result);
    tc_binder_free(binder);
    if (status != TC_DECIDED_ADMITTED) {
        if (!r->work || tc_memory_short() || r->terms->failed) return receipt_unfinished(r, form);
        return fail(r, form->line, form->column, "a loose index needs a previous closed entry");
    }
    if (r->collections) {
        r->open_collections = true;
        if (tc_normalize_value(r->terms, result, false, &r->value_laws, &result, &r->work) != TC_DECIDED_ADMITTED)
            return receipt_unfinished(r, form);
    }
    made->written = made->value = tr_term_of(context, result);
    return made->value != TR_NONE;
}

/* What a sort is, at most so many bytes of it. */
static void receipt_print_sort(const Reader *r, FILE *out, TcTerm sort, size_t most) {
    char *text = NULL;
    size_t length = 0;
    FILE *whole = tc_text_open(&text, &length);
    if (whole) tc_print(r->terms, sort, whole);
    if (whole && tc_text_close(whole)) {
        if (length <= most) fputs(text, out);
        else fprintf(out, "%.*s...", (int)(most - 3), text);
    }
    free(text);
}

static bool receipt_fail_sort(Reader *r, const Form *form, TcTerm sort, const char *what) {
    if (r->error->message[0]) return false;
    r->error->line = form->line;
    r->error->column = form->column;
    FILE *out = fmemopen(r->error->message, sizeof r->error->message, "w");
    if (!out) return no_memory(r);
    receipt_print_sort(r, out, sort, 70);
    fputs(what, out);
    fclose(out);
    return false;
}

static bool receipt_misfit(Reader *r, const Form *form, TcMisfit misfit) {
    if (r->error->message[0]) return false;
    r->error->line = form->line;
    r->error->column = form->column;
    FILE *out = fmemopen(r->error->message, sizeof r->error->message, "w");
    if (!out) return no_memory(r);
    if (misfit.parts != TC_NO_NUMBER) fprintf(out, "this constructor takes %" PRIu32 " part%s here", misfit.parts, misfit.parts == 1 ? "" : "s");
    else if (!misfit.sort) fprintf(out, "the sort of part %" PRIu32 " is not known", misfit.part);
    else {
        if (misfit.part) fprintf(out, "part %" PRIu32 " has the sort ", misfit.part);
        else fputs("a term of the sort ", out);
        receipt_print_sort(r, out, misfit.part ? misfit.sort : misfit.wanted, 70);
        fputs(misfit.part ? ", expected " : " cannot have the sort ", out);
        receipt_print_sort(r, out, misfit.part ? misfit.wanted : misfit.sort, 70);
    }
    fclose(out);
    return false;
}

/* The constructor applied to these parts and to what their sorts show. */
static bool receipt_constructed(Reader *r, const Form *form, const TcConstructor *constructor, const TcSortEntry *parts,
                                uint32_t count, TcTerm expected, TcSortEntry *made) {
    ProgramView program = tc_program_view(r->outside->program);
    TcMisfit misfit;
    TcDecision status = tc_construct(r->terms, &program, constructor, parts, count, expected, made, &misfit, &r->work);
    return status == TC_DECIDED_ADMITTED ||
           (status == TC_DECIDED_DECLINED ? receipt_misfit(r, form, misfit) : receipt_unfinished(r, form));
}

/* (construct HEAD PART ...) is the constructor applied to these parts and to
 * what their sorts show, in the order of its fields. (construct-at SORT HEAD
 * PART ...) has this sort, and what it shows is left out as well. */
static bool receipt_construct(Reader *r, tr_ctx *context, ReceiptTable *table, const Form *form, EntryTerm *made) {
    uint32_t at = form_head(r, form, "construct-at") ? 2 : 1;
    const Form *name = form->count > at ? item_of(r, form, at) : NULL;
    if (!name || (name->kind != F_SYMBOL && name->kind != F_STRING))
        return fail(r, form->line, form->column, "expected (construct HEAD PART ...) or (construct-at SORT HEAD PART ...)");
    ProgramView program = tc_program_view(r->outside->program);
    TcTerm head = name->kind == F_STRING ? tc_string(r->terms, word_text(r, name), name->length) :
                                           tc_symbol(r->terms, name->text, name->length);
    const TcConstructor *constructor = head ? tc_constructor(&program, head) : NULL;
    if (!constructor) return fail(r, name->line, name->column, "this constructor has no declaration");
    TcTerm expected = 0;
    if (at == 2) {
        EntryTerm wanted;
        if (!receipt_part(r, context, table, item_of(r, form, 1), &wanted) ||
            !receipt_sort_value(r, context, form, wanted.value, &expected)) return false;
    }
    uint32_t count = form->count - at - 1;
    TcSortEntry few[16], *parts = 2 * (uint64_t)count <= 16 ? few : calloc(2 * (size_t)count, sizeof(*parts)), term;
    if (!parts) return no_memory(r);
    TcSortEntry *written = parts + count;
    bool ok = true, differ = false;
    for (uint32_t i = 0; ok && i < count; ++i) {
        EntryTerm part;
        TcTerm sort;
        ok = receipt_part(r, context, table, item_of(r, form, at + 1 + i), &part) && receipt_sort(r, context, form, &part, &sort);
        if (!ok) break;
        parts[i] = (TcSortEntry){.name = tr_term_written(context, part.value), .sort = sort};
        written[i] = (TcSortEntry){.name = tr_term_written(context, part.written), .sort = sort};
        differ |= part.written != part.value;
    }
    if (ok && (ok = receipt_constructed(r, form, constructor, parts, count, expected, &term))) {
        *made = (EntryTerm){.value = tr_term_of(context, term.name), .sort = term.sort};
        made->written = made->value;
        if (differ && (ok = receipt_constructed(r, form, constructor, written, count, expected, &term)))
            made->written = tr_term_of(context, term.name);
        made->value = ok ? receipt_value(r, context, form, made->value) : TR_NONE;
        ok = made->value != TR_NONE;
    }
    if (parts != few) free(parts);
    return ok;
}

/* (name N SORT), (bound N SORT) and (lam SORT PART) say what sort the variable
 * has. */
static bool receipt_sorted(Reader *r, tr_ctx *context, ReceiptTable *table, const Form *form, EntryTerm *made) {
    bool abstraction = form_head(r, form, "lam");
    EntryTerm says, body;
    if (!receipt_part(r, context, table, item_of(r, form, abstraction ? 1 : 2), &says)) return false;
    ProgramView program = tc_program_view(r->outside->program);
    TcTerm known = tc_sort_universe(r->terms, &program), universe, variable, of;
    if (!receipt_sort(r, context, form, &says, &universe) || !receipt_sort_value(r, context, form, says.value, &variable)) return false;
    if (known && universe && !tc_same_sort(r->terms, known, universe))
        return fail(r, form->line, form->column, "a variable has a sort, and this is a term");
    if (!abstraction) {
        uint64_t index;
        if (!receipt_count(item_of(r, form, 1), UINT32_MAX - 1u, &index)) return false;
        made->sort = variable;
        made->written = made->value = form_head(r, form, "name") ? tr_name(context, (uint32_t)index) : tr_bvar(context, index);
        return true;
    }
    if (!receipt_part(r, context, table, item_of(r, form, 2), &body) || !receipt_sort(r, context, form, &body, &of)) return false;
    if (of) made->sort = tc_abstraction_sort(r->terms, variable, of);
    made->written = tr_lam(context, body.written);
    made->value = tr_lam(context, body.value);
    return true;
}

/* The parts under this operation, as they are written or as values. */
static tr_term receipt_application(Reader *r, tr_ctx *context, const char *head, const EntryTerm *parts, uint32_t arity,
                                   bool as_value) {
    tr_term local[16], *args = arity <= 16 ? local : calloc(arity, sizeof(*args));
    if (!args) { no_memory(r); return TR_NONE; }
    for (uint32_t i = 0; i < arity; ++i) args[i] = as_value ? parts[i].value : parts[i].written;
    if (arity && !strcmp(head, TR_TUPLE) && tr_term_kind(context, args[0]) == TR_APP) {
        /* A tuple can begin with a tag, whose sort is put in form. */
        TcTerm written = tr_value_written(context, args[0]);
        TcTerm tag = written ? tc_tagged_head(r->terms, written, arity, 0) : 0;
        if (tag != written) args[0] = tag ? tr_operand_of(context, tag) : TR_NONE;
    }
    tr_term term = !arity || args[0] ? tr_app(context, tr_symbol(context, head, arity), args) : TR_NONE;
    if (args != local) free(args);
    return term;
}

static bool receipt_word(EntryTerm *entry, tr_term term) {
    entry->written = entry->value = term;
    return term != TR_NONE;
}

/* An entry whose parts are ready. */
static bool receipt_one(Reader *r, tr_ctx *context, ReceiptTable *table, const Form *form, EntryTerm *entry) {
    *entry = (EntryTerm){0};
    if (form->kind == F_INTEGER) return receipt_word(entry, tr_code(context, form->value));
    if (form->kind == F_BIG_INTEGER) return receipt_word(entry, tr_number(context, form->text, form->length));
    if (form->kind == F_STRING) return receipt_word(entry, tr_string(context, word_text(r, form), form->length));
    if (form->kind != F_LIST || form->count < 2) return false;
    if (r->outside && form_head(r, form, "of")) return outside_entry(r, form, entry);
    if (r->outside && form->count == 5 && form_head(r, form, "instantiate"))
        return receipt_instantiate(r, context, table, form, entry);
    if (r->outside && (form_head(r, form, "construct") || form_head(r, form, "construct-at")))
        return receipt_construct(r, context, table, form, entry);
    if (form->count == 3 && (form_head(r, form, "abstract") || form_head(r, form, "at")))
        return receipt_variable(r, context, table, form, entry);
    if (r->outside && form->count == 3 && (form_head(r, form, "name") || form_head(r, form, "bound") || form_head(r, form, "lam")))
        return receipt_sorted(r, context, table, form, entry);
    const Form *value = item_of(r, form, 1);
    uint64_t index;
    if (form->count == 2) {
        if (form_head(r, form, "integer"))
            return (value->kind == F_INTEGER || value->kind == F_BIG_INTEGER) && receipt_one(r, context, table, value, entry);
        if (form_head(r, form, "name"))
            return receipt_count(value, UINT32_MAX - 1u, &index) && receipt_word(entry, tr_name(context, (uint32_t)index));
        if (form_head(r, form, "bound"))
            return receipt_count(value, INT64_MAX, &index) && receipt_word(entry, tr_bvar(context, index));
        if (form_head(r, form, "lam")) {
            EntryTerm body;
            if (!receipt_part(r, context, table, value, &body)) return false;
            *entry = (EntryTerm){.written = tr_lam(context, body.written), .value = tr_lam(context, body.value)};
            return true;
        }
    }
    if (!form_head(r, form, "app") || value->kind != F_STRING) return false;
    const char *text = word_text(r, value);
    if (!value->length || memchr(text, 0, value->length)) return false;
    uint32_t arity = form->count - 2;
    EntryTerm few[16] = {{0}}, *parts = arity <= 16 ? few : calloc(arity, sizeof(*parts));
    char *head = malloc(value->length + 1);
    bool ok = (parts && head) || no_memory(r), differ = false;
    for (uint32_t i = 0; ok && i < arity; ++i) {
        ok = receipt_part(r, context, table, item_of(r, form, i + 2), &parts[i]);
        differ |= ok && parts[i].written != parts[i].value;
    }
    if (ok) {
        memcpy(head, text, value->length);
        head[value->length] = 0;
        entry->written = receipt_application(r, context, head, parts, arity, false);
        entry->value = receipt_value(r, context, form, differ ? receipt_application(r, context, head, parts, arity, true) :
                                                                entry->written);
    }
    free(head);
    if (parts != few) free(parts);
    return ok && entry->value != TR_NONE;
}

/* The next item from `at` on that is a list. */
static uint32_t receipt_nested(const Reader *r, const Form *form, uint32_t at) {
    while (at < form->count && item_of(r, form, at)->kind != F_LIST) ++at;
    return at;
}

/* Every list in an entry is an entry in place. They are read from the inside,
 * by a loop, since they can nest deeply. */
static bool receipt_entry(Reader *r, tr_ctx *context, ReceiptTable *table, const Form *form, EntryTerm *entry) {
    typedef struct { const Form *form; uint32_t at; size_t parts; } Opened;
    if (form->kind != F_LIST || receipt_nested(r, form, 0) == form->count) return receipt_one(r, context, table, form, entry);
    Opened *opened = NULL;
    EntryTerm *ready = NULL;
    size_t depth = 0, most = 0, count = 0, capacity = 0;
    bool ok = true;
    for (const Form *next = form; ok;) {
        if (next) {
            if (depth == most) {
                Opened *more = realloc(opened, (most = most ? 2 * most : 16) * sizeof(*more));
                if (!more) { ok = no_memory(r); break; }
                opened = more;
            }
            opened[depth++] = (Opened){next, 0, count};
        }
        Opened *top = &opened[depth - 1];
        top->at = receipt_nested(r, top->form, top->at);
        if (top->at < top->form->count) { next = item_of(r, top->form, top->at++); continue; }
        table->ready = ready ? ready + top->parts : NULL;
        ok = receipt_one(r, context, table, top->form, entry);
        table->ready = NULL;
        count = top->parts;
        next = NULL;
        if (!ok || !--depth) break;
        if (count == capacity) {
            EntryTerm *more = realloc(ready, (capacity = capacity ? 2 * capacity : 16) * sizeof(*more));
            if (!more) { ok = no_memory(r); break; }
            ready = more;
        }
        ready[count++] = *entry;
    }
    free(opened);
    free(ready);
    return ok;
}

/* Whether this text has all parts of the term that it stands for, and nothing
 * else, as the sort of a variable is. */
static bool receipt_shows(const Reader *r, const Form *entry, TcTerm term) {
    if (form_head(r, entry, "construct")) return tc_length(r->terms, term) == entry->count - 1;
    if (form_head(r, entry, "construct-at")) return tc_length(r->terms, term) == entry->count - 2;
    return !form_head(r, entry, "of") && !form_head(r, entry, "abstract") && !form_head(r, entry, "at") &&
           !form_head(r, entry, "instantiate") &&
           !(entry->count == 3 && (form_head(r, entry, "name") || form_head(r, entry, "bound") || form_head(r, entry, "lam")));
}

static bool receipt_cell(Reader *r, tr_ctx *context, ReceiptTable *table, const Form *entry, ReceiptCell *cell) {
    *cell = (ReceiptCell){0};
    if (!receipt_entry(r, context, table, entry, &cell->term)) return false;
    cell->shows = cell->term.written == cell->term.value &&
                  receipt_shows(r, entry, tr_value_written(context, cell->term.value));
    return true;
}

static bool receipt_terms(Reader *r, tr_ctx *context, const Form *first, ReceiptTable *table) {
    if (r->outside && first->count == 2 && item_of(r, first, 1)->kind == F_SYMBOL) {
        const Form *name = item_of(r, first, 1);
        table->outside = tc_symbol(r->terms, name->text, name->length);
        return table->outside || no_memory(r);
    }
    table->first = 1;
    table->cells = calloc(first->count, sizeof(*table->cells));
    if (!table->cells) return no_memory(r);
    for (uint32_t i = 1; i < first->count; ++i) {
        const Form *entry = item_of(r, first, i);
        ReceiptCell cell;
        if (!receipt_cell(r, context, table, entry, &cell)) {
            free(table->cells);
            return fail(r, entry->line, entry->column, "invalid term or forward reference in shared derivation");
        }
        table->cells[table->count++] = cell;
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
        EntryTerm root;
        uint32_t names;
        valid = receipt_reference(r, &table, item_of(r, form, 2), &root) &&
                tr_term_closed_scope(context, root.written, &names) && !names;
        if (!valid) fail(r, form->line, form->column, "a shared proof needs one closed root");
        valid = receipt_finish(r, first, &table, valid);
        if (valid && !(*claim = tr_value_written(context, root.written))) valid = no_memory(r);
    }
    tr_ctx_free(context);
    return valid;
}

/* The value of a term, and the term as it is written. */
static tr_term receipt_term(Reader *r, TcJudgments *program, const Form *form, tr_term *written) {
    if (program->reading_terms) {
        EntryTerm part;
        if (!receipt_part(r, program->context, program->reading_terms, form, &part)) return TR_NONE;
        if (written) *written = part.written;
        return part.value;
    }
    /* A submitted term has the same object syntax as the question.
     * Parsing it again as solver notation loses singleton applications
     * and bypasses the selected language's literal reading. */
    tr_term read[2] = {0};
    for (int as_value = 1; as_value >= 0; --as_value) {
        Scope scope = {.receipt_names = true, .receipt_binders = true, .judgment_value = as_value};
        TcTerm term = term_of(r, r->terms, form, &scope, false);
        bool closed = term && !scope.count, rearranged = scope.rearranged;
        scope_free(&scope);
        if (!closed) return TR_NONE;
        read[as_value] = tr_term_of(program->context, term);
        if (!written || !rearranged) break;
    }
    if (written) *written = read[0] ? read[0] : read[1];
    return read[1];
}

/* An instance of a lemma returns its conclusion. If that is a proof question,
 * its annotation is put in form like that of a question that is asked. */
static bool receipt_lemma_question(TcTerms *terms, const TcJudgments *program, uint32_t judgment, tr_term *output) {
    tr_ctx *context = program->context;
    const JudgmentLemma *lemma = judgment_lemma_at(program, judgment);
    if (!lemma || lemma->conclusion.mode != program->nmodes || !judgment_has_ports(context, *output, "arguments", 2))
        return true;
    tr_term claim[] = {tr_term_arg(context, *output, 0), tr_term_arg(context, *output, 1)};
    if (judgment_sort_form(terms, context, true, TR_NONE, &claim[0]) != TC_DECIDED_ADMITTED) return false;
    *output = tr_app(context, tr_term_symbol(context, *output), claim);
    return *output != TR_NONE;
}

/* The same for a question that a sequent states: its input and its output. */
static bool receipt_question_form(TcTerms *terms, const TcJudgments *program, uint32_t judgment, tr_term ports[2]) {
    if (judgment != program->nmodes) return receipt_lemma_question(terms, program, judgment, &ports[1]);
    return judgment_sort_form(terms, program->context, true, TR_NONE, &ports[0]) == TC_DECIDED_ADMITTED;
}

/* A positional sequent is written in declaration order. The receiving mode
 * chooses how to split it into operands and results for replay. The terms of a
 * judgment are values. The form in which they are written is kept beside. */
static bool receipt_ports(Reader *r, const TcTerms *terms, TcJudgments *program, uint32_t judgment,
                          const Form *given, const Form *returned, tr_term value[2], tr_term written[2]) {
    if (returned) {
        value[0] = receipt_term(r, program, given, &written[0]);
        value[1] = receipt_term(r, program, returned, &written[1]);
        return value[0] && value[1] && receipt_question_form(r->terms, program, judgment, value) &&
            receipt_question_form(r->terms, program, judgment, written);
    }
    if (judgment >= program->nmodes || !form_head(r, given, "arguments")) return false;
    const JudgmentMode *mode = &program->modes[judgment];
    if (!mode->telescope && !mode->sorts) return false;
    uint32_t count = mode->inputs + mode->outputs;
    if (given->count - 1 != count) return false;
    tr_term tuple = TR_NONE, text = TR_NONE;
    if (!program->reading_terms) tuple = receipt_term(r, program, given, &text);
    else {
        tr_term *values = calloc(count ? 2 * (size_t)count : 1, sizeof(*values));
        if (!values) return no_memory(r);
        tr_term *texts = values + count;
        bool ok = true, rearranged = false;
        for (uint32_t i = 0; ok && i < count; ++i) {
            values[i] = receipt_term(r, program, item_of(r, given, i + 1), &texts[i]);
            ok = values[i] != TR_NONE;
            rearranged |= ok && values[i] != texts[i];
        }
        uint32_t arguments = tr_symbol(program->context, "arguments", count);
        if (ok) tuple = tr_app(program->context, arguments, values);
        text = ok && rearranged ? tr_app(program->context, arguments, texts) : tuple;
        free(values);
    }
    if (!judgment_split(r, terms, program->context, mode, tuple, &value[0], &value[1])) return false;
    written[0] = value[0];
    written[1] = value[1];
    return text == tuple || judgment_split(r, terms, program->context, mode, text, &written[0], &written[1]);
}

static bool receipt_named_judgment(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form,
                                    uint32_t mode, tr_term *input, tr_term *output) {
    JudgmentReader reader = {.reader = r, .terms = terms, .program = program, .variables.receipt_names = true};
    bool ok = judgment_signature(&reader, form, mode, input, output) && !reader.variables.count;
    scope_free(&reader.variables);
    return ok;
}

/* A claim with every set and bag of it in canonical form. */
static tr_term receipt_claim_value(Reader *r, TcJudgments *program, const Form *form, tr_term claim) {
    TcTerm written = tr_value_written(program->context, claim), value;
    uint64_t remaining = UINT64_MAX;
    TcDecision status = written ? tc_normalize_value(r->terms, written, false, &r->value_laws, &value, &remaining) :
                                  TC_DECIDED_NO_MEMORY;
    if (status == TC_DECIDED_ADMITTED) return tr_term_of(program->context, value);
    if (status == TC_DECIDED_NO_MEMORY) no_memory(r);
    else fail(r, form->line, form->column, "invalid collection value in judgment");
    return TR_NONE;
}

/* A sequent below a context: bindings for its own names, its hypotheses, and
 * its conclusion at the end. */
typedef struct {
    tc_assumption *entries;
    size_t count;
    uint32_t names;
} JudgmentSequent;

/* (sequent (given FAMILY JUDGMENT INPUT OUTPUT) ...), the conclusion last,
 * below (Pi SORT (x. ...)) for each name of its own. So two sequents that differ
 * in these names are one term, and the names that this term has are those of
 * the context around it. */
static tr_term judgment_close_sequent(TcJudgments *program, TcTerms *terms, const tc_assumption *entries, size_t count) {
    tr_ctx *context = program->context;
    TcSortEntry *names = judgment_room(terms, count, sizeof(*names));
    TcTerm *says = judgment_room(terms, count + 1, sizeof(*says)), given = tc_symbol(terms, "given", 5);
    bool ok = names && says && given && count < UINT32_MAX;
    uint32_t bound = 0, length = 0;
    if (ok) ok = (says[length++] = tc_symbol(terms, "sequent", 7)) != 0;
    for (size_t i = 0; ok && i < count; ++i) {
        TcTerm input = tr_value_written(context, entries[i].input), output = tr_value_written(context, entries[i].output);
        ok = input && output;
        if (!ok) break;
        if (entries[i].family == JUDGMENT_BINDING) { names[bound++] = (TcSortEntry){input, output}; continue; }
        TcTerm parts[] = {given, tc_integer(terms, entries[i].family), tc_integer(terms, entries[i].judgment), input, output};
        ok = parts[1] && parts[2] && (says[length++] = tc_expression(terms, parts, 5)) != 0;
    }
    TcTerm closed = ok ? tc_expression(terms, says, length) : 0;
    if (closed) closed = tc_close_telescope(terms, (TcOpenScope){names, bound}, closed);
    free(names);
    free(says);
    return closed ? tr_term_of(context, closed) : TR_NONE;
}

/* The same sequent with the numbers from `first` on as its names. They are
 * greater than those that it has from its context. */
static bool judgment_open_sequent(TcJudgments *program, TcTerms *terms, tr_term closed, uint64_t first,
                                  JudgmentSequent *opened) {
    tr_ctx *context = program->context;
    TcBinder *binder = tc_binder_new(terms);
    TcTerm at = tr_value_written(context, closed), sort, body;
    size_t capacity = 0;
    *opened = (JudgmentSequent){0};
    bool ok = binder && at, numbered = true;
    for (uint32_t i = 1; ok;) {
        bool bound = tc_telescope_field(terms, at, &sort, &body);
        if (!bound && i == tc_length(terms, at)) break;
        tc_assumption *entries = judgment_grow(opened->entries, opened->count, &capacity, sizeof(*entries));
        if (!entries) { ok = false; break; }
        opened->entries = entries;
        tc_assumption *entry = &entries[opened->count++];
        if (bound) {
            uint64_t number = first + opened->names++;
            if (number >= UINT32_MAX) { numbered = ok = false; break; }
            tr_term name = tr_name(context, (uint32_t)number);
            *entry = (tc_assumption){JUDGMENT_BINDING, JUDGMENT_BINDING, name, tr_term_of(context, sort)};
            at = name ? tc_binder_substitute(binder, tc_item(terms, body, 1), tr_value_written(context, name)) : 0;
        } else {
            TcTerm says = tc_item(terms, at, i++);
            *entry = (tc_assumption){(uint32_t)tc_value(terms, tc_item(terms, says, 1)),
                                     (uint32_t)tc_value(terms, tc_item(terms, says, 2)),
                                     tr_term_of(context, tc_item(terms, says, 3)), tr_term_of(context, tc_item(terms, says, 4))};
        }
        ok = at && entry->input && entry->output;
    }
    tc_binder_free(binder);
    if (ok) return true;
    free(opened->entries);
    *opened = (JudgmentSequent){0};
    if (numbered) terms->failed = true;   /* otherwise there are not enough numbers for its names */
    return false;
}

static bool receipt_given(Reader *r, TcTerms *terms, TcJudgments *program, const Form *given, tc_assumption *assumption) {
    if (given->kind != F_LIST || !given->count) return false;
    Form head = *item_of(r, given, 0);
    if (program->signature_only) head = judgment_name_form(r, &head);
    uint32_t family = judgment_family(program, &head);
    if (family == UINT32_MAX) return false;
    uint32_t mode = program->families[family].mode;
    tr_term input, output;
    if (!receipt_named_judgment(r, terms, program, given, mode, &input, &output) ||
        (mode == program->nmodes && !(input = receipt_claim_value(r, program, given, input)))) return false;
    *assumption = (tc_assumption){family, mode, input, output};
    return true;
}

/* The first `count` words of (hypothesis FAMILY MODE GIVEN) or
 * (hypothesis FAMILY MODE GIVEN RETURNED). */
static bool receipt_placed(Reader *r, TcTerms *terms, TcJudgments *program, const Form *entry, uint32_t count,
                           tc_assumption *assumption) {
    uint64_t family, judgment;
    tr_term value[2], written[2];
    if (!form_head(r, entry, "hypothesis") || (count != 4 && count != 5) ||
        !receipt_count(item_of(r, entry, 1), UINT32_MAX, &family) || family >= program->nfamilies ||
        !receipt_count(item_of(r, entry, 2), program->nmodes + program->nlemmas, &judgment) ||
        program->families[family].mode != judgment ||
        !receipt_ports(r, terms, program, (uint32_t)judgment, item_of(r, entry, 3), count == 5 ? item_of(r, entry, 4) : NULL,
                       value, written)) return false;
    *assumption = (tc_assumption){(uint32_t)family, (uint32_t)judgment, value[0], value[1]};
    return true;
}

/* The context that a hypothesis has of its own: in (given (sequent CONTEXT
 * (FAMILY ARGUMENT ...))), unless the program declares a family of this name,
 * or behind the words of (hypothesis FAMILY MODE GIVEN CONTEXT). */
static const Form *receipt_own_context(const Reader *r, const TcJudgments *program, const Form *entry) {
    const Form *given = form_head(r, entry, "given") && entry->count == 2 ? item_of(r, entry, 1) : NULL;
    if (given) return given->count == 3 && form_head(r, given, "sequent") &&
                      judgment_family(program, item_of(r, given, 0)) == UINT32_MAX ? item_of(r, given, 1) : NULL;
    const Form *last = form_head(r, entry, "hypothesis") && entry->count > 4 ? item_of(r, entry, entry->count - 1) : NULL;
    return last && form_head(r, last, "context") ? last : NULL;
}

static bool receipt_note_name(uint32_t name, void *names) { return tc_memo_put(names, (uint64_t)name + 1, 1); }

static bool receipt_assumption(Reader *r, TcTerms *terms, TcJudgments *program, const Form *entry, tc_assumption *assumption);

/* Its context can use the names around it. A name of its own is bound once,
 * before it is used, and stands for nothing outside. */
static bool receipt_given_sequent(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form, const Form *around,
                                  tc_assumption *assumption) {
    if (!r->outside || !r->outside->hypothesis)
        return fail(r, form->line, form->column, "only the lines of a session have a hypothesis that is a sequent");
    if (!form_head(r, around, "context")) return false;
    bool named = form_head(r, form, "given");
    size_t count = 0;
    tc_assumption *entries = calloc(around->count, sizeof(*entries));
    if (!entries) return no_memory(r);
    TcTermMemo used = {0};
    bool ok = true;
    for (uint32_t i = 1; ok && i <= around->count; ++i) {
        const Form *part = i < around->count ? item_of(r, around, i) : form;
        tc_assumption *entry = &entries[count++];
        if (i < around->count && receipt_own_context(r, program, part)) {
            ok = fail(r, part->line, part->column, "a hypothesis of a hypothesis is a judgment and no sequent");
            break;
        }
        ok = i < around->count ? receipt_assumption(r, terms, program, part, entry) :
             named ? receipt_given(r, terms, program, item_of(r, item_of(r, form, 1), 2), entry) :
                     receipt_placed(r, terms, program, form, form->count - 1, entry);
        if (ok && entry->family == JUDGMENT_BINDING && tc_memo_get(&used, (uint64_t)tr_term_index(program->context, entry->input) + 1))
            ok = fail(r, part->line, part->column, "this name is bound or used before");
        if (ok && !(tr_term_visit_names(program->context, entry->input, 0, receipt_note_name, &used) &&
                    tr_term_visit_names(program->context, entry->output, 0, receipt_note_name, &used))) ok = no_memory(r);
    }
    if (ok && count == 1) *assumption = entries[0];
    else if (ok) {
        tr_term closed = judgment_close_sequent(program, terms, entries, count);
        *assumption = (tc_assumption){entries[count - 1].family, JUDGMENT_SEQUENT,
                                      closed ? receipt_claim_value(r, program, form, closed) : TR_NONE,
                                      tr_app(program->context, tr_symbol(program->context, "arguments", 0), NULL)};
        ok = (closed && assumption->output) || no_memory(r);
        ok = ok && assumption->input;
    }
    free(used.slots);
    free(entries);
    return ok;
}

/* An assumption speaks of values. */
static bool receipt_assumption(Reader *r, TcTerms *terms, TcJudgments *program, const Form *entry,
                               tc_assumption *assumption) {
    if (form_head(r, entry, "binding") && entry->count == 3 && program->check_formation) {
        tr_term name = receipt_term(r, program, item_of(r, entry, 1), NULL);
        tr_term sort = receipt_term(r, program, item_of(r, entry, 2), NULL);
        if (sort && judgment_sort_form(r->terms, program->context, false, TR_NONE, &sort) != TC_DECIDED_ADMITTED)
            sort = TR_NONE;
        if (!name || !sort || tr_term_kind(program->context, name) != TR_NAME) return false;
        *assumption = (tc_assumption){JUDGMENT_BINDING, JUDGMENT_BINDING, name, sort};
        return true;
    }
    const Form *own = receipt_own_context(r, program, entry);
    if (own) return receipt_given_sequent(r, terms, program, entry, own, assumption);
    if (form_head(r, entry, "given") && entry->count == 2)
        return receipt_given(r, terms, program, item_of(r, entry, 1), assumption);
    return receipt_placed(r, terms, program, entry, entry->count, assumption);
}

/* The assumptions that a form lists from this place on. The caller frees them. */
static bool receipt_assumptions(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form, uint32_t first,
                                tc_assumption **entries, size_t *count) {
    if (form->count <= first) return true;
    tc_assumption *assumptions = calloc(form->count - first, sizeof(*assumptions));
    if (!assumptions) return no_memory(r);
    *entries = assumptions;
    *count = form->count - first;
    for (uint32_t i = first; i < form->count; ++i)
        if (!receipt_assumption(r, terms, program, item_of(r, form, i), &assumptions[i - first])) return false;
    return true;
}

static bool receipt_context(Reader *r, TcTerms *terms, TcJudgments *program, const Form *context,
                            const tc_assumption **entries, size_t *count) {
    tc_assumption *assumptions = NULL;
    bool ok = form_head(r, context, "context") && receipt_assumptions(r, terms, program, context, 1, &assumptions, count);
    *entries = assumptions;
    return ok;
}

/* Zero is the empty context, another number an earlier entry of the table. */
static bool receipt_context_reference(TcJudgments *program, const Form *form, const tc_context **context) {
    ReceiptContexts *table = program->reading_contexts;
    uint64_t number;
    if (!receipt_count(form, table ? table->count : 0, &number)) return false;
    if (!number) *context = tc_context_of(program->contexts, NULL, NULL, 0);
    else {
        table->entries[number - 1].used = true;
        *context = table->entries[number - 1].value;
    }
    return true;
}

/* The context of a step: a number, or its assumptions. */
static bool receipt_step_context(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form,
                                 const tc_context **context) {
    if (receipt_context_reference(program, form, context)) return true;
    const tc_assumption *entries = NULL;
    size_t count = 0;
    bool ok = receipt_context(r, terms, program, form, &entries, &count);
    if (ok) *context = tc_context_of(program->contexts, NULL, entries, count);
    free((void *)entries);
    return ok;
}

/* (context OUTER ASSUMPTION ...) is the context OUTER with these assumptions
 * behind its own. A name is bound once, and not further inside than where it
 * is used, so an entry binds no name that OUTER mentions. */
static bool receipt_context_entry(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form,
                                  const tc_context **context) {
    const tc_context *outer;
    if (!form_head(r, form, "context") || form->count < 3 ||
        !receipt_context_reference(program, item_of(r, form, 1), &outer)) return false;
    tc_assumption *added = NULL;
    size_t count = 0;
    bool ok = receipt_assumptions(r, terms, program, form, 2, &added, &count);
    for (size_t i = 0; ok && i < count; ++i)
        ok = added[i].family != JUDGMENT_BINDING ||
            !tc_context_mentions(program->contexts, outer, tr_term_index(program->context, added[i].input));
    if (ok) *context = tc_context_of(program->contexts, outer, added, count);
    free(added);
    return ok && (*context)->distinct;
}

/* The entries of a table refer backwards, so all outer contexts are known. */
static bool receipt_context_table(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form,
                                  ReceiptContexts *table) {
    table->entries = calloc(form->count, sizeof(*table->entries));
    if (!table->entries) return no_memory(r);
    for (uint32_t i = 1; i < form->count; ++i) {
        const Form *entry = item_of(r, form, i);
        const tc_context *context;
        if (!receipt_context_entry(r, terms, program, entry, &context))
            return fail(r, entry->line, entry->column, "invalid context or forward reference in derivation");
        table->entries[table->count++].value = context;
    }
    return true;
}

static bool receipt_sequent(Reader *r, TcTerms *terms, TcJudgments *program,
                            const Form *form, tc_call_evidence *node, const tc_context **context) {
    uint64_t mode;
    if (!form_head(r, form, "sequent") || (form->count != 4 && form->count != 5) ||
        !receipt_count(item_of(r, form, 1), program->nmodes + program->nlemmas, &mode)) return false;
    node->judgment = (uint32_t)mode;
    /* The proof of a computation counts the places in its terms as they are
     * written, and an inference can show the parts of a collection. */
    tr_term value[2], written[2];
    if (!receipt_ports(r, terms, program, node->judgment, item_of(r, form, 2),
                       form->count == 5 ? item_of(r, form, 3) : NULL, value, written) ||
        !receipt_step_context(r, terms, program, item_of(r, form, form->count - 1), context)) return false;
    node->input = written[0];
    node->output = written[1];
    program->written |= written[0] != value[0] || written[1] != value[1];
    node->context = (*context)->entries;
    node->ncontext = (*context)->count;
    return true;
}

static bool judgment_parameter_conclusion(Reader *r, TcTerms *terms, TcJudgments *program,
                                          const Form *form, tc_call_evidence *claim) {
    if (form->kind != F_LIST || !form->count) return false;
    if (form_head(r, form, "sequent")) {
        const tc_context *context;
        return receipt_sequent(r, terms, program, form, claim, &context) && !context->count;
    }
    claim->judgment = judgment_call_mode(r, program, form);
    return claim->judgment != UINT32_MAX &&
        receipt_named_judgment(r, terms, program, form, claim->judgment, &claim->input, &claim->output);
}

/* The place of a declared inference. A number behind those is none, also where
 * a line stands. */
static size_t receipt_rule(const Reader *r, uint64_t number) {
    return r->outside && number >= r->outside->inferences ? TC_CALL_ASSUMED - 1 : (size_t)number;
}

/* A term that is the label of a line. All of it is written in place, so that
 * an answer can repeat it. */
static TcTerm receipt_label(Reader *r, const Form *form) {
    Scope scope = {0};
    const TcOutside *outside = r->outside;
    r->outside = NULL;
    TcTerm label = term_of(r, r->terms, form, &scope, false);
    r->outside = outside;
    bool closed = label && !scope.count;
    scope_free(&scope);
    if (label && !closed) fail(r, form->line, form->column, "a label has no variable");
    return closed ? label : 0;
}

/* The values that a step gives for the names of a line, from its third word on. */
static bool receipt_line_values(Reader *r, TcJudgments *program, const Form *site, OutsideLine line, tc_call_evidence *node) {
    node->rule = line.place;
    if (site->count - 2 != line.names)
        return fail(r, site->line, site->column, "a line is cited with a value for each of its names");
    if (line.nouter > UINT32_MAX - line.names) return no_memory(r);
    node->nbindings = line.names + line.nouter;
    if (!node->nbindings) return true;
    node->bindings = calloc(node->nbindings, sizeof(*node->bindings));
    if (!node->bindings) return no_memory(r);
    for (uint32_t i = 0; i < node->nbindings; ++i) {
        tr_term value = i < line.names ? receipt_term(r, program, item_of(r, site, i + 2), NULL) : line.outer[i - line.names];
        if (!value) return false;
        node->bindings[i] = (tc_call_binding){i, value};
    }
    return true;
}

/* (line LABEL VALUE ...), with a value for each name of the line, is the
 * inference of what the line says at these values from its hypotheses. */
static bool receipt_line(Reader *r, TcJudgments *program, const Form *site, tc_call_evidence *node) {
    if (site->count < 2) return false;
    const Form *form = item_of(r, site, 1);
    TcTerm label = receipt_label(r, form);
    if (!label) return false;
    OutsideLine line = r->outside->line(r->outside->data, label);
    if (line.place == SIZE_MAX) return fail(r, form->line, form->column, "no line has this label");
    return receipt_line_values(r, program, site, line, node);
}

/* (hypothesis N VALUE ...) is the same for the entry N of the context of this
 * step, which is a sequent. */
static bool receipt_hypothesis(Reader *r, TcJudgments *program, const Form *site, tc_call_evidence *node) {
    uint64_t entry;
    if (site->count < 2 || !receipt_count(item_of(r, site, 1), node->ncontext, &entry) || !entry) return false;
    const tc_assumption *fact = &node->context[entry - 1];
    if (fact->judgment != JUDGMENT_SEQUENT)
        return fail(r, site->line, site->column, "this entry of the context is no sequent");
    OutsideLine line = r->outside->hypothesis(r->outside->data, fact->input);
    return line.place == SIZE_MAX ? no_memory(r) : receipt_line_values(r, program, site, line, node);
}

static bool receipt_instance(Reader *r, TcJudgments *program, const Form *site, tc_call_evidence *node) {
    uint64_t index;
    if (r->outside && form_head(r, site, "line")) return receipt_line(r, program, site, node);
    if (r->outside && form_head(r, site, "hypothesis")) return receipt_hypothesis(r, program, site, node);
    bool applied = form_head(r, site, "instance");
    if (applied && site->count < 3) return false;
    if (!receipt_count(applied ? item_of(r, site, 1) : site, SIZE_MAX, &index)) return false;
    node->rule = receipt_rule(r, index);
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
        tr_term value = receipt_term(r, program, item_of(r, entry, 1), NULL);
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

/* The names that it opens, its parents, its reads of the store and the members
 * that it takes follow in this order. What there is none of can be left out. */
static bool receipt_inference(Reader *r, TcJudgments *program, const Form *form, tc_call_evidence *node) {
    uint64_t first, fresh;
    if (!receipt_instance(r, program, item_of(r, form, 2), node)) return false;
    uint32_t next = 3;
    const Form *part = next < form->count ? item_of(r, form, next) : NULL;
    if (part && form_head(r, part, "fresh")) {
        if (part->count != 3 || !receipt_count(item_of(r, part, 1), UINT32_MAX, &first) ||
            !receipt_count(item_of(r, part, 2), UINT32_MAX, &fresh)) return false;
        node->first_name = (uint32_t)first;
        node->nfresh = (uint32_t)fresh;
        part = ++next < form->count ? item_of(r, form, next) : NULL;
    }
    if (part && form_head(r, part, "parents")) {
        if (!receipt_parents(r, part, node)) return false;
        part = ++next < form->count ? item_of(r, form, next) : NULL;
    }
    if (part && form_head(r, part, "reads")) {
        node->nreads = part->count - 1;
        if (node->nreads && !(node->reads = calloc(node->nreads, sizeof(*node->reads)))) return no_memory(r);
        for (uint32_t i = 1; i < part->count; ++i) {
            uint64_t cited;
            if (!receipt_count(item_of(r, part, i), UINT64_MAX, &cited)) return false;
            node->reads[i - 1] = cited;
        }
        part = ++next < form->count ? item_of(r, form, next) : NULL;
    }
    if (part && form_head(r, part, "members")) {
        node->nmember_reads = part->count - 1;
        if (node->nmember_reads && !(node->member_reads = calloc(node->nmember_reads, sizeof(*node->member_reads))))
            return no_memory(r);
        for (uint32_t i = 1; i < part->count; ++i) {
            uint64_t position;
            if (!receipt_count(item_of(r, part, i), UINT32_MAX, &position)) return false;
            node->member_reads[i - 1].position = (uint32_t)position;
        }
        ++next;
    }
    return next == form->count;
}

static bool receipt_node(Reader *r, TcTerms *terms, TcJudgments *program,
                          const Form *form, tc_call_evidence *node, const tc_context **context) {
    bool computed = form_head(r, form, "computed") && form->count == 2;
    if (form->kind != F_LIST || (form->count < 3 && !computed) ||
        !receipt_sequent(r, terms, program, item_of(r, form, 1), node, context)) return false;
    if (computed) {
        node->rule = TC_CALL_COMPUTED;
        return true;
    }
    if (form_head(r, form, "inference")) return receipt_inference(r, program, form, node);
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
        node->rule = program->nproof_ports ? (size_t)position : receipt_rule(r, position);
        node->produced = claim ? tr_code(program->context, claim) : TR_NONE;
        return node->produced != TR_NONE;
    }
    return false;
}

static bool receipt_derivation(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form,
                               tc_call_evidence **nodes, const tc_context ***contexts, size_t *count) {
    if (!form_head(r, form, "derivation") || form->count < 2)
        return fail(r, form->line, form->column, "expected a rooted derivation");
    const Form *first = item_of(r, form, 1), *around = NULL;
    bool shared = form_head(r, first, "terms");
    uint32_t start = shared ? 2 : 1;
    if (start < form->count && form_head(r, item_of(r, form, start), "contexts")) around = item_of(r, form, start++);
    if (form->count <= start) return fail(r, form->line, form->column, "a derivation needs a root");
    *nodes = calloc(form->count - start, sizeof(**nodes));
    if (!*nodes) return no_memory(r);
    *count = form->count - start;
    *contexts = calloc(*count, sizeof(**contexts));
    if (!*contexts) return no_memory(r);
    ReceiptTable table = {0};
    if (shared) {
        if (!receipt_terms(r, program->context, first, &table)) return false;
        program->reading_terms = &table;
    }
    ReceiptContexts scopes = {0};
    bool valid = true;
    if (around) {
        program->reading_contexts = &scopes;
        valid = receipt_context_table(r, terms, program, around, &scopes);
    }
    for (uint32_t i = start; valid && i < form->count; ++i) {
        const Form *node = item_of(r, form, i);
        if (!receipt_node(r, terms, program, node, &(*nodes)[i - start], &(*contexts)[i - start]))
            valid = fail(r, node->line, node->column, "invalid derivation node");
    }
    program->reading_terms = NULL;
    program->reading_contexts = NULL;
    if (nodes == &program->receipt) program->shared_receipt = shared;
    for (uint32_t i = 0; valid && i < scopes.count; ++i)
        if (!scopes.entries[i].used) valid = fail(r, around->line, around->column, "unused context in derivation");
    free(scopes.entries);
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
    bool ok = lemma->name ? receipt_context(r, terms, program, context, &lemma->context, &lemma->ncontext) : no_memory(r);
    tc_call_evidence claim = {0};
    if (ok && parameter) ok = judgment_parameter_conclusion(r, terms, program, item_of(r, form, 4), &claim);
    if (ok && (!parameter || form->count == 6))
        ok = receipt_derivation(r, terms, program, item_of(r, form, parameter ? 5 : 3), &lemma->body,
                                &lemma->body_contexts, &lemma->count);
    uint32_t mode = (uint32_t)(program->nmodes + program->nlemmas + 1);
    ++program->nlemmas;
    if (!ok) return fail(r, form->line, form->column, "invalid lemma declaration");
    const tc_call_evidence *root = lemma->body ? &lemma->body[lemma->count - 1] : &claim;
    tr_term stated[] = {root->input, root->output, claim.input, claim.output};
    for (int i = 0; i < (parameter ? 4 : 2); ++i)
        if (!(stated[i] = receipt_claim_value(r, program, form, stated[i]))) return false;
    if (parameter && (root->judgment != claim.judgment || stated[0] != stated[2] || stated[1] != stated[3]))
        return fail(r, form->line, form->column, "the supplied body has a different conclusion");
    if (root->judgment > program->nmodes ||
        (root->judgment < program->nmodes && (program->modes[root->judgment].provider ||
                                              program->modes[root->judgment].command)))
        return fail(r, form->line, form->column, "the lemma needs an ordinary or exact conclusion");
    lemma->conclusion = (JudgmentConclusion){root->judgment, stated[0], stated[1]};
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
    if (pinned && !judgment_full(r, terms, program, item_of(r, observation, 1), open, &program->expected_root, NULL, NULL))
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
    if (!receipt_derivation(r, terms, program, derivation, &program->receipt, &program->receipt_contexts,
                            &program->nreceipt)) return false;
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

/* What the proof engine hears of an operation on the terms of a judgment
 * that did not succeed. Memory that ran out also marks their table. */
static tr_verdict judgment_unread(TcTerms *terms, TcDecision status) {
    if (status == TC_DECIDED_NO_MEMORY) terms->failed = true;
    return status == TC_DECIDED_INTERRUPTED ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
}

/* The value of a term. An atom, a proposed term or a reply can bring the
 * first collection whose instances need another form. */
static tr_verdict judgment_term_value(TcJudgments *program, tr_term *term, uint64_t *remaining) {
    TcTerms *terms = program->value_terms;
    TcTerm given = tr_term_written(program->context, *term), result;
    if (!given) return TR_NO_VERDICT;
    TcDecision status = tc_normalize_value(terms, given, true, &program->value_laws, &result, remaining);
    if (status == TC_DECIDED_ADMITTED && !program->open_collections && tc_has_binding(terms, result)) {
        status = tc_open_collection(terms, &program->value_laws, result, true, remaining);
        if (status == TC_DECIDED_ADMITTED) program->open_collections = true;
        if (status == TC_DECIDED_DECLINED) status = TC_DECIDED_ADMITTED;
    }
    if (status != TC_DECIDED_ADMITTED) return judgment_unread(terms, status);
    if (given != result) *term = tr_term_of(program->context, result);
    return *term ? TR_ADMITTED : TR_NO_VERDICT;
}

/* The copies that a handle of the store has left are the occurrences from
 * `first` on. In a set the first handle that has an atom has its occurrence,
 * and `again` leads to the next handle, from one, that repeats it. */
typedef struct {
    tr_occ first;
    uint64_t copies;
    size_t again, repeats;   /* the first handle, from one, for one that repeats it */
} JudgmentPlace;

typedef struct {
    tr_state *frame;
    JudgmentPlace *places; /* by handle */
    size_t count, capacity;
    tr_occ last;
    uint64_t revision, collections;
    TcTermMemo displays;
    /* A set has an atom once, whatever forms it is written in: the occurrence of each. */
    TcTermMemo first;
} JudgmentEntry;

/* A prefix of the canonical entry order that was actually inspected.
 * Each run of equal rigid heads can be skipped as a unit. Other terms
 * have no head certificate, and a handle without copies belongs to the run
 * before it. The prefix never reads ahead of demand. */
typedef struct {
    tr_occ before;   /* its first copy has the next number */
    uint64_t end;    /* the copies up to this handle */
    tr_term label, stored;
    uint32_t head;
    size_t first, past;
} JudgmentPosting;

typedef struct {
    const TcJudgmentStore *host;
    TcProgram *store;
    TcJudgments *program;
    tr_ctx *context;
    TcTerms *terms;
    uint64_t revision, collections;
    TcTermMemo displays;
    JudgmentPosting *postings;
    size_t seen, capacity;
    bool unindexed, set;
    TcTermMemo first;   /* of a set: the first place of each atom, counted from 1 */
} JudgmentReadView;

typedef struct {
    JudgmentReadView *view;
    size_t position;
    uint64_t remaining;
    tr_occ ordinal;
    tr_term label, stored;   /* the value of the atom, and the atom as it is stored */
} JudgmentOccurrenceCursor;

/* A reader has read the first `count` handles of a store at the revision
 * `then`. It follows the changes up to the revision `now`: `take` removes one
 * copy of a handle from what it has read, and all else stays. False when it
 * has to read every handle again, as always when the store does not promise
 * repeatable imports or its atoms have no numbers of their own. The caller has taken `now` before this call and compares
 * it with the store's revision when it has read the rest, so that a change in
 * between is seen. */
static bool judgment_follow(const TcJudgmentStore *host, uint64_t then, uint64_t now, size_t count,
                            bool (*take)(void *reader, TcOccurrence handle), void *reader) {
    if (!host->revision || !host->stable_imports) return false;
    while (then != now) {
        TcStoreChange change;
        if (!host->number || !host->change || !host->change(host->ops.store, then, &change) || change.revision == then) return false;
        for (size_t i = 0; i < change.ntaken; ++i)
            if (change.taken[i] < count && !take(reader, change.taken[i])) return false;
        then = change.revision;
    }
    return true;
}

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
    JudgmentOccurrenceCursor *cursor = judgment_room(view->terms, 1, sizeof(*cursor));
    if (!cursor) return TR_NO_VERDICT;
    cursor->view = view;
    *out = cursor;
    return TR_ADMITTED;
}

static void judgment_note_posting(JudgmentOccurrenceCursor *cursor, size_t position) {
    JudgmentReadView *view = cursor->view;
    if (!view->host->stable_imports || view->unindexed || position != view->seen) return;
    uint64_t end = position ? view->postings[position - 1].end : 0;
    if (cursor->remaining >= UINT64_MAX - end) { view->unindexed = true; return; }
    JudgmentPosting *entries = judgment_grow(view->postings, position, &view->capacity, sizeof(*entries));
    if (!entries) { view->unindexed = true; return; }
    view->postings = entries;
    tr_term label = cursor->label;
    uint32_t head = cursor->remaining || !position ? tc_rigid_stored_head(view->context, label)
                                                   : entries[position - 1].head;
    size_t first = position;
    if (position && head != UINT32_MAX && entries[position - 1].head == head)
        first = entries[position - 1].first;
    entries[position] = (JudgmentPosting){cursor->ordinal, end + cursor->remaining, label, cursor->stored, head, first,
                                          position + 1};
    entries[first].past = ++view->seen;
}

/* The copies at the places before this one. */
static uint64_t judgment_copies_before(const JudgmentPosting *postings, size_t position) {
    return position ? postings[position - 1].end : 0;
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
    uint64_t before = judgment_copies_before(entries, cursor->position), count = entries[past - 1].end - before;
    if (count > limit) {
        /* Find the last fully paid position. A cut in a group of copies
         * leaves its remaining copies to the ordinary cursor. */
        size_t lo = cursor->position, hi = past;
        while (lo < hi) {
            size_t mid = lo + (hi - lo) / 2;
            if (entries[mid].end - before <= limit) lo = mid + 1;
            else hi = mid;
        }
        past = lo;
        if (past == cursor->position) return 0;
        count = entries[past - 1].end - before;
    }
    cursor->position = past;
    cursor->ordinal = entries[past - 1].before + (entries[past - 1].end - judgment_copies_before(entries, past - 1));
    return (size_t)count;
}

/* Whether a place of a view, from one, still has its atom. */
static bool judgment_view_has(const JudgmentReadView *view, size_t place) {
    const JudgmentPosting *postings = view->postings;
    return place && (place > view->seen || postings[place - 1].end > judgment_copies_before(postings, place - 1));
}

/* Pass over a place of a set whose atom has an earlier place. Its number is not given to another. */
static void judgment_skip_again(JudgmentOccurrenceCursor *cursor, size_t position) {
    if (!cursor->view->set || tc_memo_get(&cursor->view->first, cursor->label) == position + 1) return;
    cursor->ordinal += cursor->remaining;
    cursor->remaining = 0;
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
            const JudgmentPosting *posting = &view->postings[position];
            cursor->label = posting->label;
            cursor->stored = posting->stored;
            cursor->ordinal = posting->before;
            cursor->remaining = posting->end - judgment_copies_before(view->postings, position);
            judgment_skip_again(cursor, position);
            continue;
        }
        cursor->remaining = 1;
        if (host->ops.copies) {
            cursor->remaining = host->ops.copies(host->ops.store, position);
            if (!judgment_view_current(view)) return TR_NO_VERDICT;
        }
        if (!cursor->remaining) {
            cursor->label = TR_NONE;
            judgment_note_posting(cursor, position);
            continue;
        }
        if (host->number) {
            cursor->ordinal = host->number(host->ops.store, position) - 1;
            if (!judgment_view_current(view)) return TR_NO_VERDICT;
        }
        TcTerm atom;
        TcStoreStatus status = host->ops.import(host->ops.store, NULL, view->terms, position, &atom);
        if (status == TC_STORE_NO_MEMORY) view->terms->failed = true;
        if (status != TC_STORE_READY)
            return status == TC_STORE_INTERRUPTED ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
        if (!judgment_view_current(view)) return TR_NO_VERDICT;
        cursor->label = cursor->stored = tr_term_of(view->context, atom);
        uint32_t names = 0;
        uint64_t remaining = UINT64_MAX;
        if (!cursor->label || !tr_term_closed_scope(view->context, cursor->label, &names) || names ||
            (view->program->value_terms && judgment_term_value(view->program, &cursor->label, &remaining) != TR_ADMITTED))
            return TR_NO_VERDICT;
        judgment_note_posting(cursor, position);
        if (view->set && !judgment_view_has(view, tc_memo_get(&view->first, cursor->label)) &&
            (position >= UINT32_MAX || !tc_memo_put(&view->first, cursor->label, (TcTerm)(position + 1)))) {
            view->terms->failed = true;
            return TR_NO_VERDICT;
        }
        judgment_skip_again(cursor, position);
    }
    if (cursor->ordinal >= UINT64_MAX - 1) return TR_NO_VERDICT;
    --cursor->remaining;
    *occurrence = ++cursor->ordinal;
    *label = cursor->label;
    if (view->terms->spelling && !tc_memo_get(&view->displays, *occurrence) &&
        !tc_memo_put(&view->displays, *occurrence, cursor->stored)) view->terms->failed = true;
    return TR_ADMITTED;
}

static void judgment_entry_free(JudgmentEntry *entry) {
    if (entry->frame) tr_state_free(entry->frame);
    free(entry->places);
    free(entry->displays.slots);
    free(entry->first.slots);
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

/* What one step of a derivation asks of the steps around it: sorts for the
 * names that it shares with them, and checks that need the sort of such a
 * name. One name has one sort in a whole derivation exactly when it has one
 * in each part and the parts agree on the names that they share. So each part
 * is checked once, and a step that cites it compares sorts. A name that a
 * part opened and does not show can have another sort elsewhere. */
typedef struct {
    TcInferredScope names;     /* without those that the context binds */
    const tc_context *context;
    TcTerm *waiting;           /* `(0 JUDGMENT INPUT OUTPUT)`, `(1 RULE VALUE ...)` */
    size_t nwaiting, waiting_cap;
    bool whole;                /* each part is checked or waits */
    TcTerm *parts;             /* of the number that is being made */
    size_t nparts, part_cap;
} JudgmentAsking;

typedef struct {
    const tc_call_rule *rules;
    size_t count, first_owned_goals;
    tc_call_rule *owned_rules;
    JudgmentSource *sources;
    uint32_t *calls;
    TcInferenceIndex *index; /* of these inferences, for all questions over them */
    TcTermRoom *room;        /* for the terms that a question makes, see TcInputViews */
    uint64_t edition;        /* see TcInputViews: one more when more terms are formed. Zero: questions keep nothing */
    tr_verdict declarations;
    TcJudgments *program;
    JudgmentProof formation;
    TcTermSupply *proposals;
    struct FiniteSignature *finite;
    TcTerm question;
    const JudgmentEntry *set;   /* the store, if it is a set and commands change it */
    const bool *instances_at;   /* the steps of a derivation that have to hold at all values of their names, if some do */
    JudgmentAsking asking;
    tc_call_evidence *checked;
} JudgmentSites;

static void judgment_asking_free(JudgmentAsking *asking) {
    free(asking->names.entry);
    free(asking->waiting);
    free(asking->parts);
}

static tr_verdict judgment_value_of(void *data, tr_term *term, size_t *work) {
    uint64_t remaining = *work;
    tr_verdict status = judgment_term_value(((JudgmentSites *)data)->program, term, &remaining);
    *work = remaining;
    return status;
}

static tr_verdict judgment_grouped(void *data, tr_term pattern, bool *whole, size_t *work) {
    TcJudgments *program = ((JudgmentSites *)data)->program;
    TcTerms *terms = program->value_terms;
    TcTerm written = tr_pattern_written(program->context, pattern);
    if (!written) return TR_NO_VERDICT;
    uint64_t remaining = *work;
    TcDecision status = tc_open_collection(terms, &program->value_laws, written, false, &remaining);
    *work = remaining;
    if (status == TC_DECIDED_DECLINED) return TR_REFUSED;
    if (status != TC_DECIDED_ADMITTED) return judgment_unread(terms, status);
    *whole = tc_collection_has_form(terms, &program->value_laws, written);
    return TR_ADMITTED;
}

static tr_verdict judgment_alone(void *data, const char *name, tr_term value, uint32_t *members) {
    TcJudgments *program = ((JudgmentSites *)data)->program;
    TcTerm head = tc_symbol(program->value_terms, name, strlen(name));
    TcTerm written = tr_term_written(program->context, value);
    if (!head || !written) return TR_NO_VERDICT;
    const TcCollectionLaw *law = tc_collection_law(program->value_laws.collection, program->value_laws.collections, head);
    if (!law || (written != law->unit && !law->flatten)) return TR_REFUSED;
    *members = written != law->unit;
    return TR_ADMITTED;
}

static tr_verdict judgment_sorts(void *data, bool question, tr_term pattern, tr_term *value) {
    const JudgmentSites *sites = data;
    TcTerms *terms = sites->formation.terms;
    TcDecision status = judgment_sort_form(terms, sites->program->context, question, pattern, value);
    if (status == TC_DECIDED_ADMITTED) return TR_ADMITTED;
    return status == TC_DECIDED_DECLINED ? TR_REFUSED : judgment_unread(terms, status);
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
        matches = judgment_room(terms, 1, sizeof(*matches));
        if (!matches) return TR_NO_VERDICT;
        *cursor = matches;
        matches->search.by_value = true;
        matches->pattern = tr_pattern_written(program->context, pattern);
        matches->subject = tr_value_written(program->context, input);
        if (!matches->pattern || !matches->subject) return TR_NO_VERDICT;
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

/* The occurrence of an atom in a store that is a set, or 0. */
static tr_occ judgment_member(const JudgmentEntry *entry, tr_term atom) {
    tr_occ at = tc_memo_get(&entry->first, atom);
    tr_term found;
    return at && tr_present(entry->frame, at, &found) && found == atom ? at : 0;
}

static tr_occ judgment_held(void *data, tr_term atom) {
    return judgment_member(((const JudgmentSites *)data)->set, atom);
}

/* Room for the notes about so many atoms that a command is going to add to a set. False without memory. */
static bool judgment_expect_made(JudgmentEntry *entry, size_t count) {
    TcTermMemo *notes = &entry->first, larger = {.capacity = notes->capacity ? notes->capacity : 16};
    while (larger.capacity - larger.capacity / 8 <= notes->used + count) larger.capacity *= 2;
    if (larger.capacity == notes->capacity) return true;
    larger.slots = tc_memory_zero(larger.capacity, sizeof *larger.slots);
    if (!larger.slots) return false;
    for (size_t i = 0; i < notes->capacity; ++i)
        if (notes->slots[i].value) tc_memo_put(&larger, notes->slots[i].key, notes->slots[i].value);
    free(notes->slots);
    *notes = larger;
    return true;
}

/* What a command has added to a set is found by its value from now on. */
static void judgment_note_made(JudgmentEntry *entry, TcTerms *terms, const tc_call_commit *commit) {
    for (size_t i = 0; i < commit->nmade; ++i) {
        tr_term atom;
        if (tr_present(entry->frame, commit->made[i], &atom) &&
            (commit->made[i] > UINT32_MAX || !tc_memo_put(&entry->first, atom, (TcTerm)commit->made[i])))
            terms->failed = true;
    }
}

/* The last place whose occurrences begin at this one or before. */
static const JudgmentPlace *judgment_place(const JudgmentEntry *entry, tr_occ occurrence) {
    size_t lo = 0, hi = entry->count;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        if (entry->places[mid].first <= occurrence) lo = mid + 1;
        else hi = mid;
    }
    return lo ? &entry->places[lo - 1] : NULL;
}

/* The handle that has an occurrence, from one, or 0. */
static size_t judgment_handle_of(const JudgmentEntry *entry, tr_occ occurrence) {
    const JudgmentPlace *place = judgment_place(entry, occurrence);
    return place && occurrence - place->first < place->copies ? (size_t)(place - entry->places) + 1 : 0;
}

/* The first place that a set has an atom at stands for all of them in a
 * derivation, which can cite each. */
static void judgment_cite_first(const JudgmentEntry *entry, tc_call_evidence *nodes, size_t count) {
    for (size_t i = 0; i < count; ++i)
        for (size_t j = 0; j < nodes[i].nreads; ++j) {
            const JudgmentPlace *place = judgment_place(entry, nodes[i].reads[j]);
            if (place && place->repeats && place->first == nodes[i].reads[j])
                nodes[i].reads[j] = entry->places[place->repeats - 1].first;
        }
}

/* Whether an earlier handle of a set has this atom. It then leads to this handle, and they leave the store together. */
static bool judgment_repeats(JudgmentEntry *entry, TcTerms *terms, tr_term atom, size_t handle) {
    tr_occ held = judgment_member(entry, atom);
    size_t first = held ? judgment_handle_of(entry, held) : 0;
    if (first) {
        entry->places[handle].repeats = first;
        entry->places[handle].again = entry->places[first - 1].again;
        entry->places[first - 1].again = handle + 1;
    } else if (entry->last >= UINT32_MAX || !tc_memo_put(&entry->first, atom, (TcTerm)(entry->last + 1)))
        terms->failed = true;
    return first != 0;
}

/* The next number stands for this place alone, which has no occurrence of its own. */
static bool judgment_use_up(JudgmentEntry *entry, tr_term atom) {
    tr_make make = {.label = atom, .id = ++entry->last};
    tr_use use = {.pattern = atom, .occ = make.id};
    tr_firing there = {.makes = &make, .nmakes = 1}, gone = {.takes = &use, .ntakes = 1};
    return tr_fire(entry->frame, &there, NULL) == TR_ADMITTED && tr_fire(entry->frame, &gone, NULL) == TR_ADMITTED;
}

static bool judgment_entry_take(void *reader, TcOccurrence handle) {
    JudgmentEntry *entry = reader;
    JudgmentPlace *place = &entry->places[handle];
    if (place->repeats) return true;
    if (!place->copies) return false;
    tr_use use = {.occ = place->first + --place->copies};
    tr_firing take = {.takes = &use, .ntakes = 1};
    return tr_present(entry->frame, use.occ, &use.pattern) && tr_fire(entry->frame, &take, NULL) == TR_ADMITTED;
}

/* The state that a command starts from: an occurrence for each copy of each
 * atom of the store, made in the order of the handles. It is kept for the
 * next command, which follows the changes since then and reads what they put.
 * As a set for questions and commands; a derivation may cite every place. */
static bool judgment_read_entry(TcJudgments *program, TcProgram *store, const TcJudgmentStore *host, bool set,
                                JudgmentEntry *entry) {
    TcTerms *terms = tc_program_terms(store);
    size_t count;
    const TcTerm *atoms = tc_program_atoms(store, &count);
    uint64_t revision = host && host->revision ? host->revision(host->ops.store) : 0;
    if (!entry->frame || !host || entry->collections != terms->collections ||
        !judgment_follow(host, entry->revision, revision, entry->count, judgment_entry_take, entry)) {
        judgment_entry_free(entry);
        entry->frame = tr_state_new(program->context);
        if (!entry->frame) return false;
        tr_state_set_born_ledger(entry->frame, true);
        entry->collections = terms->collections;
    }
    entry->revision = revision;
    if (host) count = host->size(host->ops.store);
    while (entry->count < count) {
        size_t handle = entry->count;
        JudgmentPlace *places = judgment_grow(entry->places, handle, &entry->capacity, sizeof(*places));
        if (!places) { terms->failed = true; return false; }
        entry->places = places;
        JudgmentPlace *place = &places[entry->count++];
        *place = (JudgmentPlace){.first = entry->last + 1};
        uint64_t copies = host && host->ops.copies ? host->ops.copies(host->ops.store, handle) : 1;
        if (!copies) continue;
        if (host && host->number) entry->last = (place->first = host->number(host->ops.store, handle)) - 1;
        TcTerm atom;
        if (!host) atom = atoms[handle];
        else {
            TcStoreStatus read = host->ops.import(host->ops.store, NULL, terms, handle, &atom);
            if (read == TC_STORE_NO_MEMORY) terms->failed = true;
            if (read != TC_STORE_READY) return false;
        }
        tr_term label = tr_term_of(program->context, atom), stored = label;
        uint32_t names = 0;
        uint64_t remaining = UINT64_MAX;
        if (!label || !tr_term_closed_scope(program->context, label, &names) || names) return false;
        if (program->value_terms && judgment_term_value(program, &label, &remaining) != TR_ADMITTED) return false;
        bool repeated = set && judgment_repeats(entry, terms, label, handle);
        if (terms->failed || (repeated && !judgment_use_up(entry, label))) return false;
        if (repeated) continue;
        for (; place->copies < copies; ++place->copies) {
            tr_make make = {.label = label, .id = ++entry->last};
            tr_firing input = {.makes = &make, .nmakes = 1};
            if (tr_fire(entry->frame, &input, NULL) != TR_ADMITTED) return false;
            if (terms->spelling && !tc_memo_put(&entry->displays, make.id, stored)) terms->failed = true;
        }
    }
    return !host || !host->revision || host->revision(host->ops.store) == entry->revision;
}

/* Of a store that cannot be read whole nothing is kept: an atom that is not in the state would be taken to be absent. */
static bool judgment_entry(TcJudgments *program, TcProgram *store, const TcJudgmentStore *host, bool set,
                            JudgmentEntry *entry) {
    if (judgment_read_entry(program, store, host, set, entry)) return true;
    judgment_entry_free(entry);
    return false;
}

/* The store as the commands of this run have left it. */
static bool judgment_state(TcJudgments *program, TcProgram *store, const TcJudgmentStore *host, bool set,
                            JudgmentEntry *entry) {
    return (!host && entry->frame) || judgment_entry(program, store, host, set, entry);
}

/* The parts of a term that is being written, and the next of them. The first field
 * of a tuple is in parentheses if it would otherwise be read as the head:
 * "((a) b)". A literal keeps "(@tuple true b)", since "(true)" is a tuple of
 * its own. */
typedef struct { tr_term term; uint32_t next; bool marked, enclosed; } OpenParts;

/* Writes a term, or of one with parts what stands before them: true for that one. */
static bool judgment_print_head(FILE *out, const tr_ctx *context, tr_term t, OpenParts *parts) {
    *parts = (OpenParts){.term = t, .marked = true};
    switch (tr_term_kind(context, t)) {
    case TR_CODE: fprintf(out, "%" PRId64, tr_term_code(context, t)); return false;
    case TR_BIGNAT: {
        size_t length = 0;
        const char *digits = tr_term_bignum(context, t, &length);
        fwrite(digits, 1, length, out);
        return false;
    }
    case TR_NAME: fprintf(out, "@%" PRIu32, tr_term_index(context, t)); return false;
    case TR_VAR: fprintf(out, "?%" PRIu32, tr_term_index(context, t)); return false;
    case TR_LOCAL: fprintf(out, "$%" PRIu32, tr_term_index(context, t)); return false;
    case TR_FRESH: fprintf(out, "#%" PRIu32, tr_term_index(context, t)); return false;
    case TR_BVAR: fprintf(out, "^%" PRIu64, tr_bvar_index(context, t)); return false;
    case TR_STRING: {
        size_t length = 0;
        const char *text = tr_term_string(context, t, &length);
        fputc('"', out);
        for (size_t i = 0; i < length; ++i) {
            if (text[i] == '"' || text[i] == '\\') fputc('\\', out);
            fputc(text[i], out);
        }
        fputc('"', out);
        return false;
    }
    case TR_LAM:
        fputs("(lam", out);
        return true;
    case TR_APP: break;
    }
    const TcTerms *terms = tr_ctx_table(context);
    if (tc_is_number(terms, t)) {
        tc_digits_print(terms, t, out);
        return false;
    }
    const char *head = tr_symbol_name(context, tr_term_symbol(context, t));
    uint32_t count = tr_term_arity(context, t);
    bool tuple = !strcmp(head, TR_TUPLE);
    if (!count && !tuple) { fputs(head, out); return false; }
    if (tuple) {
        tr_term first = count ? tr_term_arg(context, t, 0) : TR_NONE;
        tr_kind kind = count ? tr_term_kind(context, first) : TR_STRING;
        bool symbol = kind == TR_APP && !tc_is_number(terms, first) && !tr_term_arity(context, first) &&
            strcmp(tr_symbol_name(context, tr_term_symbol(context, first)), TR_TUPLE);
        parts->marked = symbol && tc_literal_class(terms, first);
        parts->enclosed = !parts->marked && (symbol || kind == TR_VAR || kind == TR_LOCAL);
    }
    fputc('(', out);
    if (parts->marked) fputs(head, out);
    return true;
}

static uint32_t judgment_parts(const tr_ctx *context, tr_term t) {
    return tr_term_kind(context, t) == TR_LAM ? 1 : tr_term_arity(context, t);
}

/* How many parts are written with the term itself: one, and of a number also
 * its digits. These are terms only where somebody asks for them. */
static uint64_t judgment_parts_at_once(const tr_ctx *context, tr_term t) {
    const TcTerms *terms = tr_ctx_table(context);
    size_t digits = 0;
    if (tc_is_number(terms, t)) (void)tc_digits_count(terms, t, &digits);
    return 1 + (uint64_t)digits;
}

/* The plain text of a term: unknowns, names and bound indices by number. A
 * part that occurs often is written each time. False when the term has more
 * parts than these. Makes no term, so what is written is whole also where the
 * table has no room. Without memory for the parts around a place, a call for
 * each level. */
static bool judgment_print_within(FILE *out, const tr_ctx *context, tr_term t, uint64_t *parts) {
    OpenParts *open = NULL, around;
    size_t depth = 0, capacity = 0;
    bool within = true, enclosed = false;
    for (;;) {
        uint64_t here = judgment_parts_at_once(context, t);
        within = *parts >= here;
        if (!within) break;
        *parts -= here;
        if (judgment_print_head(out, context, t, &around)) {
            OpenParts *grown = judgment_grow(open, depth, &capacity, sizeof *open);
            if (grown) (open = grown)[depth++] = around;
            else {
                for (uint32_t i = 0; within && i < judgment_parts(context, t); ++i) {
                    bool alone = !i && around.enclosed;
                    if (i || around.marked) fputc(' ', out);
                    if (alone) fputc('(', out);
                    within = judgment_print_within(out, context, tr_term_arg(context, t, i), parts);
                    if (within && alone) fputc(')', out);
                }
                if (!within) break;
                fputc(')', out);
            }
        }
        if (enclosed) fputc(')', out);
        while (depth && open[depth - 1].next == judgment_parts(context, open[depth - 1].term)) {
            fputc(')', out);
            --depth;
        }
        if (!depth) break;
        OpenParts *inner = &open[depth - 1];
        if (inner->next || inner->marked) fputc(' ', out);
        enclosed = !inner->next && inner->enclosed;
        if (enclosed) fputc('(', out);
        t = tr_term_arg(context, inner->term, inner->next++);
    }
    free(open);
    return within;
}

static void judgment_print_term(FILE *out, const tr_ctx *context, tr_term t) {
    uint64_t parts = UINT64_MAX;
    judgment_print_within(out, context, t, &parts);
}

#include "tcalc_judgment_names.inc"

static tc_admission_status judgment_commit(TcJudgments *program, TcTerms *terms, const TcJudgmentStore *host,
                                            const JudgmentEntry *entry, tc_admission_view proposal) {
    const tr_firing *firing = &proposal.firing;
    TcOccurrence *taken = NULL;
    size_t ntaken = 0, capacity = 0;
    TcTerm *made = judgment_room(terms, firing->nmakes, sizeof(*made));
    bool ok = made != NULL;
    for (size_t i = 0; ok && i < firing->ntakes; ++i) {
        size_t at = judgment_handle_of(entry, firing->takes[i].occ);
        ok = at != 0;
        /* an atom of a set goes from all the places that have it */
        for (; ok && at; at = entry->places[at - 1].again) {
            TcOccurrence *places = judgment_grow(taken, ntaken, &capacity, sizeof(*places));
            ok = places != NULL;
            if (!ok) { terms->failed = true; break; }
            taken = places;
            taken[ntaken++] = at - 1;
        }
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
            TcCommitStatus written = host->ops.commit(host->ops.store, terms, taken, ntaken, made, firing->nmakes);
            if (written == TC_COMMIT_DONE) status = TC_ADMISSION_PUBLISHED;
            else if (written == TC_COMMIT_REFUSED) status = TC_ADMISSION_REFUSED;
            else if (written == TC_COMMIT_INTERRUPTED) status = TC_ADMISSION_EXHAUSTED;
            else if (written == TC_COMMIT_NO_MEMORY) terms->failed = true;
        }
    }
    free(taken);
    free(made);
    return status;
}

/* The atoms of a command that was published. A set can have had some of them before. */
static void judgment_print_published(TcJudgments *program, TcTerms *terms, const tc_call_report *report,
                                     const TcDerivationScopes *scopes, TcSpelling input_names, FILE *out) {
    tr_term atoms = report->evidence[report->answers[0] - 1].output;
    TcSpelling names = judgment_answer_names(terms, program, report, scopes, 0, input_names);
    if (terms->failed) return;
    for (uint32_t i = 0; i < tr_term_arity(program->context, atoms); ++i) {
        fputs("(published ", out);
        judgment_print_value(terms, program, tr_term_arg(program->context, atoms, i),
                             tc_spell_child(terms, names, i + 1), out);
        fputs(")\n", out);
    }
}

/* What the proof engine hears of a check on the terms of a judgment. No
 * verdict says that a sort is not known yet, or that memory ran out, which
 * also marks their table. */
static tr_verdict judgment_formed(TcTerms *terms, TcDecision status, uint64_t remaining) {
    if (status == TC_DECIDED_ADMITTED) return TR_ADMITTED;
    if (status == TC_DECIDED_DECLINED) return TR_REFUSED;
    if (status == TC_DECIDED_INTERRUPTED && !remaining) return TR_BUDGET_EXHAUSTED;
    if (status == TC_DECIDED_NO_MEMORY) terms->failed = true;
    return TR_NO_VERDICT;
}

static tr_verdict judgment_fixed_ports(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                       tr_term tuple, TcTerm sorts, uint32_t first, uint32_t count,
                                       TcInferredScope *names, uint64_t *remaining) {
    if (!sorts || !count) return TR_ADMITTED;
    TcTerm arguments = tr_value_written(program->context, tuple);
    if (!arguments) return TR_NO_VERDICT;
    if (tc_length(terms, arguments) != (uint64_t)count + 1) return TR_REFUSED;
    for (uint32_t i = 0; i < count; ++i) {
        TcDecision status = tc_infer_formation(terms, formation, tc_item(terms, arguments, i + 1),
                                               tc_item(terms, sorts, first + i + 1), names, remaining);
        if (status != TC_DECIDED_ADMITTED) return judgment_formed(terms, status, *remaining);
    }
    return TR_ADMITTED;
}

static tr_verdict judgment_formation(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                     const JudgmentMode *mode, tr_term input, tr_term output, TcInferredScope *names,
                                     uint64_t *remaining) {
    if (!mode->telescope) {
        tr_verdict result = judgment_fixed_ports(program, terms, formation, input,
                                                 mode->sorts, 0, mode->inputs, names, remaining);
        return result == TR_ADMITTED && output ? judgment_fixed_ports(program, terms, formation, output,
                                                mode->sorts, mode->inputs, mode->outputs, names, remaining) : result;
    }
    TcTerm given = mode->inputs ? tr_value_written(program->context, input) : 0;
    TcTerm returned = output && mode->outputs ? tr_value_written(program->context, output) : 0;
    if ((mode->inputs && !given) || (output && mode->outputs && !returned)) return TR_NO_VERDICT;
    if ((given && tc_length(terms, given) != (uint64_t)mode->inputs + 1) ||
        (returned && tc_length(terms, returned) != (uint64_t)mode->outputs + 1)) return TR_REFUSED;
    uint32_t count = mode->inputs + mode->outputs;
    TcTerm small[16];
    TcTerm *arguments = count <= 16 ? small : judgment_room(terms, count, sizeof(*arguments));
    if (!arguments) return TR_NO_VERDICT;
    for (uint32_t i = 0; i < count; ++i) {
        uint32_t position = judgment_port_position(terms, mode, i);
        arguments[i] = position < mode->inputs ? tc_item(terms, given, position + 1) :
            returned ? tc_item(terms, returned, position - mode->inputs + 1) : 0;
    }
    TcDecision status = tc_telescope_formed(terms, formation, mode->telescope, arguments, count, names, remaining);
    if (arguments != small) free(arguments);
    return judgment_formed(terms, status, *remaining);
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
    if (d->goal.avoiding)
        return fail(r, claim->line, claim->column, "avoiding applies to contextual paths, not judgment trees");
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
        if (!receipt_derivation(r, terms, js, tree, &js->receipt, &js->receipt_contexts, &js->nreceipt)) return false;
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
    TcGoal goal;               /* whose end is asked for */
    bool from_right;           /* listing the left ends of an equality */
    uint64_t allowance, spent; /* for one turn, and in the present one */
    TcTerm result_sort;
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
        (goal->step || goal->sort == goal->target_sort);
}

/* The known end seeds the search. Only equality can run in either direction. */
static bool judgment_goal_with_open_end(TcTerms *terms, tr_ctx *context, tr_term input, TcGoal *goal,
                                        bool *from_right) {
    tr_term ports[4];
    uint32_t names;
    if (!judgment_has_ports(context, input, "arguments", 4)) return false;
    for (uint32_t i = 0; i < 4; ++i) ports[i] = tr_term_arg(context, input, i);
    bool reverse = tr_term_closed_scope(context, ports[3], &names);
    if (reverse) {
        if (tr_term_closed_scope(context, ports[1], &names) || ports[2] != tr_const(context, "=")) return false;
        ports[1] = ports[3];
    } else ports[3] = ports[1];
    tr_term closed = tr_app(context, tr_term_symbol(context, input), ports);
    TcTerm arguments = closed && tr_term_closed_scope(context, closed, &names) ? tr_operand_written(context, closed) : 0;
    if (!arguments || !judgment_exact_goal(terms, arguments, goal)) return false;
    *from_right = reverse;
    goal->target = 0;
    return true;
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
                     .step = mode->observation == JUDGMENT_STEPS || mode->observation == JUDGMENT_PATHS,
                     .path = mode->observation == JUDGMENT_PATHS};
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
                                   &goal->sort, &type, remaining);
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
    bool goes_on = tc_producer_goes_on(request->table);
    if (!goes_on) cursor->spent = 0;
    uint64_t limit = cursor->allowance - cursor->spent;
    if (limit > *work) limit = *work;
    uint64_t left = limit;
    TcProofAnswer answer = {0};
    const TcJudgments *js = source->declarations;
    bool listing = source->exact && judgment_listing(js, (uint32_t)js->nmodes, request->input);
    if (!cursor->cursor) {
        TcGoal goal;
        if (listing) goal = js->listing;
        else if (source->exact && judgment_goal_with_open_end(terms, context, request->input, &goal,
                                                              &cursor->from_right)) cursor->goal = goal;
        else {
            TcTerm arguments = judgment_requested(source, context, request->input);
            if (!arguments) return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
            answer.status = judgment_source_goal(source, arguments, &goal, &left);
            if (answer.status != TC_DECIDED_ADMITTED) { answer.cut = !left; goto settle; }
            if (!source->exact) cursor->result_sort = goal.target_sort;
        }
        /* An ordinary inline premise asks whether a proof exists.
         * An explicit family also observes its internal choices. */
        if (!listing && !cursor->goal.source && request->derivations && (!source->exact || request->proof_rank ||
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
                    .request = relation_request, .ask = relation_replies, .news = relation_news};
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
        answer.cut = answer.status == TC_DECIDED_INTERRUPTED && !left;
    } else {
        /* Only a question that asks others can feed on its own results. */
        TcProofSearching searching = !request->table ? TC_PROOF_WHEN_NEEDED : goes_on ? TC_PROOF_AT_HAND : TC_PROOF_GO_ON;
        answer = cursor->from_right ? tc_proof_cursor_sources(cursor->cursor, searching, &left) :
                                      tc_proof_cursor_next(cursor->cursor, searching, &left);
    }
settle:
    *work -= (size_t)(limit - left);
    cursor->spent += limit - left;
    /* A local work cut yields the request. Increase its next turn so that a
     * single expensive matching round can eventually finish. A list of paths
     * goes on where it stopped. Without a longer turn it does not keep the
     * other questions waiting, however long it is. */
    if (answer.cut) cursor->allowance = cursor->allowance > UINT64_MAX / 2 ? UINT64_MAX : 2 * cursor->allowance;
    if (answer.status == TC_DECIDED_NO_MEMORY) terms->failed = true;
    if (answer.value) {
        /* A path can visit other sorts on the way to a result, including
         * the empty path at its source. Only publish the declared sort.
         * Keep the cursor so an intermediate can still be traversed. */
        if (cursor->result_sort && cursor->result_sort != answer.sort)
            return (tc_producer_answer){.status = answer.more ? TC_PRODUCER_PENDING : TC_PRODUCER_COMPLETE};
        tr_term value = source->exact ? TR_NONE : tr_term_of(context, answer.value);
        tr_term tuple = source->exact ? tr_app(context, tr_symbol(context, "arguments", 0), NULL) :
                        value ? tr_app(context, tr_symbol(context, "arguments", 1), &value) : TR_NONE;
        if (listing || cursor->goal.source) {
            TcGoal edge = listing ? js->listing : cursor->goal;
            edge.target = answer.value;
            edge.target_sort = answer.sort;
            if (cursor->from_right) {
                edge.target = edge.source;
                edge.source = answer.value;
            }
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
        if (cursor->spent < cursor->allowance && *work) tc_producer_more(request->table);
        return (tc_producer_answer){TC_PRODUCER_ANSWER, tuple, proof};
    }
    if (answer.status == TC_DECIDED_INTERRUPTED && !left) {
        if (!*work) return (tc_producer_answer){.status = TC_PRODUCER_EXHAUSTED};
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
        cursor = judgment_room(((const JudgmentSource *)data)->proof.terms, 1, sizeof(*cursor));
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
 * proof cites them. The same proof is written the same way, whatever was read before it. No term of a
 * proof has an unknown: a question has none, what has one is no answer, and a derivation is read so. */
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

/* False if memory ran out. */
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
        if (!receipt_push(&cited->terms, cited->count, &cited->terms_capacity, t)) return false;
        TcTerm number = (TcTerm)++cited->count;
        if (!tc_memo_put(&cited->number, t, number) &&
            !(tc_memory_refused() && tc_memo_put(&cited->number, t, number))) return false;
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

/* One entry, with each of its parts as `part` writes it. */
static void receipt_print_entry(FILE *out, const tr_ctx *context, tr_term t,
                                void (*part)(FILE *out, const void *data, tr_term part), const void *data) {
    switch (tr_term_kind(context, t)) {
    case TR_APP: {
        const char *name = tr_symbol_name(context, tr_term_symbol(context, t));
        fputs("(app ", out);
        receipt_quoted(out, name, strlen(name));
        for (uint32_t k = 0; k < tr_term_arity(context, t); ++k) {
            fputc(' ', out);
            part(out, data, tr_term_arg(context, t, k));
        }
        fputc(')', out);
        break;
    }
    case TR_LAM:
        fputs("(lam ", out);
        part(out, data, tr_term_arg(context, t, 0));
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

static void receipt_print_number(FILE *out, const void *data, tr_term part) {
    fprintf(out, "%" PRIu32, tc_memo_get(&((const ReceiptTerms *)data)->number, part));
}

static void receipt_print_table(FILE *out, const ReceiptTerms *cited) {
    fputs("(terms", out);
    for (size_t i = 0; i < cited->count; ++i) {
        fputc(' ', out);
        receipt_print_entry(out, cited->context, cited->terms[i], receipt_print_number, cited);
    }
    fputc(')', out);
}

/* The argument written at this place of a judgment. */
static tr_term judgment_written_port(const tr_ctx *context, const TcTerms *terms, const JudgmentMode *mode,
                                     tr_term input, tr_term output, uint32_t i) {
    uint32_t position = judgment_port_position(terms, mode, i);
    return position < mode->inputs ? tr_term_arg(context, input, position) :
                                     tr_term_arg(context, output, position - mode->inputs);
}

static void judgment_print_ordered(FILE *out, const TcJudgments *program, const TcTerms *terms,
                                   const JudgmentMode *mode, tr_term input, tr_term output, const ReceiptTerms *cited) {
    for (uint32_t i = 0; i < mode->inputs + mode->outputs; ++i) {
        fputc(' ', out);
        receipt_print_term(out, program->context, cited,
                           judgment_written_port(program->context, terms, mode, input, output, i));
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
                                          uint32_t mode, tr_term input, tr_term output, TcInferredScope *scope,
                                          uint64_t *remaining);

static TcTerm judgment_bound_sort(TcTerms *terms, const void *around, int64_t name);

typedef struct {
    TcTerms *terms;
    tr_ctx *context;
    const TcInferredScope *scope;
} JudgmentKnownNames;

static bool judgment_known_name(uint32_t number, void *data) {
    const JudgmentKnownNames *known = data;
    tr_term name = tr_name(known->context, number);
    return name && tc_name_sort(known->terms, known->scope, tr_value_written(known->context, name));
}

static uint64_t judgment_name_after(const TcTerms *terms, const TcInferredScope *scope) {
    return scope->count ? (uint64_t)tc_value(terms, tc_item(terms, scope->entry[scope->count - 1].name, 1)) + 1 : 0;
}

/* A sequent is formed if it is at new names for its own. They are the greatest
 * of the scope and leave it again. The sorts of the other names come from
 * outside: nothing in a sequent can settle them. */
static tr_verdict judgment_sequent_formation(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                             tr_term sequent, TcInferredScope *scope, uint64_t *remaining) {
    tr_ctx *context = program->context;
    JudgmentKnownNames known = {terms, context, scope};
    if (!tr_term_visit_names(context, sequent, 0, judgment_known_name, &known)) return TR_NO_VERDICT;
    uint64_t first = tr_term_names(context, sequent), after = judgment_name_after(terms, scope);
    if (first < after) first = after;
    if (scope->bound == judgment_bound_sort) {
        const tc_context *around = ((const JudgmentSites *)scope->around)->asking.context;
        after = around && around->nbound ? (uint64_t)around->bound[around->nbound - 1].name + 1 : 0;
        if (first < after) first = after;
    }
    JudgmentSequent opened;
    if (!judgment_open_sequent(program, terms, sequent, first, &opened)) return TR_NO_VERDICT;
    tr_verdict result = judgment_formed(terms, judgment_bindings(terms, context, formation, opened.entries, opened.count,
                                                                 scope, remaining), *remaining);
    for (size_t i = opened.names; result == TR_ADMITTED && i < opened.count; ++i)
        result = judgment_call_formation(program, terms, formation, opened.entries[i].judgment, opened.entries[i].input,
                                         opened.entries[i].output, scope, remaining);
    while (judgment_name_after(terms, scope) > first) --scope->count;
    free(opened.entries);
    return result;
}

static tr_verdict judgment_call_formation(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                          uint32_t mode, tr_term input, tr_term output, TcInferredScope *scope,
                                          uint64_t *remaining) {
    if (mode == JUDGMENT_SEQUENT) return judgment_sequent_formation(program, terms, formation, input, scope, remaining);
    if (mode < program->nmodes)
        return judgment_formation(program, terms, formation, &program->modes[mode], input, output, scope, remaining);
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
        TcTerm *values = count <= 16 ? small : judgment_room(terms, count, sizeof(*values));
        if (!values) return TR_NO_VERDICT;
        bool decoded = true;
        for (uint32_t i = 0; decoded && i < count; ++i) {
            values[i] = i < supplied ? tr_value_written(context, tr_term_arg(context, tuple, i)) : 0;
            decoded = i >= supplied || values[i];
        }
        TcDecision status = decoded ? tc_telescope_formed(terms, formation, lemma->telescope, values, count,
                                                          scope, remaining) : TC_DECIDED_INTERRUPTED;
        if (values != small) free(values);
        if (given || choice || status != TC_DECIDED_ADMITTED) return judgment_formed(terms, status, *remaining);
        return judgment_call_formation(program, terms, formation, lemma->conclusion.mode,
                                        tr_term_arg(context, output, 0), tr_term_arg(context, output, 1),
                                        scope, remaining);
    }
    if (output && judgment_listing(program, mode, input)) {
        input = output;
        output = tr_const(context, "arguments");
    }
    if (mode != program->nmodes || !program->proofs || (output && output != tr_const(context, "arguments")))
        return TR_REFUSED;
    TcGoal expected;
    TcTerm arguments = tr_operand_written(context, input);
    if (!arguments || !judgment_exact_goal(terms, arguments, &expected)) return TR_REFUSED;
    TcDecision status = tc_infer_formation(terms, formation, expected.source, expected.sort, scope, remaining);
    if (status == TC_DECIDED_ADMITTED)
        status = tc_infer_formation(terms, formation, expected.target, expected.target_sort, scope, remaining);
    return judgment_formed(terms, status, *remaining);
}

/* What the context of a step says of a name. */
static TcTerm judgment_bound_sort(TcTerms *terms, const void *around, int64_t name) {
    const JudgmentSites *sites = around;
    const tc_assumption *binding = sites->asking.context && name <= UINT32_MAX ?
        tc_context_binding(sites->asking.context, (uint32_t)name) : NULL;
    TcTerm sort = binding ? tr_value_written(sites->program->context, binding->output) : 0;
    return sort ? tc_sort_form(terms, sort) : 0;
}

/* The sorts of so many parameters of an inference, as a telescope. */
static TcTerm judgment_parameter_telescope(const TcJudgments *program, size_t rule, uint32_t count) {
    if (rule < program->nrules) return count == program->rules[rule].parameters ? program->rule_info[rule].telescope : 0;
    const JudgmentLemma *line = judgment_line_at(program, rule);
    return line && count == line->parameters ? line->telescope : 0;
}

/* The values that an inference gives to its parameters, each in the sort
 * that the rule declares for it. The conclusion can hide a parameter, so
 * these are checked beside it. One that has no value yet is TR_NONE. */
static tr_verdict judgment_values_formed(const JudgmentSites *sites, size_t rule, const tr_term *values, uint32_t count,
                                         TcInferredScope *names, uint64_t *remaining) {
    TcJudgments *program = sites->program;
    TcTerms *terms = sites->formation.terms;
    TcTerm sorts = judgment_parameter_telescope(program, rule, count);
    if (!sorts) return TR_REFUSED;
    ProgramView asked;
    const ProgramView *formation = sites->formation.program;
    if (sites->question) {
        asked = *formation;
        asked.question_input = sites->question;
        asked.question_output = 0;
        asked.reading_witness = true;
        formation = &asked;
    }
    TcTerm small[16] = {0};
    TcTerm *fields = count <= 16 ? small : judgment_room(terms, count, sizeof(*fields));
    if (!fields) return TR_NO_VERDICT;
    TcDecision status = TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; i < count && status == TC_DECIDED_ADMITTED; ++i) {
        fields[i] = values[i] ? tr_value_written(program->context, values[i]) : 0;
        if (values[i] && !fields[i]) status = TC_DECIDED_INTERRUPTED;
    }
    if (status == TC_DECIDED_ADMITTED)
        status = tc_telescope_formed(terms, formation, sorts, fields, count, names, remaining);
    if (fields != small) free(fields);
    return judgment_formed(terms, status, *remaining);
}

/* A part that waits: a statement, or the values of an inference. */
static bool judgment_wait(JudgmentSites *sites, bool values, size_t which, const tr_term *items, uint32_t count) {
    TcTerms *terms = sites->formation.terms;
    TcTerm small[18];
    if (count > UINT32_MAX - 2) return false;
    TcTerm *part = count <= 16 ? small : judgment_room(terms, (size_t)count + 2, sizeof(*part));
    if (!part) return false;
    part[0] = tc_integer(terms, values);
    part[1] = tc_integer(terms, (int64_t)which);
    if (count) memcpy(part + 2, items, count * sizeof(*part));
    JudgmentAsking *asking = &sites->asking;
    TcTerm made = tc_expression(terms, part, count + 2);
    if (part != small) free(part);
    return made && judgment_keep(terms, &asking->waiting, &asking->nwaiting, &asking->waiting_cap, made);
}

/* A step that is cited under other names gives its parts with these. So the
 * terms in them are read here. */
static tr_verdict judgment_part_formed(JudgmentSites *sites, TcTerm part, uint64_t *remaining) {
    TcTerms *terms = sites->formation.terms;
    uint32_t count = tc_length(terms, part) - 2;
    size_t which = (size_t)tc_value(terms, tc_item(terms, part, 1));
    TcTerm small[16];
    TcTerm *items = count <= 16 ? small : judgment_room(terms, count, sizeof(*items));
    if (!items) return TR_NO_VERDICT;
    bool read = true;
    for (uint32_t i = 0; i < count; ++i)
        read &= (items[i] = tr_term_of(sites->program->context, tc_item(terms, part, i + 2))) != 0;
    tr_verdict result = !read ? TR_REFUSED : tc_value(terms, tc_item(terms, part, 0)) ?
        judgment_values_formed(sites, which, items, count, &sites->asking.names, remaining) :
        judgment_call_formation(sites->program, terms, sites->formation.program, (uint32_t)which, items[0],
                                count > 1 ? items[1] : TR_NONE, &sites->asking.names, remaining);
    if (items != small) free(items);
    return result;
}

/* The check of one step, given what its context and the steps that it cites
 * ask. A part that needs the sort of a name is looked at again as long as
 * other parts give sorts to names. The answer is NO_VERDICT if some still
 * wait at the end, and those stay in the list. It is NO_VERDICT too where a
 * part could be neither checked nor kept, and then the check is not whole:
 * the steps above must not take it for a step whose parts all wait. */
static tr_verdict judgment_ask(JudgmentSites *sites, const TcFormationStep *step, uint64_t *remaining) {
    TcJudgments *program = sites->program;
    TcTerms *terms = sites->formation.terms;
    const ProgramView *formation = sites->formation.program;
    JudgmentAsking *asking = &sites->asking;
    TcInferredScope *names = &asking->names;
    asking->context = step->context;
    asking->whole = false;
    asking->nwaiting = 0;
    names->count = 0;
    names->bound = judgment_bound_sort;
    names->around = sites;
    for (size_t i = 0; i < step->nasked; ++i) {
        for (uint32_t k = 0, n = tc_length(terms, step->asked[i]); k < n; ++k) {
            TcTerm part = tc_item(terms, step->asked[i], k), first = tc_item(terms, part, 0);
            if (tc_kind(terms, first) == TC_INTEGER) {
                if (!judgment_keep(terms, &asking->waiting, &asking->nwaiting, &asking->waiting_cap, part))
                    return TR_NO_VERDICT;
                continue;
            }
            TcDecision status = tc_record_name(terms, names, first, tc_item(terms, part, 1));
            if (status != TC_DECIDED_ADMITTED) return judgment_formed(terms, status, *remaining);
        }
    }
    TcDecision bindings = judgment_bindings(terms, program->context, formation, step->stated, step->nstated,
                                            names, remaining);
    if (bindings != TC_DECIDED_ADMITTED) return judgment_formed(terms, bindings, *remaining);
    for (size_t i = 0; i < step->nstated; ++i) {
        tc_assumption stated = step->stated[i];
        if (stated.family == JUDGMENT_BINDING) continue;
        tr_verdict status = judgment_call_formation(program, terms, formation, stated.judgment, stated.input,
                                                    stated.output, names, remaining);
        bool waits = status == TR_NO_VERDICT && judgment_wait(sites, false, stated.judgment,
            (tr_term[]){stated.input, stated.output}, stated.output ? 2 : 1);
        if (status != TR_ADMITTED && !waits) return status;
    }
    if (step->nvalues) {
        tr_verdict status = judgment_values_formed(sites, step->rule, step->values, step->nvalues, names, remaining);
        bool waits = status == TR_NO_VERDICT && judgment_wait(sites, true, step->rule, step->values, step->nvalues);
        if (status != TR_ADMITTED && !waits) return status;
    }
    for (size_t known = SIZE_MAX; asking->nwaiting && known != names->count;) {
        known = names->count;
        size_t left = 0;
        for (size_t i = 0; i < asking->nwaiting; ++i) {
            TcTerm part = asking->waiting[i];
            tr_verdict status = judgment_part_formed(sites, part, remaining);
            if (status == TR_NO_VERDICT) asking->waiting[left++] = part;
            else if (status != TR_ADMITTED) return status;
        }
        asking->nwaiting = left;
    }
    asking->whole = true;
    return asking->nwaiting ? TR_NO_VERDICT : TR_ADMITTED;
}

static bool judgment_shared_name(const TcFormationStep *step, int64_t name) {
    return name < step->outside || (name <= UINT32_MAX && tc_numbers_has(step->numbers, step->visible, (uint32_t)name));
}

static bool judgment_ask_sort(JudgmentSites *sites, TcTerm name, TcTerm sort) {
    TcTerms *terms = sites->formation.terms;
    TcTerm pair = tc_expression(terms, (TcTerm[]){name, sort}, 2);
    JudgmentAsking *asking = &sites->asking;
    return pair && judgment_keep(terms, &asking->parts, &asking->nparts, &asking->part_cap, pair);
}

typedef struct {
    JudgmentSites *sites;
    const TcFormationStep *step;
} JudgmentAsked;

/* A name of a part that waits. */
static bool judgment_ask_waiting(uint32_t number, void *data) {
    const JudgmentAsked *asked = data;
    JudgmentSites *sites = asked->sites;
    TcTerm name = tr_name(sites->program->context, number);
    TcTerm sort = name ? tc_name_sort(sites->formation.terms, &sites->asking.names, name) : 0;
    return sort ? judgment_ask_sort(sites, name, sort) : name && judgment_shared_name(asked->step, number);
}

static int judgment_part_order(const void *left, const void *right) {
    TcTerm a = *(const TcTerm *)left, b = *(const TcTerm *)right;
    return (a > b) - (a < b);
}

/* What the step asks, as the number of a tuple: `(NAME SORT)` for each name
 * that it shares with the steps around it and that its context does not bind,
 * and the parts that wait. These take the sorts of all their names along,
 * so such a name has one sort in all of the steps above. Zero if a part waits
 * for a name that no step around has: nothing can give it a sort. */
static TcTerm judgment_asked(JudgmentSites *sites, const TcFormationStep *step) {
    TcTerms *terms = sites->formation.terms;
    JudgmentAsking *asking = &sites->asking;
    asking->nparts = 0;
    for (size_t i = 0; i < asking->names.count; ++i) {
        TcSortEntry entry = asking->names.entry[i];
        if (judgment_shared_name(step, tc_value(terms, tc_item(terms, entry.name, 1))) &&
            !judgment_ask_sort(sites, entry.name, entry.sort)) return 0;
    }
    if (asking->nwaiting) {
        JudgmentAsked asked = {sites, step};
        for (size_t i = 0; i < asking->nwaiting; ++i) {
            TcTerm part = asking->waiting[i];
            for (uint32_t k = 2; k < tc_length(terms, part); ++k)
                if (!tr_term_visit_names(sites->program->context, tc_item(terms, part, k), 0, judgment_ask_waiting, &asked))
                    return 0;
            if (!judgment_keep(terms, &asking->parts, &asking->nparts, &asking->part_cap, part)) return 0;
        }
        qsort(asking->parts, asking->nparts, sizeof(*asking->parts), judgment_part_order);
        size_t kept = 1;
        for (size_t i = 1; i < asking->nparts; ++i)
            if (asking->parts[i] != asking->parts[kept - 1]) asking->parts[kept++] = asking->parts[i];
        asking->nparts = kept;
    }
    return asking->nparts <= UINT32_MAX ? tc_expression(terms, asking->parts, (uint32_t)asking->nparts) : 0;
}

static tr_verdict judgment_asks(void *data, const TcFormationStep *step, size_t *work, uint32_t *number) {
    JudgmentSites *sites = data;
    uint64_t remaining = *work;
    tr_verdict status = judgment_ask(sites, step, &remaining);
    *work = (size_t)remaining;
    *number = sites->asking.whole ? judgment_asked(sites, step) : 0;
    return sites->asking.whole && !*number ? TR_NO_VERDICT : status;
}

static tr_verdict judgment_binds(void *data, const tc_context *context, const tc_assumption *stated, const tr_term *names,
                                 uint32_t count, tc_assumption *bindings, size_t *work) {
    JudgmentSites *sites = data;
    TcTerms *terms = sites->formation.terms;
    uint64_t remaining = *work;
    TcFormationStep step = {.context = context, .stated = stated, .nstated = 1};
    tr_verdict status = judgment_ask(sites, &step, &remaining);
    *work = (size_t)remaining;
    if (status == TR_REFUSED || status == TR_BUDGET_EXHAUSTED) return status;
    for (uint32_t i = 0; i < count; ++i) {
        TcTerm sort = tc_name_sort(terms, &sites->asking.names, names[i]);
        if (!sort) return TR_NO_VERDICT;
        bindings[i] = (tc_assumption){JUDGMENT_BINDING, JUDGMENT_BINDING, names[i], tr_term_of(sites->program->context, sort)};
        if (!bindings[i].output) return TR_NO_VERDICT;
    }
    return TR_ADMITTED;
}

/* A context, and a statement in it if there is one, without a derivation. */
static tr_verdict judgment_sequent_formed(JudgmentSites *sites, const tc_assumption *context, size_t count,
                                          const tc_assumption *statement, uint64_t *remaining) {
    if (!sites->program->check_formation) return TR_ADMITTED;
    tc_assumption *stated = judgment_room(sites->formation.terms, count + 1, sizeof(*stated));
    if (!stated) return TR_NO_VERDICT;
    if (count) memcpy(stated, context, count * sizeof(*stated));
    if (statement) stated[count] = *statement;
    TcFormationStep step = {.stated = stated, .nstated = count + (statement != NULL)};
    tr_verdict status = judgment_ask(sites, &step, remaining);
    free(stated);
    return status;
}

static bool judgment_slice(const tc_call_report *report, const TcDerivationScopes *scopes, size_t root,
                           TcProofSlice *slice) {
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
    bool own = scopes && scopes->table;
    slice->nodes = calloc(count, sizeof(*slice->nodes));
    slice->parents = edges ? calloc(edges, sizeof(*slice->parents)) : NULL;
    if (own) slice->scopes = (TcDerivationScopes){.table = scopes->table, .count = count,
        .contexts = calloc(count, sizeof(*scopes->contexts)), .names = calloc(count, sizeof(*scopes->names))};
    if (!slice->nodes || (edges && !slice->parents) || (own && (!slice->scopes.contexts || !slice->scopes.names))) {
        tc_proof_slice_free(slice);
        free(positions);
        return false;
    }
    slice->count = count;
    size_t next = 0;
    for (size_t i = 0; i < root; ++i) {
        if (!positions[i]) continue;
        const tc_call_evidence *old = &report->evidence[i];
        size_t at = positions[i] - 1;
        tc_call_evidence *node = &slice->nodes[at];
        *node = *old;
        node->parents = old->nparents ? slice->parents + next : NULL;
        for (size_t p = 0; p < old->nparents; ++p)
            slice->parents[next++] = positions[old->parents[p] - 1];
        if (!own) continue;
        slice->scopes.contexts[at] = scopes->contexts[i];
        slice->scopes.names[at] = scopes->names[i];
    }
    free(positions);
    return true;
}

static void judgment_print_site(FILE *out, const TcJudgments *program, const tc_call_evidence *node,
                                const ReceiptTerms *cited) {
    const JudgmentLemma *line = judgment_line_at(program, node->rule);
    if (line) {
        fputs(" (line ", out);
        judgment_print_term(out, program->context, tr_term_of(program->context, line->label));
        for (size_t j = 0; j < node->nbindings; ++j) {
            fputc(' ', out);
            receipt_print_term(out, program->context, cited, node->bindings[j].value);
        }
        fputc(')', out);
        return;
    }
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

/* The derivation behind `opening`. False if it could not be written, and where memory ran out nothing is. */
static bool judgment_write_derivation(FILE *out, const char *opening, const TcJudgments *program, const TcTerms *terms,
                                       const TcProofSlice *slice, bool shared) {
    ReceiptTerms numbered = {.context = program->context};
    const ReceiptTerms *cited = shared ? &numbered : NULL;
    if (shared && !receipt_cite_nodes(program, &numbered, slice->nodes, slice->count, true)) {
        receipt_free(&numbered);
        return false;
    }
    fputs(opening, out);
    fputs("(derivation", out);
    if (cited) {
        fputc(' ', out);
        receipt_print_table(out, cited);
    }
    for (size_t i = 0; i < slice->count; ++i) {
        const tc_call_evidence *node = &slice->nodes[i];
        bool computed = node->rule == TC_CALL_COMPUTED;
        fputs(node->assumed ? " (assumption " : node->produced || computed ? " (computed " : " (inference ", out);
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
        } else if (!computed) {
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
    TcTerms *terms = source->proof.terms;
    ProofArguments *cursor = *state;
    if (!cursor) {
        cursor = judgment_room(terms, 1, sizeof(*cursor));
        if (!cursor) return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
        *state = cursor;
        cursor->names = judgment_room(terms, request->ncontext, sizeof(*cursor->names));
        cursor->choice = judgment_room(terms, missing, sizeof(*cursor->choice));
        cursor->arguments = judgment_room(terms, count, sizeof(*cursor->arguments));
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
        if (status == TC_DECIDED_NO_MEMORY) terms->failed = true;
        if (status != TC_DECIDED_ADMITTED)
            return (tc_producer_answer){.status = *work ? TC_PRODUCER_UNDECIDED : TC_PRODUCER_EXHAUSTED};
        TcTerm citation = tc_integer(terms, fact ? (int64_t)selected + 1 : 0);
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
    if (formed != TC_DECIDED_ADMITTED) return judgment_formed(terms, formed, remaining);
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
                from != expected.sort || to != expected.target_sort || tc_item(terms, written, 3) != separator) {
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
    return judgment_formed(terms, status, remaining);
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
                                           bool checked_apartness, bool same_store) {
    for (size_t i = 0; i < count; ++i) {
        const tc_call_evidence *node = &body[i];
        if (node->assumed || node->rule == TC_CALL_COMPUTED) continue; /* a number has no names */
        if (node->rule >= nsites || rules[node->rule].judgment != node->judgment) return TR_REFUSED;
        if (node->produced) {
            tr_verdict computation = judgment_structural_computation(program, terms, formation, node);
            if (computation != TR_ADMITTED) return computation;
            continue;
        }
        const tc_call_rule *rule = &rules[node->rule];
        for (size_t j = 0; j < rule->ngoals; ++j) {
            const tc_call_goal *goal = &rule->goals[j];
            /* an atom that is read has no names, so in one store it is there at all values */
            if (goal->kind == TC_CALL_EQUATION || (same_store && goal->kind == TC_CALL_READ) ||
                (checked_apartness && goal->kind == TC_CALL_APART)) continue;
            if (goal->kind != TC_CALL_PREMISE) return TR_NO_VERDICT;
            for (size_t k = 0; k < goal->as.call.nscope; ++k)
                if (goal->as.call.scope[k].kind != TC_SCOPE_WITH) return TR_NO_VERDICT;
        }
    }
    return TR_ADMITTED;
}

/* Which premises of an inference the proof behind it uses in a larger context than its own. */
static uint64_t judgment_deeper(const TcJudgments *program, const tc_call_rule *rules, size_t rule) {
    const JudgmentLemma *lemma = judgment_line_at(program, rule);
    if (!lemma) lemma = judgment_lemma_at(program, rules[rule].judgment);
    return lemma ? lemma->deeper : 0;
}

/* The hypotheses that a checked proof uses below a premise with more assumptions, or with a name of its own: a name
 * can be the value that makes something derivable. Also through a lemma that it cites there. Such a proof does not
 * rest on an absence itself (judgment_structural_body). False without memory. */
static bool judgment_uses_deeper(const TcJudgments *program, const tc_call_rule *rules, const tc_call_evidence *body,
                                 size_t count, const tc_assumption *context, size_t ncontext, uint64_t *deeper) {
    enum { UNUSED, HERE, DEEPER };
    *deeper = 0;
    unsigned char *used = tc_memory_zero(count, 1);
    if (!used) return false;
    used[count - 1] = HERE;
    for (size_t i = count; i--;) {
        const tc_call_evidence *node = &body[i];
        if (node->assumed && used[i] == DEEPER) {
            const tc_assumption *fact = &node->context[node->assumption - 1];
            for (size_t k = 0, place = 0; k < ncontext; place += context[k++].family != JUDGMENT_BINDING)
                if (fact->family == context[k].family && fact->judgment == context[k].judgment &&
                    fact->input == context[k].input && fact->output == context[k].output) *deeper |= JUDGMENT_PLACE(place);
        }
        if (node->assumed || !used[i] || !node->nparents) continue;
        uint64_t behind = judgment_deeper(program, rules, node->rule);
        const tc_call_goal *goal = node->produced ? NULL : rules[node->rule].goals;
        for (size_t p = 0; p < node->nparents; ++p, goal += goal != NULL) {
            while (goal && goal->kind != TC_CALL_PREMISE) ++goal;
            bool more = used[i] == DEEPER || (goal && (goal->as.call.nscope || goal->nopenings ||
                                                       (behind & JUDGMENT_PLACE((size_t)(goal - rules[node->rule].goals)))));
            unsigned char *parent = &used[node->parents[p] - 1];
            if (more) *parent = DEEPER;
            else if (!*parent) *parent = HERE;
        }
    }
    free(used);
    return true;
}

/* A proof under schematic parameters is a rule for every instantiation.
 * The computed root uses the proof engine's schematic checks. Its judgment
 * dependencies need the same substitution test as the body of a lemma.
 * For example, a test x != A may hold for a rigid x and fail at x := A. */
static bool judgment_schematic(const TcJudgments *program, const TcTerms *terms) {
    return program->proof_question && program->assumptions &&
           tc_length(terms, tc_item(terms, program->assumptions, 0)) > 1;
}

/* The value with these locals in the places of the names. */
static tr_term judgment_abstract_parameters(tr_ctx *context, TcTerms *terms, tr_term value,
                                             const TcTerm *names, const tr_term *locals, uint32_t count) {
    if (!count) return value;
    TcTerm function = tc_binder_capture(terms, names, count, tr_value_written(context, value));
    return function ? tr_beta_reduce(context, tr_term_of(context, function), locals, count) : TR_NONE;
}

/* The names of a line and what stands for them in its inference. */
typedef struct {
    TcTerm *names;
    tr_term *places;
    uint32_t count;
} JudgmentPlaces;

/* The premise for a hypothesis that is a sequent: its names are fresh from the
 * place `*fresh` on, its hypotheses are assumed, and its conclusion is asked.
 * `behind` counts from the greatest name of the line. */
static bool judgment_sequent_goal(TcJudgments *program, TcTerms *terms, tr_term sequent, const JudgmentPlaces *line,
                                  uint64_t behind, uint32_t **parents, uint32_t *fresh, tc_call_goal *goal) {
    tr_ctx *context = program->context;
    JudgmentSequent says;
    if (!judgment_open_sequent(program, terms, sequent, behind, &says)) return false;
    size_t assumed = says.count - 1;
    uint32_t own = says.names, first = *fresh, all = line->count + own;
    TcTerm *names = judgment_room(terms, all, sizeof(*names));
    tr_term *places = judgment_room(terms, all, sizeof(*places));
    uint32_t *openings = own ? judgment_room(terms, own, sizeof(*openings)) : NULL;
    uint32_t *more = own ? tc_memory(*parents, (size_t)first + own, sizeof(*more)) : NULL;
    tc_scope *scope = assumed ? judgment_room(terms, assumed, sizeof(*scope)) : NULL;
    if (more) *parents = more;
    bool ok = names && places && (!own || (openings && more && own <= UINT32_MAX - first)) && (!assumed || scope);
    if (ok && line->count) {
        memcpy(names, line->names, line->count * sizeof(*names));
        memcpy(places, line->places, line->count * sizeof(*places));
    }
    for (uint32_t i = 0; ok && i < own; ++i) {
        names[line->count + i] = tr_value_written(context, says.entries[i].input);
        places[line->count + i] = tr_fresh(context, first + i);
        openings[i] = first + i;
        more[first + i] = i ? first + i : 0;
        ok = names[line->count + i] && places[line->count + i];
    }
    for (size_t i = 0; ok && i <= assumed; ++i) {
        tc_assumption entry = says.entries[i];
        entry.input = judgment_abstract_parameters(context, terms, entry.input, names, places, all);
        entry.output = judgment_abstract_parameters(context, terms, entry.output, names, places, all);
        ok = entry.input && entry.output;
        if (i < assumed) scope[i] = (tc_scope){.kind = TC_SCOPE_WITH, .with = entry};
        else *goal = (tc_call_goal){.kind = TC_CALL_PREMISE, .openings = openings, .nopenings = own, .as.call = {
            .judgment = entry.judgment, .input = entry.input, .output = entry.output, .scope = scope, .nscope = assumed}};
    }
    *fresh += own;
    free(names);
    free(places);
    free(says.entries);
    if (ok) return true;
    free(openings);
    free(scope);
    *goal = (tc_call_goal){0};
    return false;
}

/* A number greater than all names of a line. */
static uint64_t judgment_line_names(const TcJudgments *program, const JudgmentLemma *line) {
    uint64_t names = tr_term_names(program->context, line->conclusion.input);
    uint64_t of = tr_term_names(program->context, line->conclusion.output);
    if (names < of) names = of;
    for (size_t i = 0; i < line->ncontext; ++i) {
        of = tr_term_names(program->context, line->context[i].input);
        if (names < of) names = of;
        of = tr_term_names(program->context, line->context[i].output);
        if (names < of) names = of;
    }
    return names;
}

static bool judgment_lemma_rule(TcJudgments *program, TcTerms *terms, JudgmentLemma *lemma,
                                uint32_t mode, tc_call_rule *rule) {
    tr_ctx *context = program->context;
    uint32_t count = lemma->parameters, all = count + lemma->nouter, fresh = 0, *parents = NULL;
    uint64_t behind = judgment_line_names(program, lemma);
    TcTerm *names = judgment_room(terms, all, sizeof(*names));
    tr_term *locals = judgment_room(terms, all, sizeof(*locals));
    TcSortEntry *scope = judgment_room(terms, count, sizeof(*scope));
    bool assumed = lemma->parameter && !lemma->body;
    size_t premises = lemma->ncontext - count + assumed;
    tc_call_goal *goals = premises ? judgment_room(terms, premises, sizeof(*goals)) : NULL;
    bool ok = names && locals && scope && (!premises || goals);
    uint32_t parameter = 0;
    for (size_t i = 0; ok && i < lemma->ncontext; ++i) {
        const tc_assumption *entry = &lemma->context[i];
        if (entry->family != JUDGMENT_BINDING) continue;
        names[parameter] = tr_value_written(context, entry->input);
        locals[parameter] = tr_local(context, parameter);
        scope[parameter] = (TcSortEntry){names[parameter], tr_value_written(context, entry->output)};
        ok = locals[parameter] && names[parameter] && scope[parameter].sort;
        ++parameter;
    }
    for (uint32_t i = count; ok && i < all; ++i) {
        names[i] = tr_value_written(context, lemma->outer[i - count]);
        locals[i] = tr_local(context, i);
        ok = names[i] && locals[i];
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
        if (entry->judgment == JUDGMENT_SEQUENT) {
            JudgmentPlaces line = {names, locals, all};
            lemma->sequents = true;
            ok = judgment_sequent_goal(program, terms, entry->input, &line, behind, &parents, &fresh, &goals[port++]);
            continue;
        }
        tr_term input = judgment_abstract_parameters(context, terms, entry->input, names, locals, all);
        tr_term output = judgment_abstract_parameters(context, terms, entry->output, names, locals, all);
        goals[port++] = (tc_call_goal){.kind = TC_CALL_PREMISE, .as.call = {
            .judgment = entry->judgment, .input = input, .output = output}};
        ok = input && output;
    }
    if (ok) {
        tr_term claim[] = {
            judgment_abstract_parameters(context, terms, lemma->conclusion.input, names, locals, all),
            judgment_abstract_parameters(context, terms, lemma->conclusion.output, names, locals, all),
        };
        /* A lemma is called by its own judgment, whose answer is what it says.
         * A line is an inference of the judgment that it says. */
        bool line = mode == lemma->conclusion.mode;
        tr_term input = line ? claim[0] : tr_app(context, tr_symbol(context, "arguments", count), locals);
        tr_term output = line ? claim[1] : claim[0] && claim[1] ?
            tr_app(context, tr_symbol(context, "arguments", 2), claim) : TR_NONE;
        ok = input && output;
        if (ok) *rule = (tc_call_rule){.judgment = mode, .locals = all, .input = input, .output = output,
                                     .goals = goals, .ngoals = premises, .fresh = fresh, .fresh_parents = parents};
    }
    free(scope);
    free(locals);
    free(names);
    if (!ok) {
        if (goals) judgment_goals_free(goals, premises);
        free(parents);
    }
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
    tr_term *copy = tc_memory(NULL, count, sizeof(*copy));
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
    tc_assumption *withs = view->nwiths ? tc_memory(NULL, view->nwiths, sizeof(*withs)) : NULL;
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
    tc_call_evidence *checked;
    size_t count;
} JudgmentReading;

static bool judgment_record_absence(void *data, size_t at, const tc_call_absence *absence) {
    JudgmentSites *sites = data;
    tc_call_evidence *step = sites->checked + at;
    tc_call_absence *more = tc_memory(step->absences, step->nabsences + 1, sizeof(*more));
    if (!more) return false;
    step->absences = more;
    more[step->nabsences++] = *absence;
    return true;
}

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

/* The line behind a verdict that names the limit at which the run has ended. An `incomplete` without this line has used
 * up its units. With `units` the line says that, too. */
static void judgment_write_limit(FILE *out, tr_ctx *context, tr_verdict verdict, bool units) {
    tr_reason limit = tc_memory_short() || tr_ctx_table(context)->failed ? TR_MEMORY : tr_ctx_limit(context);
    if (verdict == TR_BUDGET_EXHAUSTED && (units || limit != TR_BUDGET))
        fprintf(out, "(limit %s)\n", limit == TR_BUDGET ? "units" : limit == TR_NESTING ? "nesting" :
                limit == TR_MEMORY ? "memory" : limit == TR_NUMBER ? "number" : "size");
    tr_ctx_set_limit(context, TR_BUDGET);
}

/* What a value keeps when the names in its arguments get values: nothing, its operation, or also the place of each
 * argument. A collection can lose the members that are its unit, and a set those that become equal, and a flattened
 * collection with one member is this member. Any other one stays a collection. Its members keep their places in a
 * vector that is not flattened. */
typedef enum { JUDGMENT_KEEPS_NOTHING, JUDGMENT_KEEPS_HEAD, JUDGMENT_KEEPS_PLACES } JudgmentStability;

static JudgmentStability judgment_stability(const ProgramView *syntax, TcTerm head) {
    const TcCollectionLaw *law = tc_collection_law(syntax->collection, syntax->collections, head);
    if (law && (law->unit || (law->flatten && law->kind == TC_SET))) return JUDGMENT_KEEPS_NOTHING;
    if (law) return law->kind == TC_VECTOR && !law->flatten ? JUDGMENT_KEEPS_PLACES : JUDGMENT_KEEPS_HEAD;
    return tc_constructor(syntax, head) ? JUDGMENT_KEEPS_PLACES : JUDGMENT_KEEPS_NOTHING;
}

/* What judgment_apart looks at: pairs of terms, and above them the parts of a term that judgment_fixed looks for. */
typedef struct {
    TcTerms *terms;
    tr_ctx *context;
    size_t *work;
    uint32_t *stack;
    size_t size, capacity;
    TcTermMemo parameters; /* of a term: 2 if a parameter of a schematic statement is in it, otherwise 1 */
} JudgmentWalk;

static bool judgment_walk_to(JudgmentWalk *walk, TcTerm term) {
    return judgment_keep(walk->terms, &walk->stack, &walk->size, &walk->capacity, term);
}

/* Whether a term is the same at all values of what a statement leaves open: the names of its context and the
 * parameters of a schematic one. Each part is looked at once for all questions of a walk. */
static tr_verdict judgment_fixed(JudgmentWalk *walk, TcTerm term) {
    uint32_t names;
    tr_term read = tr_term_of(walk->context, term);
    if (!read || !tr_term_closed_scope(walk->context, read, &names) || names) return TR_REFUSED;
    size_t bottom = walk->size;
    if (!judgment_walk_to(walk, term)) return TR_NO_VERDICT;
    while (walk->size > bottom) {
        TcTerm part = walk->stack[walk->size - 1];
        if (tc_memo_get(&walk->parameters, part)) { --walk->size; continue; }
        if (!*walk->work) return TR_BUDGET_EXHAUSTED;
        --*walk->work;
        uint32_t found = tc_free_name(walk->terms, part) ? 2 : 1;
        size_t before = walk->size;
        for (uint32_t i = 0; found == 1 && i < tc_length(walk->terms, part); ++i) {
            TcTerm item = tc_item(walk->terms, part, i);
            uint32_t known = tc_memo_get(&walk->parameters, item);
            if (known == 2) found = 2;
            else if (!known && !judgment_walk_to(walk, item)) return TR_NO_VERDICT;
        }
        if (found == 1 && walk->size > before) continue;
        walk->size = before;
        if (!tc_memo_put(&walk->parameters, part, found)) { walk->terms->failed = true; return TR_NO_VERDICT; }
    }
    return tc_memo_get(&walk->parameters, term) == 1 ? TR_ADMITTED : TR_REFUSED;
}

/* Only a stable difference can discharge an inequality for all
 * substitutions: two terms that none can change, or two operations that
 * stay. Descend where the arguments keep their places, and through a native
 * binder. A difference elsewhere needs separate evidence. */
static tr_verdict judgment_apart(void *data, tr_term left, tr_term right, size_t *work) {
    JudgmentSites *sites = data;
    TcTerms *terms = sites->formation.terms;
    const ProgramView *syntax = sites->formation.program;
    JudgmentWalk walk = {.terms = terms, .context = sites->program->context, .work = work};
    TcTerm x = tr_value_written(walk.context, left);
    TcTerm y = tr_value_written(walk.context, right);
    if (!x || !y) return TR_NO_VERDICT;
    tr_verdict status = TR_NO_VERDICT;
    for (;;) {
        if (!*work) { status = TR_BUDGET_EXHAUSTED; break; }
        --*work;
        if (x != y) {
            uint32_t n = tc_length(terms, x), m = tc_length(terms, y);
            TcTerm a = n ? tc_item(terms, x, 0) : x;
            TcTerm b = m ? tc_item(terms, y, 0) : y;
            JudgmentStability first = judgment_stability(syntax, a), second = judgment_stability(syntax, b);
            bool bodies = n == 2 && m == 2 && tc_binder_tag(terms, x) == TC_BINDER_LAMBDA &&
                          tc_binder_tag(terms, y) == TC_BINDER_LAMBDA;
            bool places = a == b && n == m && first == JUDGMENT_KEEPS_PLACES;
            if (a != b && first != JUDGMENT_KEEPS_NOTHING && second != JUDGMENT_KEEPS_NOTHING) {
                status = TR_ADMITTED;
                break;
            }
            if (!places) {
                status = judgment_fixed(&walk, x);
                if (status == TR_ADMITTED) status = judgment_fixed(&walk, y);
                if (status != TR_REFUSED) break;
                status = TR_NO_VERDICT;
            }
            if (places || bodies) {
                for (uint32_t i = n; i > 1; --i) {
                    if (!*work) { status = TR_BUDGET_EXHAUSTED; goto done; }
                    --*work;
                    if (!judgment_walk_to(&walk, tc_item(terms, x, i - 1)) ||
                        !judgment_walk_to(&walk, tc_item(terms, y, i - 1)))
                        goto done;
                }
            }
        }
        if (!walk.size) break;
        y = walk.stack[--walk.size];
        x = walk.stack[--walk.size];
    }
done:
    free(walk.stack);
    free(walk.parameters.slots);
    return status;
}

static bool judgment_parameter_sorts(void *data, size_t rule, tr_term *sorts) {
    const JudgmentSites *sites = data;
    const TcJudgments *program = sites->program;
    TcTerms *terms = sites->formation.terms;
    uint32_t count = sites->rules[rule].parameters;
    TcTerm type = judgment_parameter_telescope(program, rule, count), body;
    TcBinder *binder = type ? tc_binder_new(terms) : NULL;
    bool known = binder != NULL;
    for (uint32_t i = 0; known && i < count; ++i) {
        TcTerm sort;
        known = tc_telescope_field(terms, type, &sort, &body);
        if (known) type = tc_binder_substitute(binder, tc_item(terms, body, 1), tr_local(program->context, i));
        known = known && type && (sorts[i] = tr_term_of(program->context, sort));
    }
    tc_binder_free(binder);
    return known;
}

static bool judgment_wants_first(void *data, uint32_t judgment) {
    const TcJudgments *program = ((const JudgmentSites *)data)->program;
    return judgment < program->nmodes && program->modes[judgment].first;
}

static bool judgment_only_cited(void *data, size_t rule) {
    const JudgmentLemma *line = judgment_line_at(((const JudgmentSites *)data)->program, rule);
    return line && line->only_cited;
}

static bool judgment_premise_deeper(void *data, size_t rule, size_t premise) {
    const JudgmentSites *sites = data;
    return judgment_deeper(sites->program, sites->rules, rule) & JUDGMENT_PLACE(premise);
}

static size_t judgment_allowance(void *data, size_t rule) {
    const TcJudgments *program = ((const JudgmentSites *)data)->program;
    return rule < program->nrules ? program->rule_info[rule].allowance : 0;
}

/* The statements of an inference, with a name in the place of each unknown and of each name that it opens. */
typedef struct {
    const TcTerms *terms;
    TcClosed *closed;
    TcClosedPlace place;
    tc_assumption *stated;
    size_t nstated;
} JudgmentSchemes;

static bool judgment_scheme(tr_ctx *context, JudgmentSchemes *s, tr_term scheme, tr_term *out) {
    uint32_t missing, number = tc_closed_scheme(s->closed, scheme);
    return number && tc_closed_fill(s->closed, number, &s->place, out, &missing) == TC_CLOSED_YES &&
           (*out = tr_term_of(context, *out)) != TR_NONE;
}

/* Whether each input has a sort, and one that does not depend on an output. Otherwise a question can have its sorts
 * so far as they are known, and an answer can show that its input was wrong. */
static bool judgment_inputs_sorted(const TcTerms *terms, const JudgmentMode *mode) {
    if (!mode->telescope) return mode->sorts || (!mode->inputs && !mode->outputs);
    TcTerm type = mode->telescope, domain, abstraction;
    for (uint32_t i = 0; tc_telescope_field(terms, type, &domain, &abstraction); ++i) {
        uint32_t range, slots;
        if (judgment_port_position(terms, mode, i) < mode->inputs) {
            if (!tc_loose_indices(terms, domain, &range, &slots)) return false;
            for (uint32_t k = 0; k < i && k < range; ++k) /* the field that is k binders further out */
                if (slots >> k % 32 & 1 && judgment_port_position(terms, mode, i - 1 - k) >= mode->inputs) return false;
        }
        type = tc_item(terms, abstraction, 1);
    }
    return true;
}

/* A statement of a judgment, or the sort of an opened name. */
static bool judgment_scheme_stated(const TcJudgments *program, JudgmentSchemes *s, tc_assumption statement) {
    if (statement.family != JUDGMENT_BINDING &&
        (statement.judgment >= program->nmodes || !judgment_inputs_sorted(s->terms, &program->modes[statement.judgment]))) return false;
    tc_assumption *made = &s->stated[s->nstated++];
    *made = statement;
    return judgment_scheme(program->context, s, statement.input, &made->input) &&
           (!statement.output || judgment_scheme(program->context, s, statement.output, &made->output));
}

/* Whether some premise gives a sort to the name that the inference opens at this place. */
static bool judgment_opened_bound(const tr_ctx *context, const tc_call_rule *rule, uint32_t opened) {
    for (size_t i = 0; i < rule->ngoals; ++i) {
        const tc_call_goal *goal = &rule->goals[i];
        if (goal->kind != TC_CALL_PREMISE && goal->kind != TC_CALL_ABSENT) continue;
        for (size_t k = 0; k < goal->as.call.nscope; ++k) {
            const tc_scope *scope = &goal->as.call.scope[k];
            if (scope->kind == TC_SCOPE_WITH && scope->with.family == JUDGMENT_BINDING &&
                tr_term_kind(context, scope->with.input) == TR_FRESH &&
                tr_term_index(context, scope->with.input) == opened) return true;
        }
    }
    return false;
}

static bool judgment_asked_goal(const tc_call_goal *goal) {
    return goal->kind == TC_CALL_PREMISE || goal->kind == TC_CALL_ABSENT;
}

/* The conclusion, what the premises and the absences ask and assume, and what the premises expect. False if the inputs
 * of a judgment are not sorted. */
static bool judgment_scheme_statements(const TcJudgments *program, const tc_call_rule *rule, JudgmentSchemes *s) {
    if (!judgment_scheme_stated(program, s, (tc_assumption){.judgment = rule->judgment, .input = rule->input, .output = rule->output}))
        return false;
    for (size_t i = 0; i < rule->ngoals; ++i) {
        const tc_call_goal *goal = &rule->goals[i];
        if (!judgment_asked_goal(goal)) continue;
        for (size_t k = 0; k < goal->as.call.nscope; ++k) {
            const tc_scope *scope = &goal->as.call.scope[k];
            if (scope->kind == TC_SCOPE_WITH && !judgment_scheme_stated(program, s, scope->with)) return false;
        }
        tr_term answer = goal->kind == TC_CALL_PREMISE ? goal->as.call.output : TR_NONE;
        if (!judgment_scheme_stated(program, s, (tc_assumption){.judgment = goal->as.call.judgment,
                                                                .input = goal->as.call.input, .output = answer})) return false;
    }
    return true;
}

/* Whether this is a premise or an absence, in which the opened names stand for terms, or a condition that looks at the
 * values and the assumptions and finds nothing. */
static bool judgment_first_order_goal(const TcJudgments *program, const TcTerms *terms, const tc_call_goal *goal) {
    if (!judgment_asked_goal(goal))
        return goal->kind == TC_CALL_APART || goal->kind == TC_CALL_GUARD || goal->kind == TC_CALL_TERM_KIND ||
               goal->kind == TC_CALL_EMPTY;
    for (size_t k = 0; k < goal->as.call.nscope; ++k) {
        const tc_scope *scope = &goal->as.call.scope[k];
        if (scope->kind == TC_SCOPE_WITH && scope->with.family == JUDGMENT_BINDING &&
            (tr_term_kind(program->context, scope->with.input) != TR_FRESH || !tc_sort_of_terms(terms, scope->with.output)))
            return false;
    }
    return true;
}

/* Whether the unknowns of an inference have declared sorts and are terms or functions of terms, its goals are premises,
 * absences and conditions, and all names that it opens have sorts of terms. */
static bool judgment_first_order_inference(const TcJudgments *program, const TcTerms *terms, size_t rule) {
    const tc_call_rule *text = &program->rules[rule];
    TcTerm unknowns = program->rule_info[rule].telescope;
    if (text->admission || text->producer || text->locals != text->parameters ||
        (unknowns ? !tc_first_order_telescope(terms, unknowns) : text->locals != 0)) return false;
    for (size_t i = 0; i < text->ngoals; ++i)
        if (!judgment_first_order_goal(program, terms, &text->goals[i])) return false;
    for (uint32_t i = 0; i < text->fresh; ++i)
        if (!judgment_opened_bound(program->context, text, i)) return false;
    return true;
}

static void initial_inference_checks(TcJudgments *program, const TcTerms *terms) {
    for (size_t i = 0; i < program->nrules; ++i)
        program->rule_info[i].sorts = program->first_order && judgment_first_order_inference(program, terms, i)
            ? SORTS_NOT_USED : SORTS_CHECKED;
}

/* Which inferences are of the class that the theorem of judgment_text_keeps_sorts is about. All others are checked at
 * each step. It is decided here for all of them, when the program is read. */
static void judgment_find_first_order(TcJudgments *program, const TcTerms *terms, const ProgramView *formation) {
    bool all = tc_first_order_program(terms, formation);
    for (size_t i = 0; all && i < program->nmodes; ++i) {
        const JudgmentMode *mode = &program->modes[i];
        for (uint32_t k = 1; all && mode->sorts && k < tc_length(terms, mode->sorts); ++k)
            all = tc_first_order_sort(terms, tc_item(terms, mode->sorts, k));
        all = all && (!mode->telescope || tc_first_order_telescope(terms, mode->telescope));
    }
    program->first_order = all;
    initial_inference_checks(program, terms);
}

/* Whether the text of an inference shows that it keeps the sorts. Its unknowns get names. With their declared sorts,
 * the question, the answer, all that the premises assume, ask and expect, and all that is asked to be absent are
 * checked as the parts of one step. If they are formed, the values that matching finds in formed terms have the sorts
 * of their unknowns, and all terms made of them are formed: `derives_iff_checked_under`, with `absent_iff` for
 * absences, in Mettapedia/GSLT/Compilation/Hosting/Premises/FormedInferences.lean.
 * The theorem is about terms and functions of terms. Which programs, inferences and questions these are is decided by
 * judgment_find_first_order and by `sorts_of_terms` of a context. A text and a number are constants there, and an
 * empty vector and an element in front of a vector are operations for each of the constant sorts that a vector can
 * name. Its conditions are met as follows:
 *   declared, input, output, premises, asks   by the check here. A question is a term with a sort there, so the sorts
 *             of its inputs cannot depend on outputs. The text of a program has no names, so those that the check
 *             gives are different from all others.
 *   moded     a frame has no mark any more when it needs an unknown in order to find a value, or when it does not
 *             compare terms as they are written.
 *   facts     an answer that no marked inference gives is checked when it is recorded.
 *   regular   the declarations of a program are checked when they are read.
 * For functions that take functions, and where a function sort can be the value of an unknown, the proof needs
 * generation and substitution for the whole calculus of sorts, as they are known for pure type systems. */
static bool judgment_text_keeps_sorts(JudgmentSites *sites, size_t rule) {
    TcJudgments *program = sites->program;
    JudgmentRuleInfo *info = &program->rule_info[rule];
    info->sorts = SORTS_CHECKED;
    const tc_call_rule *text = &program->rules[rule];
    TcTerms *terms = sites->formation.terms;
    size_t statements = 1;
    for (size_t i = 0; i < text->ngoals; ++i)
        if (judgment_asked_goal(&text->goals[i])) statements += text->goals[i].as.call.nscope + 1;
    tr_term *names = judgment_room(terms, (size_t)text->locals + 1, sizeof *names);
    JudgmentSchemes s = {.terms = terms, .closed = tc_closed_new(program->context), .stated = judgment_room(terms, statements, sizeof *s.stated)};
    bool kept = names && s.closed && s.stated && text->locals < UINT32_MAX - text->fresh;
    for (uint32_t i = 0; kept && i < text->locals; ++i)
        kept = (names[i] = tr_name(program->context, text->fresh + i)) != 0;
    s.place = (TcClosedPlace){.values = names, .opened = text->fresh, .depths = text->local_depths,
                              .parents = text->fresh_parents};
    if (kept && judgment_scheme_statements(program, text, &s)) {
        TcFormationStep step = {.stated = s.stated, .nstated = s.nstated, .rule = rule,
                                .values = names, .nvalues = info->telescope ? text->parameters : 0};
        uint64_t work = 1u << 22;
        kept = judgment_ask(sites, &step, &work) == TR_ADMITTED;
        if (kept && !terms->failed && !tc_free_atoms_met(terms)) info->sorts = SORTS_KEPT;
    }
    tc_closed_free(s.closed);
    free(s.stated);
    free(names);
    if (info->sorts != SORTS_KEPT && tc_memory_short()) info->sorts = SORTS_USED_ONCE;   /* not decided yet */
    return info->sorts == SORTS_KEPT;
}

/* Whether the steps by this inference to answers for formed questions need no check. An operation without a declaration
 * is never admitted, so for a marked inference nothing changes when a session declares more of them. An unknown with a
 * declared sort takes no free atom that the outermost question does not have. This is no matter of sorts, and there are
 * no marks once an atom has been met. */
static bool judgment_keeps_sorts(void *data, size_t rule) {
    JudgmentSites *sites = data;
    const TcJudgments *program = sites->program;
    if (rule >= program->nrules || !program->first_order || tc_free_atoms_met(sites->formation.terms)) return false;
    JudgmentSorts *sorts = &program->rule_info[rule].sorts;
    if (*sorts == SORTS_NOT_USED) { /* to look at its text costs more than to check one step */
        *sorts = SORTS_USED_ONCE;
        return false;
    }
    return *sorts == SORTS_KEPT || (*sorts == SORTS_USED_ONCE && judgment_text_keeps_sorts(sites, rule));
}

#include "tcalc_computed.inc"
#include "tcalc_finite_parameters.inc"

static tr_verdict judgment_domain(void *data, size_t rule, const tr_state *world, const tr_term *locals, uint32_t before,
                                  size_t *work, TcTerm *sort);
static tr_verdict judgment_candidate(void *data, size_t index, TcTerm sort, bool contextual, size_t *work, tr_term *closed);
static tr_verdict judgment_some_value(void *data, TcTerm sort, size_t *work, tr_term *closed);
static tr_verdict judgment_finite_values(void *data, TcTerm sort, tr_term parent, uint32_t field,
                                          size_t *work, tr_term *all) {
    JudgmentSites *sites = data;
    ProgramView local = *sites->formation.program;
    local.question_input = sites->question;
    local.question_output = 0;
    TcTerms *terms = sites->formation.terms;
    tr_ctx *context = sites->program->context;
    /* A question can supply a structured value for a rule variable.
     * A quoted constructor is represented by a tuple whose first item
     * is the head. The declared ports start at the following item. */
    if (!sort) {
        if (!parent || !field || tr_term_kind(context, parent) != TR_APP) return TR_NO_VERDICT;
        TcTerm head = tr_term_arg(context, parent, 0);
        if (tr_term_kind(context, head) != TR_STRING) return TR_NO_VERDICT;
        const TcContextPort *port = tc_port(&local, tr_value_written(context, head), field - 1, true);
        if (!port) return TR_NO_VERDICT;
        sort = port->sort;
    }
    TcTerm xs;
    uint64_t remaining = *work;
    TcDecision status = tc_finite_terms(terms, &local, &sites->proposals, sort, &xs, &remaining);
    *work = (size_t)remaining;
    if (status != TC_DECIDED_ADMITTED) return judgment_formed(terms, status, remaining);
    uint32_t count = tc_length(terms, xs);
    if (count > *work) return TR_BUDGET_EXHAUSTED;
    *work -= count;
    tr_term *items = judgment_room(terms, count, sizeof *items);
    bool ok = items != NULL;
    for (uint32_t i = 0; ok && i < count; ++i)
        ok = (items[i] = tr_term_of(context, tc_item(terms, xs, i))) != TR_NONE;
    *all = ok ? tr_app(context, tr_symbol(context, "arguments", count), items) : TR_NONE;
    free(items);
    return *all ? TR_ADMITTED : TR_NO_VERDICT;
}

static void judgment_restart_values(void *data) {
    JudgmentSites *sites = data;
    tc_term_supply_free(sites->proposals);
    sites->proposals = NULL;
}

static const TcArgumentStream judgment_values = {
    .domain = judgment_domain, .at = judgment_candidate, .some = judgment_some_value,
    .finite = judgment_finite_values, .restart = judgment_restart_values};

static TcInputViews judgment_views(JudgmentSites *sites, bool in_order) {
    TcJudgments *program = sites->program;
    TcInputViews views = {.data = sites, .computation = (uint32_t)program->nmodes, .sorts = judgment_sorts,
                          .parameter_sorts = judgment_parameter_sorts, .held = sites->set ? judgment_held : NULL,
                          .step_by_step = sites->formation.how && sites->formation.how->shortcuts != TC_SHORTCUTS_TAKEN,
                          .lines = program->nlines, .only_cited = judgment_only_cited,
                          .deeper = judgment_premise_deeper, .lists_ends = true, .values = judgment_values};
    if (program->value_terms) {
        views.value_of = judgment_value_of;
        views.regroups = &program->open_collections;
        views.written = program->written;
        views.grouped = judgment_grouped;
        views.next = judgment_next_view;
        views.close = judgment_matches_close;
        views.alone = judgment_alone;
    }
    if (program->every_instance || judgment_schematic(program, sites->formation.terms))
        views.apart = judgment_apart;
    else if ((views.apart_at = sites->instances_at)) views.apart = judgment_apart;
    if (program->check_formation) {
        views.cover = judgment_cover;
        views.asks = judgment_asks;
        views.binds = judgment_binds;
        views.asks_nothing = tc_expression(sites->formation.terms, NULL, 0);
        if (views.asks_nothing && !views.step_by_step) views.keeps_sorts = judgment_keeps_sorts;
    }
    views.nothing = tr_const(program->context, "arguments");
    if (program->first_answers) {
        uint64_t again = sites->formation.how ? sites->formation.how->again : 0;
        views.first = judgment_wants_first;
        views.again = again < SIZE_MAX ? (size_t)again : SIZE_MAX;
    }
    if (program->allowances && !in_order) views.allowance = judgment_allowance;
    if (program->ncomputed) {
        views.computed = judgment_computed;
        views.computes = judgment_computes;
    }
    views.own_names = true;
    views.room = sites->room;
    if (!views.step_by_step) views.index = sites->index;
    /* Once a free atom has been met, the outermost question decides where
     * it can stand. First answers can also observe the order of alternatives.
     * A different schedule must neither borrow nor save a kept answer. */
    if (views.index && !in_order && !tc_free_atoms_met(sites->formation.terms)) views.edition = sites->edition;
    return views;
}

/* Filter an unsupported rule instance before the answer table chooses
 * its representative. A later rule can prove the same output uniformly.
 * Typed replay checks the complete prefix with its supplied rule table. */
static tr_verdict judgment_premise_allowed(const tc_call_evidence *node, size_t *work, const void *data) {
    const JudgmentSites *sites = data;
    (void)work;
    if (node->judgment == sites->program->nmodes) return TR_ADMITTED;
    return judgment_structural_body(sites->program, sites->formation.terms, sites->formation.program,
                                    sites->rules, sites->count, node, 1, true, false);
}

static tc_call_formation judgment_formation_checks(const JudgmentSites *sites) {
    if (!sites->program->check_formation || !judgment_schematic(sites->program, sites->formation.terms))
        return (tc_call_formation){0};
    return (tc_call_formation){.data = sites, .formed = judgment_premise_allowed};
}

/* The proof of a lemma uses a sequent that it assumes at any values of its
 * names, and there under more assumptions. So the step that is given for this
 * sequent, with all that it rests on, has to hold at all values of its names,
 * as a lemma does. Marks these steps, if there are any. */
static bool judgment_mark_instances(const TcJudgments *program, TcTerms *terms, const tc_call_rule *rules,
                                    const tc_call_evidence *proof, size_t count, bool **marked) {
    bool *marks = NULL;
    for (size_t i = program->nlines ? count : 0; i--;) {
        const tc_call_evidence *node = &proof[i];
        const JudgmentLemma *line = node->assumed ? NULL : judgment_line_at(program, node->rule);
        const tc_call_rule *lemma = line && line->only_cited && line->sequents ? &rules[node->rule] : NULL;
        bool whole = marks && marks[i];
        if (!whole && !lemma) continue;
        if (!marks && !(marks = judgment_room(terms, count, sizeof(*marks)))) return false;
        for (size_t p = 0; p < node->nparents; ++p) {
            const tc_call_goal *goal = lemma && p < lemma->ngoals ? &lemma->goals[p] : NULL;
            if (node->parents[p] && node->parents[p] <= i && (whole || (goal && goal->as.call.nscope)))
                marks[node->parents[p] - 1] = true;
        }
    }
    *marked = marks;
    return true;
}

/* The question is that of the values that the search has chosen, or zero. The proof can use the inferences that `over`
 * has at this moment. */
static tr_verdict judgment_replay_typed(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                       const TcInterpretation *how, TcTerm question, const tr_state *frame,
                                       const JudgmentSites *over, const tc_call_evidence *proof, tc_contexts *table,
                                       const tc_context *const *contexts, TcNumberSet *const *names, size_t count,
                                       const tc_assumption *scope, size_t nscope, uint64_t *budget,
                                       JudgmentReading *reading) {
    tc_replay_observer observer = {0};
    if (reading && !reading->checked) {
        reading->count = count;
        reading->observations.instances = judgment_room(terms, count, sizeof(*reading->observations.instances));
        if (program->computations) reading->computations = judgment_room(terms, count, sizeof(*reading->computations));
        if (!reading->observations.instances || (program->computations && !reading->computations)) return TR_NO_VERDICT;
        observer = (tc_replay_observer){.observe = judgment_record_instance, .data = &reading->observations,
            .premise = program->premise_scopes ? judgment_record_premise : NULL};
    }
    const tc_call_rule *rules = over->rules;
    size_t nsites = over->count;
    JudgmentSites sites = {.rules = rules, .count = nsites, .index = over->index, .room = over->room, .program = program,
                           .formation = {terms, formation, how}, .question = question};
    JudgmentReplay replay = {rules, program->context, proof, reading ? reading->computations : NULL,
                              program->computation_citations, program->computation_occurrences,
                              program->computation_selections, program->computation_constructors};
    size_t work = (size_t)*budget;
    tr_verdict status = TR_ADMITTED;
    bool *marked = NULL;
    if (!program->every_instance && !judgment_mark_instances(program, terms, rules, proof, count, &marked)) return TR_NO_VERDICT;
    for (size_t i = 0; marked && status == TR_ADMITTED && i < count; ++i)
        if (marked[i]) status = judgment_structural_body(program, terms, formation, rules, nsites, &proof[i], 1, true, true);
    sites.instances_at = marked;
    TcInputViews views = judgment_views(&sites, false);
    if (reading && reading->checked) {
        sites.checked = reading->checked;
        views.checked_absence = judgment_record_absence;
    }
    if (status == TR_ADMITTED)
        status = tc_replay_with_views(frame, rules, nsites, proof, table, contexts, names, count, scope, nscope,
                          tc_set_providers, tc_set_nproviders, judgment_replay_computation,
                          &replay, &work, &observer, views, true);
    free(marked);
    *budget = work;
    judgment_asking_free(&sites.asking);
    finite_signature_close(sites.finite);
    if (status == TR_ADMITTED && count > 1 && judgment_schematic(program, terms))
        status = judgment_structural_body(program, terms, formation, rules, nsites, proof, count - 1, true, false);
    return status;
}

static TcTerm judgment_free_context(TcJudgments *program, TcTerms *terms, tr_term input, tr_term output,
                                     const tc_assumption *context, size_t count);

static tr_verdict judgment_prepare_lemmas(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                          const TcInterpretation *how, JudgmentSites *over, uint64_t budget,
                                          JudgmentReading *definitions, FILE *out) {
    tc_call_rule *rules = over->owned_rules;
    tr_state *frame = tr_state_new(program->context);
    if (!frame) return TR_NO_VERDICT;
    tc_memory_reserve();   /* an earlier operation can have used it up */
    tr_verdict outcome = TR_ADMITTED;
    for (size_t i = 0; i < program->nlemmas; ++i) {
        JudgmentLemma *lemma = &program->lemmas[i];
        const char *declaration = lemma->parameter ? "parameter" : "lemma";
        /* Its body can use the free names of its own sequent. The sequent
         * would not say that the lemma needs another one. */
        ProgramView own = *formation;
        own.question_input = judgment_free_context(program, terms, lemma->conclusion.input, lemma->conclusion.output,
                                                   lemma->context, lemma->ncontext);
        own.question_output = 0;
        own.reading_witness = true;
        if (!own.question_input) { outcome = TR_NO_VERDICT; break; }
        tr_verdict structural = judgment_structural_body(program, terms, &own, rules, over->count,
                                                          lemma->body, lemma->count, false, false);
        if (structural != TR_ADMITTED && !terms->failed) {
            if (out) fprintf(out, "(%s %s %s)\n", declaration, lemma->name,
                             structural == TR_NO_VERDICT ? "needs-obligations" : "invalid");
            outcome = structural;
            break;
        }
        tr_verdict verdict = TR_REFUSED;
        if (judgment_open_context(program->context, lemma->context, lemma->ncontext, 0)) {
            if (lemma->body) {
                verdict = judgment_replay_typed(program, terms, &own, how, 0, frame, over, lemma->body,
                            program->contexts, lemma->body_contexts, NULL, lemma->count, lemma->context, lemma->ncontext,
                            &budget, definitions ? &definitions[i] : NULL);
            } else {
                JudgmentContext context = {program->context, lemma->context, lemma->ncontext};
                tc_assumption claim = {.judgment = lemma->conclusion.mode, .input = lemma->conclusion.input,
                                       .output = lemma->conclusion.output};
                JudgmentSites assumed = {.program = program, .formation = {terms, &own, NULL}};
                if (tr_term_visit_names(program->context, claim.input, 0, judgment_declared_name, &context) &&
                    tr_term_visit_names(program->context, claim.output, 0, judgment_declared_name, &context))
                    verdict = judgment_sequent_formed(&assumed, lemma->context, lemma->ncontext, &claim, &budget);
                judgment_asking_free(&assumed.asking);
            }
        }
        /* whatever was found: the table lacks a term, or a step has found no memory */
        if (terms->failed || (verdict != TR_ADMITTED && tc_memory_short())) verdict = TR_BUDGET_EXHAUSTED;
        if (verdict == TR_ADMITTED) {
            /* The proof of a parameter that has none here can use its hypotheses anywhere. */
            lemma->deeper = UINT64_MAX;
            if ((!lemma->body || judgment_uses_deeper(program, rules, lemma->body, lemma->count, lemma->context,
                                                      lemma->ncontext, &lemma->deeper)) &&
                judgment_lemma_rule(program, terms, lemma, (uint32_t)(program->nmodes + 1 + i), &rules[over->count])) {
                ++over->count;
                if (out) fprintf(out, "(%s %s %s)\n", declaration, lemma->name, lemma->body ? "checked" : "assumed");
                continue;
            }
            verdict = tc_memory_short() || terms->failed ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
        }
        const char *value = verdict == TR_REFUSED ? "invalid" : verdict == TR_BUDGET_EXHAUSTED ? "incomplete" : "undecided";
        if (out) {
            fprintf(out, "(%s %s %s)\n", declaration, lemma->name, value);
            judgment_write_limit(out, program->context, verdict, false);
        }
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
    TcTerm *values = capacity <= 8 ? small : judgment_room(terms, capacity, sizeof(*values));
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

/* Whether two terms of a judgment have the same value. */
static tr_verdict judgment_agree(TcJudgments *program, tr_term a, tr_term b, uint64_t *budget) {
    if (a == b) return TR_ADMITTED;
    tr_verdict status = judgment_term_value(program, &a, budget);
    if (status == TR_ADMITTED) status = judgment_term_value(program, &b, budget);
    return status != TR_ADMITTED ? status : a == b ? TR_ADMITTED : TR_REFUSED;
}

/* The question of a proof with its endpoints formed. They then have no reduced
 * application, and their collections are in order. */
static tr_verdict judgment_formed_question(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                           tr_term *input, uint64_t *budget) {
    TcTerm arguments = tr_operand_written(program->context, *input);
    TcGoal goal;
    if (!arguments || !judgment_exact_goal(terms, arguments, &goal)) return TR_REFUSED;
    TcDecision formed = tc_form_goal(terms, formation, &goal, (TcOpenScope){0}, budget);
    if (formed != TC_DECIDED_ADMITTED) return judgment_formed(terms, formed, *budget);
    *input = judgment_arguments_of_goal(terms, program->context, goal);
    return *input ? TR_ADMITTED : TR_NO_VERDICT;
}

/* The check of a derivation that is given, and what it says. False if memory ran out or this could not be written. */
static bool judgment_replay(TcJudgments *program, TcProgram *store, ProgramView *formation,
                            const JudgmentSites *over, const TcJudgmentStore *host, JudgmentEntry *entry,
                            const TcInterpretation *how, const JudgmentReading *definitions, FILE *out) {
    uint64_t initial = how->budget, budget = initial;
    tr_verdict status = TR_REFUSED;
    bool stale = false;
    JudgmentReading reading = {0};
    TcTerms *terms = tc_program_terms(store);
    const tc_call_evidence *root = &program->receipt[program->nreceipt - 1];
    const JudgmentMode *mode = judgment_interface(program, root->judgment);
    const JudgmentConclusion *expected = &program->expected_root;
    bool matches = !expected->input;
    if (!matches && root->judgment == expected->mode) {
        tr_verdict agree = judgment_agree(program, root->output, expected->output, &budget);
        if (agree == TR_ADMITTED) agree = judgment_agree(program, root->input, expected->input, &budget);
        matches = agree == TR_ADMITTED;
        if (!matches) status = agree;
    }
    if (!matches && status == TR_REFUSED && root->judgment == expected->mode && root->output == expected->output) {
        /* A computed proof answers the formed question. Its endpoints
         * can have reduced applications that were present in the request.
         * The rule, scope, direction and data ports remain exact. */
        if (program->proof_question && root->judgment == program->nmodes) {
            tr_term asked = expected->input, proved = root->input;
            tr_verdict formed = judgment_formed_question(program, terms, formation, &asked, &budget);
            if (formed == TR_ADMITTED) formed = judgment_formed_question(program, terms, formation, &proved, &budget);
            matches = formed == TR_ADMITTED && asked == proved;
            if (formed != TR_ADMITTED) status = formed;
        }
    }
    if (program->unavailable_point) status = TR_NO_VERDICT;
    else if (matches && mode && !mode->provider && !mode->command) {
        formation->question_input = judgment_free_context(program, terms, root->input, root->output,
                                                          program->receipt_context, program->nreceipt_context);
        formation->question_output = 0;
        formation->reading_witness = true;
        if (!formation->question_input ||
            !judgment_state(program, store, host, over->set != NULL, entry)) status = TR_NO_VERDICT;
        else {
            if (program->open_receipt)
                status = judgment_open_context(program->context, program->receipt_context, program->nreceipt_context,
                                                tr_names(entry->frame)) ? TR_ADMITTED : TR_REFUSED;
            else if (root->judgment == program->nmodes) status = TR_ADMITTED; /* typed replay checks both endpoints */
            else status = judgment_formation(program, terms, formation, mode, root->input, root->output, NULL, &budget);
            if (status == TR_ADMITTED)
                status = judgment_replay_typed(program, terms, formation, how, 0, entry->frame, over,
                            program->receipt, program->contexts, program->receipt_contexts, NULL, program->nreceipt,
                            program->receipt_context, program->nreceipt_context,
                            &budget, program->instances ? &reading : NULL);
            stale = host && host->revision && host->revision(host->ops.store) != entry->revision;
        }
    }
    if (terms->failed) {
        judgment_reading_free(&reading);
        return false;
    }
    if (program->proof_question) {
        if (program->read_question && !stale && status == TR_ADMITTED) {
            TcProofSlice slice = {.nodes = program->receipt, .count = program->nreceipt};
            if (!judgment_write_derivation(out, program->assumptions ? "(conditional-proof-reading " : "(proof-reading ",
                                           program, terms, &slice, program->shared_receipt)) {
                judgment_reading_free(&reading);
                return false;
            }
            fputs(")\n", out);
        }
        judgment_proof_status(out, program, status, stale, true, initial - budget);
        return true;
    }
    ReceiptTerms numbered = {.context = program->context};
    const ReceiptTerms *cited = NULL;
    if (!stale && status == TR_ADMITTED && program->shared_receipt) {
        bool ok = receipt_cite_nodes(program, &numbered, root, 1, false) &&
                  (!program->instances || receipt_cite_reading(program, &numbered, program->receipt, &reading));
        for (size_t i = 0; ok && program->definitions && definitions && i < program->nlemmas; ++i)
            ok = receipt_cite_reading(program, &numbered, program->lemmas[i].body, &definitions[i]);
        if (!ok) {
            receipt_free(&numbered);
            judgment_reading_free(&reading);
            return false;
        }
        cited = &numbered;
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
    judgment_write_limit(out, program->context, stale ? TR_NO_VERDICT : status, false);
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
    return true;
}

static void judgment_free_readings(JudgmentReading *readings, size_t count) {
    for (size_t i = 0; readings && i < count; ++i) judgment_reading_free(&readings[i]);
    free(readings);
}

/* The parameters of an inference by themselves. A search and a replay with
 * the view `judgment_asks` check them with the rest of the step. */
static tr_verdict judgment_parameters_formed(const void *data, size_t rule,
                                              const tc_assumption *context, size_t ncontext,
                                              const tr_term *values, uint32_t count, size_t *work) {
    const JudgmentSites *sites = data;
    TcInferredScope scope = {0};
    uint64_t remaining = *work;
    TcDecision status = judgment_bindings(sites->formation.terms, sites->program->context, sites->formation.program,
                                          context, ncontext, &scope, &remaining);
    tr_verdict result = status == TC_DECIDED_ADMITTED ?
        judgment_values_formed(sites, rule, values, count, &scope, &remaining) :
        judgment_formed(sites->formation.terms, status, remaining);
    free(scope.entry);
    *work = (size_t)remaining;
    return result;
}

/* A positive query can also need an intermediate term when it asks
 * for a set of outputs. A closed target is only an early stopping test.
 * A command must never speculate about an effect. */
static bool judgment_enumerates(const TcJudgments *program, JudgmentQuery query) {
    const JudgmentMode *mode = judgment_interface(program, query.mode);
    return !mode->command && (program->check_formation || mode->sorts || mode->telescope);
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
    if (rule >= sites->count || before >= sites->rules[rule].parameters) return TR_NO_VERDICT;
    TcTerm type = judgment_parameter_telescope(program, rule, sites->rules[rule].parameters);
    if (!type) return TR_ADMITTED;
    if (*work < before) return TR_BUDGET_EXHAUSTED;
    TcTerm small[16];
    TcTerm *prefix = before <= 16 ? small : judgment_room(terms, before, sizeof(*prefix));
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
        result = status == TC_DECIDED_DECLINED ? TR_NO_VERDICT : judgment_formed(terms, status, remaining);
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
    if (status != TC_DECIDED_ADMITTED) return judgment_formed(sites->formation.terms, status, remaining);
    /* The grammar writes a set in every order of its members. Only its value
     * is an argument, which has a place of its own. */
    tr_term written = tr_term_of(context, value);
    *closed = written;
    tr_verdict found = written ? judgment_value_of(sites, closed, work) : TR_NO_VERDICT;
    return found == TR_ADMITTED && *closed != written ? TR_REFUSED : found;
}

static tr_verdict judgment_some_value(void *data, TcTerm sort, size_t *work, tr_term *closed) {
    JudgmentSites *sites = data;
    ProgramView local = *sites->formation.program;
    local.question_input = sites->question;
    local.question_output = 0;
    TcTerm value;
    uint64_t remaining = *work;
    TcDecision status = tc_some_term(sites->formation.terms, &local, &sites->proposals, sort, &value, &remaining);
    *work = (size_t)remaining;
    if (status != TC_DECIDED_ADMITTED) return judgment_formed(sites->formation.terms, status, remaining);
    *closed = tr_term_of(sites->program->context, value);
    return *closed ? TR_ADMITTED : TR_NO_VERDICT;
}

/* The question whose free atoms the values can use that the search chooses.
 * Zero for a search that chooses none. */
static bool judgment_chosen_atoms(TcJudgments *program, TcTerms *terms, JudgmentQuery query, TcTerm *question) {
    *question = 0;
    if (!query.candidates && !query.unknowns && !judgment_enumerates(program, query)) return true;
    *question = judgment_free_context(program, terms, query.input, query.expected, query.context, query.ncontext);
    return *question != 0;
}

/* Whether the answers are derivations of a ranked family. */
static bool judgment_ranked(const TcJudgments *program, const JudgmentQuery *query) {
    return query->rank || (program->listing.source && tc_observe_proofs(program->listing.observation));
}

/* The search has checked each step of its derivations. One of a ranked
 * family joins steps of several, and one with parameters has to hold for
 * all their values: these two are checked as a whole. */
static bool judgment_checked_whole(const TcJudgments *program, const TcTerms *terms, const JudgmentQuery *query) {
    return judgment_ranked(program, query) || judgment_schematic(program, terms);
}

static tc_query_cursor *judgment_open_search(tr_state *frame, JudgmentSites *sites, JudgmentQuery query,
                                              size_t budget, const tc_call_reader *reader,
                                              const tc_call_provider *providers, size_t nproviders,
                                              bool (*current)(void *)) {
    bool generate = judgment_enumerates(sites->program, query);
    if (!judgment_chosen_atoms(sites->program, sites->formation.terms, query, &sites->question)) return NULL;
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
    TcInputViews views = judgment_views(sites, query.in_order);
    views.own_names = query.own_names;
    /* A strategy belongs to the entry point. Explicit suggestions,
     * schematic inputs and ranked derivations retain their own search. */
    views.supplied_first = !query.candidates && !query.unknowns && !query.rank &&
                           judgment_interface(sites->program, query.mode)->supplied_first;
    views.unknowns = query.unknowns;
    views.expected = query.unknowns ? query.expected : TR_NONE;
    views.refused = query.refused;
    views.only_answers = query.only_answers && !query.refused &&
                         !judgment_checked_whole(sites->program, sites->formation.terms, &query);
    views.by_inferences = judgment_beyond_numbers(sites, query.mode, query.expected);
    if (query.rank || tc_observe_proofs(sites->program->listing.observation)) {
        /* Each derivation counts, also of the questions inside. */
        views.every_derivation = true;
        views.nothing = TR_NONE;
        views.first = NULL;
    }
    /* Each query has its own support, even when the rules and
     * their judgment index are reused by the next query. */
    judgment_restart_values(sites);
    tc_query_cursor *cursor = tc_query_open_views(frame, sites->rules, sites->count, query.mode,
        query.input, query.context, query.ncontext, budget, reader, providers, nproviders, current, offered, views);
    if (!cursor) return NULL;
    if (generate) tc_query_enumerate_arguments(cursor, query.unknowns ? TR_NONE : query.expected,
                                               judgment_values, sites);
    else if (!offered.derivations && !query.unknowns) tc_query_expect(cursor, query.expected);
    return cursor;
}

static void judgment_sites_close(JudgmentSites *sites) {
    judgment_asking_free(&sites->asking);
    tc_term_supply_free(sites->proposals);
    finite_signature_close(sites->finite);
    for (size_t i = sites->first_owned_goals; i < sites->count; ++i)
        free((void *)sites->owned_rules[i].goals);
    tc_inference_index_free(sites->index);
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
                               .index = tc_inference_index_new(), .edition = 1,
                               .declarations = TR_ADMITTED, .program = program, .formation = proof_view};
    if (!result->index) {
        judgment_sites_close(result);
        return false;
    }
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
        result->declarations = judgment_prepare_lemmas(program, terms, proof_view.program, proof_view.how, result,
                                                        budget, definitions, out);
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
    if (query.unknowns) return TR_ADMITTED;   /* each answer is looked at */
    if (judgment_listing(program, query.mode, query.input)) {
        TcInferredScope opened = {0};
        TcDecision status = tc_goal_scope(terms, formation, program->listing, &opened, remaining);
        free(opened.entry);
        return judgment_formed(terms, status, *remaining);
    }
    if (!query.open && query.mode < program->nmodes)
        return judgment_formation(program, terms, formation, &program->modes[query.mode], query.input,
                                  query.expected, NULL, remaining);
    JudgmentContext context = {program->context, query.context, query.ncontext};
    if (!judgment_open_context(program->context, query.context, query.ncontext, 0) ||
        !tr_term_visit_names(program->context, query.input, 0, judgment_declared_name, &context) ||
        !tr_term_visit_names(program->context, query.expected, 0, judgment_declared_name, &context))
        return TR_REFUSED;
    bool term = query.mode == JUDGMENT_BINDING;
    tc_assumption statement = {.judgment = query.mode, .input = query.input, .output = query.expected};
    JudgmentSites asked = {.program = program, .formation = {terms, formation, NULL}};
    tr_verdict status = judgment_sequent_formed(&asked, query.context, query.ncontext, term ? NULL : &statement, remaining);
    if (term && status == TR_ADMITTED) {
        TcTerm value = tr_value_written(program->context, query.input);
        TcTerm sort = tr_value_written(program->context, query.expected);
        TcDecision decision = value && sort ?
            tc_infer_formation(terms, formation, value, sort, &asked.asking.names, remaining) : TC_DECIDED_NO_MEMORY;
        status = judgment_formed(terms, decision, *remaining);
    }
    judgment_asking_free(&asked.asking);
    return status;
}

/* Single-worker opt-in TcTerms overlay region-drop wrapper around pure closed
 * input/statement formation checks. Pre-resolves tr_value_written on base while
 * base is mutable, then runs tc_infer_formation / tc_telescope_formed /
 * tc_goal_scope strictly inside a frozen-base scratch overlay so zero temporary
 * formation/beta terms pollute base. Propagates met_atoms and falls back to base
 * on OOM or tight-budget interruption. */
static tr_verdict judgment_check_input_region(TcJudgments *program, TcTerms *terms, TcTerms *overlay,
                                              const ProgramView *formation, JudgmentQuery query,
                                              uint64_t *remaining, TcRegionStats *stats) {
    if (!overlay || terms->digits || terms->base_nodes || program->unavailable_point)
        return judgment_check_input(program, terms, formation, query, remaining);

    if (judgment_listing(program, query.mode, query.input)) {
        uint64_t rem = *remaining;
        tc_terms_overlay_reset(overlay);
        tc_formation_clear_credit(overlay);
        TcInferredScope opened = {0};
        TcDecision status = tc_goal_scope(overlay, formation, program->listing, &opened, &rem);
        free(opened.entry);
        size_t dropped = overlay->nodes;
        bool failed = overlay->failed;
        if (tc_free_atoms_met(overlay)) tc_note_free_atoms_met(terms);
        tc_terms_overlay_reset(overlay);
        if (stats) {
            ++stats->calls;
            ++stats->resets;
            stats->nodes_dropped += dropped;
            if (dropped > stats->peak_nodes) stats->peak_nodes = dropped;
        }
        if (!failed && status != TC_DECIDED_NO_MEMORY && status != TC_DECIDED_INTERRUPTED) {
            *remaining = rem;
            return judgment_formed(terms, status, *remaining);
        }
        if (stats) ++stats->fallbacks;
        return judgment_check_input(program, terms, formation, query, remaining);
    }

    if (!query.open && query.mode < program->nmodes) {
        const JudgmentMode *mode = &program->modes[query.mode];
        if (!mode->telescope) {
            if (!mode->sorts) return TR_ADMITTED;
            TcTerm in_args = 0, out_args = 0;
            if (mode->inputs) {
                in_args = tr_value_written(program->context, query.input);
                if (!in_args) return TR_NO_VERDICT;
                if (tc_length(terms, in_args) != (uint64_t)mode->inputs + 1) return TR_REFUSED;
            }
            if (query.expected && mode->outputs) {
                out_args = tr_value_written(program->context, query.expected);
                if (!out_args) return TR_NO_VERDICT;
                if (tc_length(terms, out_args) != (uint64_t)mode->outputs + 1) return TR_REFUSED;
            }
            uint64_t rem = *remaining;
            tc_terms_overlay_reset(overlay);
            tc_formation_clear_credit(overlay);
            TcDecision status = TC_DECIDED_ADMITTED;
            for (uint32_t i = 0; status == TC_DECIDED_ADMITTED && i < mode->inputs; ++i)
                status = tc_infer_formation(overlay, formation, tc_item(overlay, in_args, i + 1),
                                            tc_item(overlay, mode->sorts, i + 1), NULL, &rem);
            if (status == TC_DECIDED_ADMITTED && out_args) {
                for (uint32_t i = 0; status == TC_DECIDED_ADMITTED && i < mode->outputs; ++i)
                    status = tc_infer_formation(overlay, formation, tc_item(overlay, out_args, i + 1),
                                                tc_item(overlay, mode->sorts, mode->inputs + i + 1), NULL, &rem);
            }
            size_t dropped = overlay->nodes;
            bool failed = overlay->failed;
            if (tc_free_atoms_met(overlay)) tc_note_free_atoms_met(terms);
            tc_terms_overlay_reset(overlay);
            if (stats) {
                ++stats->calls;
                ++stats->resets;
                stats->nodes_dropped += dropped;
                if (dropped > stats->peak_nodes) stats->peak_nodes = dropped;
            }
            if (!failed && status != TC_DECIDED_NO_MEMORY && status != TC_DECIDED_INTERRUPTED) {
                *remaining = rem;
                return judgment_formed(terms, status, *remaining);
            }
            if (stats) ++stats->fallbacks;
            return judgment_check_input(program, terms, formation, query, remaining);
        }

        TcTerm given = mode->inputs ? tr_value_written(program->context, query.input) : 0;
        TcTerm returned = query.expected && mode->outputs ? tr_value_written(program->context, query.expected) : 0;
        if ((mode->inputs && !given) || (query.expected && mode->outputs && !returned)) return TR_NO_VERDICT;
        if ((given && tc_length(terms, given) != (uint64_t)mode->inputs + 1) ||
            (returned && tc_length(terms, returned) != (uint64_t)mode->outputs + 1)) return TR_REFUSED;
        uint32_t count = mode->inputs + mode->outputs;
        TcTerm small[16];
        TcTerm *arguments = count <= 16 ? small : judgment_room(terms, count, sizeof(*arguments));
        if (!arguments) return TR_NO_VERDICT;
        for (uint32_t i = 0; i < count; ++i) {
            uint32_t position = judgment_port_position(terms, mode, i);
            arguments[i] = position < mode->inputs ? tc_item(terms, given, position + 1) :
                returned ? tc_item(terms, returned, position - mode->inputs + 1) : 0;
        }
        uint64_t rem = *remaining;
        tc_terms_overlay_reset(overlay);
        tc_formation_clear_credit(overlay);
        TcDecision status = tc_telescope_formed(overlay, formation, mode->telescope, arguments, count, NULL, &rem);
        if (arguments != small) free(arguments);
        size_t dropped = overlay->nodes;
        bool failed = overlay->failed;
        if (tc_free_atoms_met(overlay)) tc_note_free_atoms_met(terms);
        tc_terms_overlay_reset(overlay);
        if (stats) {
            ++stats->calls;
            ++stats->resets;
            stats->nodes_dropped += dropped;
            if (dropped > stats->peak_nodes) stats->peak_nodes = dropped;
        }
        if (!failed && status != TC_DECIDED_NO_MEMORY && status != TC_DECIDED_INTERRUPTED) {
            *remaining = rem;
            return judgment_formed(terms, status, *remaining);
        }
        if (stats) ++stats->fallbacks;
        return judgment_check_input(program, terms, formation, query, remaining);
    }

    return judgment_check_input(program, terms, formation, query, remaining);
}

static void judgment_write_refusal(FILE *out, bool command, const char *name, tr_verdict formed) {
    fprintf(out, "(%s %s %s)\n", command ? "fired" : "queried", name, formed == TR_REFUSED ? "refused" :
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
                                       const TcInterpretation *how, const tr_state *frame, const JudgmentReadView *view,
                                       const JudgmentSites *over, const TcProofSlice *slice,
                                       JudgmentQuery query, uint64_t *remaining, bool *stale) {
    JudgmentEntry entry = {0};
    if (view) {
        for (size_t i = 0; i < slice->count; ++i) {
            if (!slice->nodes[i].nreads && !slice->nodes[i].nabsences) continue;
            if (!judgment_view_current(view) || !judgment_entry(program, view->store, view->host, false, &entry) ||
                entry.revision != view->revision) {
                *stale = !judgment_view_current(view);
                judgment_entry_free(&entry);
                return TR_NO_VERDICT;
            }
            frame = entry.frame;
            break;
        }
    }
    TcTerm question;
    if (!judgment_chosen_atoms(program, terms, query, &question)) {
        judgment_entry_free(&entry);
        return TR_NO_VERDICT;
    }
    tc_contexts *written = slice->scopes.table ? NULL : tc_contexts_new(program->context);
    const tc_context **contexts = written ? tc_contexts_of(written, slice->nodes, slice->count) : slice->scopes.contexts;
    tr_verdict status = judgment_replay_typed(program, terms, formation, how, question, frame, over,
                                              slice->nodes, written ? written : slice->scopes.table, contexts,
                                              slice->scopes.names, slice->count, query.context, query.ncontext,
                                              remaining, NULL);
    if (written) {
        free(contexts);
        tc_contexts_free(written);
    }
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
    const TcDerivationScopes *scopes; /* of the report's own steps */
    size_t **blocks;
    size_t roots, nodes;
    const char *extent;
    bool cut; /* the question is answered, and a limit has ended the search for its other derivations */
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
                                  const TcInterpretation *how, JudgmentQuery query, const tr_state *frame,
                                  uint64_t *remaining,
                                  tc_call_report *result, const TcDerivationScopes *scopes, const JudgmentSites *over,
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
    bool ranked = judgment_ranked(program, &query), replay = judgment_checked_whole(program, terms, &query);
    if (ranked) selection->extent = "pending";
    else { *out = *result; out->nanswers = 0; selection->scopes = scopes; }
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
            if (query.expected && !query.unknowns && reply->output != query.expected) continue;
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
                } else if (replay && !judgment_slice(result, scopes, root, &slice)) return false;
                tr_verdict formed = replay ?
                    judgment_check_slice(program, terms, formation, how, frame, view, over,
                                         &slice, query, remaining, stale) : TR_ADMITTED;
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
    } else if (query.expected && !query.unknowns) {
        selection->cut = answered && query.derive && !ranked &&
                         (unchecked == TR_BUDGET_EXHAUSTED || observed == TR_BUDGET_EXHAUSTED);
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
    if (!judgment_slice(result, NULL, root, &slice)) return false;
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
    if (ok) ok = judgment_write_derivation(out, "", program, terms, &slice, false);
    if (listing.source && ok)
        fputs(edge ? (compatible ? ")))" : "))") : ")", out);
    if (ok) fputc('\n', out);
    tc_proof_slice_free(&slice);
    return ok && !ferror(out);
}

/* The numbers of the steps on which the answers rest, in the order in which
 * they were found. The others have none: which steps are found besides depends
 * on the way that the search has taken. */
static size_t *judgment_listed_steps(TcTerms *terms, const tc_call_report *result) {
    size_t *number = judgment_room(terms, result->nevidence + 1, sizeof *number), count = 0;
    if (!number) return NULL;
    for (size_t i = 0; i < result->nanswers; ++i) number[result->answers[i]] = 1;
    for (size_t j = result->nevidence; j; --j) {
        const tc_call_evidence *step = &result->evidence[j - 1];
        for (size_t k = 0; number[j] && k < step->nparents; ++k) number[step->parents[k]] = 1;
    }
    for (size_t j = 1; j <= result->nevidence; ++j) if (number[j]) number[j] = ++count;
    return number;
}

/* The number of a step. With names it is (STEP NAME ...): the names of that
 * step, in their order, stand for these names of the step that cites it. */
static void judgment_print_citation(FILE *out, size_t number, const TcDerivationScopes *scopes, size_t at, size_t port) {
    TcNumberSet names = tc_cited_names(scopes, at, port);
    if (!names) { fprintf(out, " %zu", number); return; }
    const TcNumbers *numbers = tc_contexts_numbers(scopes->table);
    fprintf(out, " (%zu", number);
    for (uint32_t i = 0, count = tc_numbers_count(numbers, names); i < count; ++i)
        fprintf(out, " %" PRIu32, tc_numbers_at(numbers, names, i));
    fputc(')', out);
}

/* What the unknowns of the question are in this answer, and what the names stand for that are left in it: each for
 * every value of its sort. */
static void judgment_print_instance(FILE *out, const TcJudgments *program, const TcTerms *terms, JudgmentQuery query,
                                    const TcDerivationScopes *scopes, const tc_call_evidence *reply, size_t answer) {
    tr_ctx *context = program->context;
    if (query.unknowns && scopes && answer < scopes->nasked) {
        fputs(" (instance", out);
        for (uint32_t i = 0; i < query.unknowns; ++i) {
            size_t length;
            const char *name = tr_term_string(context, tr_term_arg(context, query.asked, i), &length);
            fprintf(out, " (%.*s ", (int)length, name);
            judgment_print_term(out, context, tr_term_arg(context, scopes->asked[answer], i));
            fputc(')', out);
        }
        fputc(')', out);
    }
    size_t named = 0;
    for (size_t i = 0; i < reply->ncontext; ++i) {
        const tc_assumption *fact = &reply->context[i];
        bool given = fact->family != JUDGMENT_BINDING;
        for (size_t k = 0; !given && k < query.ncontext; ++k)
            given = query.context[k].family == JUDGMENT_BINDING && query.context[k].input == fact->input;
        if (given) continue;
        fputs(named++ ? " " : " (context ", out);
        judgment_print_context_entry(out, program, terms, fact, NULL);
    }
    if (named) fputc(')', out);
}

static bool judgment_print_result(TcJudgments *program, TcTerms *terms, JudgmentQuery query,
                                  const JudgmentSelection *selection,
                                  const tc_call_rule *rules, bool stale, uint64_t used, FILE *out) {
    const tc_call_report *result = &selection->view;
    if (terms->failed) return false;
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
    size_t *number = judgment_listed_steps(terms, result);
    if (!number) return false;
    for (size_t j = 0; j < result->nanswers; ++j) {
        const tc_call_evidence *reply = &result->evidence[result->answers[j] - 1];
        TcProofSlice slice = {0};
        TcSpelling labels = query.shared ? 0 :
            judgment_answer_names(terms, program, result, selection->scopes, j, query.input_names);
        if (terms->failed || (query.derive && !judgment_slice(result, NULL, result->answers[j], &slice))) {
            free(number);
            return false;
        }
        fprintf(out, "(answer %s ", name);
        if (query.shared) fprintf(out, "(root %zu))\n", slice.count);
        else {
            judgment_print_value(terms, program, reply->output, labels, out);
            judgment_print_instance(out, program, terms, query, selection->scopes, reply, j);
            fprintf(out, " (evidence %zu))\n", number[result->answers[j]]);
        }
        bool written = !query.derive || (judgment_write_derivation(out, "", program, terms, &slice, query.shared) &&
                                         fputc('\n', out) != EOF);
        tc_proof_slice_free(&slice);
        if (!written) {   /* and so no verdict on what is not whole */
            free(number);
            return false;
        }
    }
    if (query.rank)
        fprintf(out, "(proofs %s %s (rank %zu) (count %zu))\n", name,
                stale ? "stale" : selection->extent, query.rank, result->nanswers);
    for (size_t j = 0; !query.shared && j < result->nevidence; ++j) {
        if (!number[j + 1]) continue;
        const tc_call_evidence *proof = &result->evidence[j];
        const JudgmentLemma *lemma = judgment_lemma_at(program, proof->judgment);
        const JudgmentLemma *line = proof->assumed || proof->produced ? NULL : judgment_line_at(program, proof->rule);
        const char *label = "assumption";
        if (!proof->assumed) {
            if (proof->rule == TC_CALL_COMPUTED) label = "computed";
            else if (proof->produced) label = judgment_name(program, proof->judgment);
            else if (line) label = "";
            else if (lemma) label = lemma->name;
            else if (proof->rule < program->nrules) label = program->rule_info[proof->rule].label;
            else label = ((const JudgmentLemma *)rules[proof->rule].origin)->name;
        }
        fprintf(out, "(evidence %zu %s", number[j + 1], label);
        if (line) judgment_print_term(out, program->context, tr_term_of(program->context, line->label));
        fputs(" (parents", out);
        for (size_t k = 0; k < proof->nparents; ++k)
            judgment_print_citation(out, number[proof->parents[k]], selection->scopes, j, k);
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
    free(number);
    tr_verdict observed = result->verdict;
    const char *status = stale ? "stale"
                       : observed == TR_ADMITTED ? (publish ? "published" : "answered")
                       : observed == TR_REFUSED ? "refused"
                       : observed == TR_BUDGET_EXHAUSTED ? "incomplete" : "undecided";
    fprintf(out, "(%s %s %s)\n", publish ? "fired" : "queried", name, status);
    /* The list of derivations can be incomplete although the question is answered. The line `proofs` says so itself. */
    bool part = selection->cut || (query.rank && !strcmp(selection->extent, "incomplete"));
    judgment_write_limit(out, program->context, stale ? TR_NO_VERDICT : part ? TR_BUDGET_EXHAUSTED : observed,
                         selection->cut);
    return !ferror(out);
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
    free(view->first.slots);
    *view = (JudgmentReadView){0};
}

static bool judgment_view_take(void *reader, TcOccurrence handle) {
    JudgmentReadView *view = reader;
    JudgmentPosting *postings = view->postings;
    size_t at = (size_t)handle;
    if (postings[at].end == judgment_copies_before(postings, at)) return false;
    for (; at < view->seen; ++at) --postings[at].end;
    return true;
}

/* A view that a finished read left follows the store to its present
 * revision. */
static bool judgment_view_follow(JudgmentReadView *view) {
    const TcJudgmentStore *host = view->host;
    if (view->collections != view->terms->collections) return false;
    uint64_t revision = host->revision(host->ops.store);
    if (!judgment_follow(host, view->revision, revision, view->seen, judgment_view_take, view)) return false;
    view->revision = revision;
    return true;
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
    TcDerivationScopes scopes;
    JudgmentSelection selected;
    const JudgmentSites *over;  /* its own sites, or those of the program */
    uint64_t remaining;
    tr_verdict formed;
    TcJudgmentReadStatus status;
    bool printed;
};

/* Both the batch driver and the external cursor enter here. A batch
 * borrows the sites it prepared for the whole program. An independent
 * cursor owns its sites, which remain valid until its last observation. */
static bool judgment_read_start(TcJudgmentRead *read, JudgmentSites *sites,
                                TcTerms *region_overlay, TcRegionStats *region_stats) {
    TcTerms *terms = read->borrow.view.terms;
    if (read->program->display) read->program->display->reads = &read->borrow.view.displays;
    read->over = sites;
    read->formed = sites->declarations;
    if (read->formed == TR_ADMITTED)
        read->formed = judgment_check_input_region(read->program, terms, region_overlay, &read->formation,
                                                   read->query, &read->remaining, region_stats);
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
        .host = &read->host, .store = store, .program = program, .context = program->context, .terms = terms,
        .revision = host->revision(host->ops.store), .collections = terms->collections,
        .set = how->store == TC_STORE_SET};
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
    read->program = read->borrow.view.program = program = &read->program_view;
    read->formation = *formation;
    JudgmentProof proof = {read->borrow.view.terms, &read->formation, &read->how};
    if (!judgment_sites_open(program, proof, how->budget, NULL, NULL, &read->sites)) {
        free(read);
        return NULL;
    }
    read->formation.proof_suggestions = program->suggestions;
    read->formation.proof_assumptions = program->assumptions;
    if (!judgment_read_start(read, &read->sites, NULL, NULL)) {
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

/* A derivation that is printed or counted has its steps as they stand. */
static bool judgment_own_names(const TcJudgments *program, TcTerms *terms, const JudgmentQuery *query) {
    return !query->derive && !query->rank && !program->listing.source && !program->proof_question &&
           !judgment_schematic(program, terms);
}

TcJudgmentRead *tc_judgment_read_open(TcJudgments *program, TcProgram *store,
                                     const TcInterpretation *how, const TcJudgmentStore *host,
                                     size_t query_index) {
    if (!program || !store || query_index >= program->nqueries) return NULL;
    JudgmentQuery query = program->queries[query_index];
    query.own_names = judgment_own_names(program, tc_program_terms(store), &query);
    return judgment_read_query(program, store, how, host, query);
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
    uint64_t remaining = UINT64_MAX;
    if (program->value_terms &&
        ((tuple && judgment_term_value(program, &tuple, &remaining) != TR_ADMITTED) ||
         (candidates && judgment_term_value(program, &candidates, &remaining) != TR_ADMITTED))) return NULL;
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
    tc_query_take_scopes(read->borrow.cursor, &read->scopes);
    bool stale = false;
    if (!judgment_select_answers(read->program, read->borrow.view.terms, &read->formation, &read->how,
            read->query, read->borrow.frame, &read->remaining, &read->report, &read->scopes,
            read->over, &read->borrow.view, &stale, &read->selected) || read->borrow.view.terms->failed)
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
    if (!out || !tc_judgment_read_result(read, &result) || index >= result.answers || read->query.own_names) return false;
    const tc_call_report *report = &read->selected.view;
    TcProofSlice slice = {0};
    if (!judgment_slice(report, NULL, report->answers[index], &slice)) return false;
    bool ok = judgment_write_derivation(out, "", read->program, read->borrow.view.terms, &slice, true);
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
    else if (read->formed != TR_ADMITTED) judgment_write_refusal(out, false, name, read->formed);
    else if (read->query.form_only)
        judgment_write_formation(out, read->program, read->borrow.view.terms, read->query);
    else return judgment_print_result(read->program, read->borrow.view.terms, read->query,
                                      &read->selected, read->over->rules, false, used, out);
    return !ferror(out);
}

static void judgment_read_release(TcJudgmentRead *read) {
    judgment_selection_free(&read->selected);
    tc_call_report_free(&read->report);
    tc_derivation_scopes_free(&read->scopes);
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

/* A second use can justify omitting a sort check in the same search.
 * Independent steps must each pay for their first use. */
void tc_reset_step_conditions(TcConditions *conditions) {
    if (conditions->declarations && conditions->declarations->first_order)
        initial_inference_checks(conditions->declarations, tc_program_terms(conditions->program));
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
        if (*commands) return !tc_memory_short() && !proof.terms->failed;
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
