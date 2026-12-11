/* Premised rules share the ordinary reader's terms and lexical binders.
 * This file only reads mode, family, rule and query declarations. Search
 * and scoped return are provided by the canonical tcalc call engine. */
#include "tcalc_calls.h"
#include "tcalc_premises.h"

tr_term tc_parse_sexpr(tr_ctx *context, const char *text);
void tc_print_sexpr(FILE *out, const tr_ctx *context, tr_term term);

typedef enum { JUDGMENT_RULES, JUDGMENT_STEPS, JUDGMENT_EQUATIONS } JudgmentObservation;

typedef struct {
    char *name;
    uint32_t inputs, outputs;
    TcTerm sorts;
    JudgmentObservation observation;
    bool provider, command;
} JudgmentMode;
typedef struct { char *name; uint32_t mode; } JudgmentFamily;
typedef struct { uint32_t mode; tr_term input, expected; bool derive; } JudgmentQuery;

struct TcJudgments {
    tr_ctx *context;
    JudgmentMode *modes;
    size_t nmodes, mode_cap;
    JudgmentFamily *families;
    size_t nfamilies, family_cap;
    tc_carrier *carriers;
    size_t ncarriers, carrier_cap;
    tc_call_rule *rules;
    char **labels;
    size_t nrules, rule_cap, label_cap;
    JudgmentQuery *queries;
    size_t nqueries, query_cap;
    tc_call_evidence *receipt;
    size_t nreceipt;
    bool proofs;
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
        if (goals[i].kind == TC_CALL_PREMISE || goals[i].kind == TC_CALL_ABSENT)
            judgment_scope_free(goals[i].as.call.scope, goals[i].as.call.nscope);
        if (goals[i].kind == TC_CALL_EACH)
            judgment_scope_free(goals[i].as.each.scope, goals[i].as.each.nscope);
        if (goals[i].kind == TC_CALL_EMPTY) free((void *)goals[i].as.empty.families);
    }
    free((void *)goals);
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
        free(program->labels[i]);
        free((void *)program->rules[i].local_depths);
        judgment_goals_free(program->rules[i].goals, program->rules[i].ngoals);
    }
    for (size_t i = 0; i < program->nreceipt; ++i) {
        free((void *)program->receipt[i].context);
        free(program->receipt[i].parents);
        free(program->receipt[i].reads);
        free(program->receipt[i].member_reads);
    }
    free(program->receipt);
    free(program->modes); free(program->families); free(program->carriers); free(program->rules);
    free(program->labels); free(program->queries);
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

/* A mode names a callable judgment and its ordered input and output ports.
 * A host relation is answered by the host: (host-rel J N) or
 * (host-rel J (in ...) [(out ...)]). */
static bool judgment_mode_decl(Reader *r, TcTerms *terms, TcJudgments *program,
                               const Form *form, bool provider) {
    const char *shape = provider ? "a host relation is (host-rel J N) or (host-rel J (in ...) [(out ...)])"
                                 : "a mode is (mode J (in ...) [(out ...)] [(sorts SORT ...)] [(observe ~>|=)])";
    if (form->count < 3 || item_of(r, form, 1)->kind != F_SYMBOL)
        return fail(r, form->line, form->column, shape);
    const Form *input = item_of(r, form, 2);
    uint32_t end = 3, inputs = 0, outputs = 0;
    if (provider && input->kind == F_INTEGER && input->value >= 0 && input->value <= UINT32_MAX) {
        inputs = (uint32_t)input->value;
    } else {
        if (!form_head(r, input, "in")) return fail(r, input->line, input->column, "expected (in ...)");
        inputs = input->count - 1;
        if (form->count > 3 && form_head(r, item_of(r, form, 3), "out")) {
            const Form *output = item_of(r, form, 3);
            outputs = output->count - 1;
            for (uint32_t i = 1; i < output->count; ++i) {
                const Form *field = item_of(r, output, i);
                if (field->kind != F_VARIABLE)
                    return fail(r, field->line, field->column, "expected an output variable");
            }
            end = 4;
        }
    }
    TcTerm sorts = 0;
    if (!provider && form->count > end && form_head(r, item_of(r, form, end), "sorts")) {
        const Form *fields = item_of(r, form, end++);
        if (fields->count - 1 != (uint64_t)inputs + outputs)
            return fail(r, fields->line, fields->column, "a mode needs one sort per input and output");
        sorts = declaration_term(r, terms, fields);
        if (!sorts) return false;
    }
    JudgmentObservation observation = JUDGMENT_RULES;
    if (!provider && form->count > end && form_head(r, item_of(r, form, end), "observe")) {
        const Form *field = item_of(r, form, end++);
        const Form *relation = field->count == 2 ? item_of(r, field, 1) : NULL;
        if (relation && is_word(r, relation, "~>")) observation = JUDGMENT_STEPS;
        else if (relation && is_word(r, relation, "=")) observation = JUDGMENT_EQUATIONS;
        if (observation == JUDGMENT_RULES || !sorts || inputs != 1 || outputs != 1 ||
            (observation == JUDGMENT_EQUATIONS && tc_item(terms, sorts, 1) != tc_item(terms, sorts, 2)))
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
        .observation = observation, .provider = provider};
    return true;
}

static bool judgment_family_decl(Reader *r, TcJudgments *program, const Form *form) {
    if (form->count != 3 || item_of(r, form, 1)->kind != F_SYMBOL)
        return fail(r, form->line, form->column, "a family is (family F J)");
    const Form *name = item_of(r, form, 1);
    uint32_t mode = judgment_mode(program, item_of(r, form, 2));
    if (mode == UINT32_MAX || program->modes[mode].provider || program->modes[mode].command ||
        program->modes[mode].observation != JUDGMENT_RULES ||
        judgment_family(program, name) != UINT32_MAX || program->nfamilies == UINT32_MAX)
        return fail(r, form->line, form->column, "a family needs a new name and a declared judgment");
    JudgmentFamily *families = judgment_grow(program->families, program->nfamilies, &program->family_cap,
                                              sizeof(*families));
    if (!families) return no_memory(r);
    program->families = families;
    char *label = judgment_word(name);
    if (!label) return no_memory(r);
    families[program->nfamilies++] = (JudgmentFamily){label, mode};
    return true;
}

typedef struct {
    Reader *reader;
    TcTerms *terms;
    TcJudgments *program;
    Scope variables;
    tc_call_goal *goals;
    size_t ngoals, goal_cap;
    tc_scope *changes;
    size_t nchanges, change_cap;
    uint32_t fresh;
} JudgmentReader;

static tr_term judgment_term(JudgmentReader *r, const Form *form) {
    TcTerm term = term_of(r->reader, r->terms, form, &r->variables, true);
    return term ? tc_scoped_template(r->terms, r->program->context, term) : TR_NONE;
}

static tr_term judgment_arguments(JudgmentReader *r, const Form *form, uint32_t first, uint32_t count) {
    tr_ctx *context = r->program->context;
    tr_term small[8];
    tr_term *items = count <= 8 ? small : calloc(count, sizeof(*items));
    if (!items) return TR_NONE;
    bool ok = true;
    for (uint32_t i = 0; ok && i < count; ++i)
        ok = (items[i] = judgment_term(r, item_of(r->reader, form, first + i))) != TR_NONE;
    tr_term result = ok ? tr_app(context, tr_symbol(context, "arguments", count), items) : TR_NONE;
    if (items != small) free(items);
    return result;
}

static bool judgment_signature(JudgmentReader *r, const Form *form, uint32_t mode,
                               tr_term *input, tr_term *output) {
    JudgmentMode m = r->program->modes[mode];
    if ((uint64_t)form->count != UINT64_C(1) + m.inputs + m.outputs)
        return fail(r->reader, form->line, form->column, "judgment argument count disagrees with its mode");
    *input = judgment_arguments(r, form, 1, m.inputs);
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
    r->goals[first] = (tc_call_goal){.kind = TC_CALL_EACH, .as.each = {
        .carrier = *carrier, .collection = collection, .member = slot,
        .judgment = call.as.call.judgment, .input = call.as.call.input, .output = call.as.call.output,
        .scope = call.as.call.scope, .nscope = call.as.call.nscope}};
    return true;
}

static bool judgment_with_scope(JudgmentReader *r, const Form *form, tc_scope change) {
    tc_scope *changes = judgment_grow(r->changes, r->nchanges, &r->change_cap, sizeof(*changes));
    if (!changes) return no_memory(r->reader);
    r->changes = changes;
    changes[r->nchanges++] = change;
    bool ok = true;
    for (uint32_t i = 2; ok && i < form->count; ++i) ok = judgment_goal(r, item_of(r->reader, form, i));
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
    if (judgment_add_goal(r, goal)) return true;
    judgment_scope_free(goal.as.call.scope, goal.as.call.nscope);
    return false;
}

static bool judgment_proof_call(JudgmentReader *r, const Form *form, bool absent) {
    Reader *source = r->reader;
    if (r->program->nmodes == UINT32_MAX)
        return fail(source, form->line, form->column, "the program has too many judgment modes");
    if (form->count != 5)
        return fail(source, form->line, form->column, "a proof premise is (prove SORT LEFT = RIGHT) or (prove SORT LEFT ~> RIGHT)");
    const Form *separator = item_of(source, form, 3);
    bool step = is_word(source, separator, "~>");
    if (!step && !is_word(source, separator, "="))
        return fail(source, separator->line, separator->column, "a proof premise uses = or ~>");
    TcTerm sort, target_sort;
    if (!read_endpoint_sorts(source, r->terms, item_of(source, form, 1), step, &sort, &target_sort)) return false;
    tr_ctx *context = r->program->context;
    tr_term input = judgment_arguments(r, form, 1, 4);
    tr_term output = absent ? TR_NONE : tr_app(context, tr_symbol(context, "arguments", 0), NULL);
    if (!input || (!absent && !output)) return no_memory(source);
    tc_call_goal goal = {.kind = absent ? TC_CALL_ABSENT : TC_CALL_PREMISE, .as.call = {
        .judgment = (uint32_t)r->program->nmodes, .input = input, .output = output}};
    r->program->proofs = true;
    return judgment_add_call(r, goal);
}

static bool judgment_goal(JudgmentReader *r, const Form *form) {
    Reader *source = r->reader;
    if (form->kind != F_LIST || !form->count)
        return fail(source, form->line, form->column, "expected a premise");
    const Form *head = item_of(source, form, 0);
    if (is_word(source, head, "each")) return judgment_each(r, form);
    if (is_word(source, head, "prove")) return judgment_proof_call(r, form, false);
    if (is_word(source, head, "fresh")) {
        if (form->count < 3 || item_of(source, form, 1)->kind != F_VARIABLE || r->fresh == UINT32_MAX)
            return fail(source, form->line, form->column, "fresh is (fresh $name PREMISE ...)");
        LexicalBinding binding = {r->variables.lexical, item_of(source, form, 1), r->fresh++, false};
        uint32_t outer = r->variables.level;
        /* The frame solver represents implicit visibility by a prefix.
         * A later sibling can use its own new name as an explicit argument,
         * and the prefix cannot admit a name from an exited sibling. */
        if (binding.slot == outer) r->variables.level = outer + 1;
        r->variables.lexical = &binding;
        bool ok = true;
        for (uint32_t i = 2; ok && i < form->count; ++i) ok = judgment_goal(r, item_of(source, form, i));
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
        return judgment_signature(r, fact, change.with.judgment, &change.with.input, &change.with.output) &&
            judgment_with_scope(r, form, change);
    }
    if (is_word(source, head, "reset") || is_word(source, head, "empty")) {
        bool reset = is_word(source, head, "reset");
        if ((reset && form->count < 3) || (!reset && (form->count != 2 || r->nchanges)))
            return fail(source, form->line, form->column, "expected (reset (F ...) PREMISE ...) or (empty (F ...))");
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
        if (is_word(source, head, "prove")) return judgment_proof_call(r, form, true);
    }
    uint32_t mode = judgment_mode(r->program, head);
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

static bool judgment_rule(Reader *source, TcTerms *terms, TcJudgments *program, const Form *form, bool admission) {
    if (form->count < 4 || item_of(source, form, 1)->kind != F_SYMBOL)
        return fail(source, form->line, form->column, "expected a named rule with an inference bar");
    uint32_t bar = 2;
    while (bar < form->count && !inference_bar(item_of(source, form, bar))) ++bar;
    if (bar == form->count || (!admission && bar != form->count - 2))
        return fail(source, form->line, form->column, "an inference has one conclusion after its bar");
    JudgmentReader r = {.reader = source, .terms = terms, .program = program, .variables.judgment = true};
    tc_call_rule rule = {.admission = admission, .reads_from_entry = admission};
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
    for (uint32_t i = admission ? 3 : 2; ok && i < bar; ++i) {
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
        char **labels = judgment_grow(program->labels, program->nrules, &program->label_cap, sizeof(*labels));
        if (labels) program->labels = labels;
        char *label = rules && labels ? judgment_word(item_of(source, form, 1)) : NULL;
        if (label) {
            rule.locals = r.variables.count;
            rule.local_depths = r.variables.levels;
            rule.fresh = r.fresh;
            rule.goals = r.goals;
            rule.ngoals = r.ngoals;
            program->rules[program->nrules] = rule;
            program->labels[program->nrules++] = label;
            r.variables.levels = NULL;
            r.goals = NULL;
            r.ngoals = 0;
        } else ok = no_memory(source);
    }
    judgment_goals_free(r.goals, r.ngoals);
    scope_free(&r.variables);
    free(r.changes);
    return ok;
}

static bool judgment_query(Reader *source, TcTerms *terms, TcJudgments *program, const Form *form, bool publish) {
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
    tr_term output = expected ? judgment_arguments(&r, expected, 1, signature.outputs) : TR_NONE;
    uint32_t names = 0;
    bool closed = input && !r.variables.count && tr_term_closed_scope(program->context, input, &names) && !names &&
        (!expected || (output && tr_term_closed_scope(program->context, output, &names) && !names));
    scope_free(&r.variables);
    if (!closed) return fail(source, form->line, form->column, "query inputs and expected outputs must be closed");
    JudgmentQuery *queries = judgment_grow(program->queries, program->nqueries, &program->query_cap, sizeof(*queries));
    if (!queries) return no_memory(source);
    program->queries = queries;
    queries[program->nqueries++] = (JudgmentQuery){mode, input, output, form_head(source, form, "derive")};
    return true;
}

static bool receipt_count(const Form *form, uint64_t maximum, uint64_t *value) {
    if (form->kind != F_INTEGER || form->value < 0 || (uint64_t)form->value > maximum) return false;
    *value = (uint64_t)form->value;
    return true;
}

static tr_term receipt_term(Reader *r, TcJudgments *program, const Form *form) {
    size_t length = form->end - form->begin;
    char *text = malloc(length + 1);
    if (!text) { no_memory(r); return TR_NONE; }
    memcpy(text, r->text + form->begin, length);
    text[length] = 0;
    tr_term term = memchr(text, 0, length) ? TR_NONE : tc_parse_sexpr(program->context, text);
    free(text);
    return term;
}

static bool receipt_sequent(Reader *r, TcJudgments *program, const Form *form, tc_call_evidence *node) {
    uint64_t mode;
    if (!form_head(r, form, "sequent") || form->count != 5 ||
        !receipt_count(item_of(r, form, 1), program->nmodes, &mode)) return false;
    node->judgment = (uint32_t)mode;
    node->input = receipt_term(r, program, item_of(r, form, 2));
    node->output = receipt_term(r, program, item_of(r, form, 3));
    const Form *context = item_of(r, form, 4);
    if (!node->input || !node->output || !form_head(r, context, "context")) return false;
    if (context->count == 1) return true;
    tc_assumption *assumptions = calloc(context->count - 1, sizeof(*assumptions));
    if (!assumptions) return no_memory(r);
    node->context = assumptions;
    node->ncontext = context->count - 1;
    for (uint32_t i = 1; i < context->count; ++i) {
        const Form *entry = item_of(r, context, i);
        uint64_t family, judgment;
        if (!form_head(r, entry, "hypothesis") || entry->count != 5 ||
            !receipt_count(item_of(r, entry, 1), UINT32_MAX, &family) || family >= program->nfamilies ||
            !receipt_count(item_of(r, entry, 2), UINT32_MAX, &judgment) || program->families[family].mode != judgment)
            return false;
        tr_term input = receipt_term(r, program, item_of(r, entry, 3));
        tr_term output = receipt_term(r, program, item_of(r, entry, 4));
        if (!input || !output) return false;
        assumptions[i - 1] = (tc_assumption){(uint32_t)family, (uint32_t)judgment, input, output};
    }
    return true;
}

static bool receipt_inference(Reader *r, const Form *form, tc_call_evidence *node) {
    uint64_t rule, first, fresh;
    if (form->count != 7 || !receipt_count(item_of(r, form, 2), SIZE_MAX, &rule)) return false;
    const Form *opening = item_of(r, form, 3);
    const Form *parents = item_of(r, form, 4);
    const Form *reads = item_of(r, form, 5);
    const Form *members = item_of(r, form, 6);
    if (!form_head(r, opening, "fresh") || opening->count != 3 ||
        !receipt_count(item_of(r, opening, 1), UINT32_MAX, &first) ||
        !receipt_count(item_of(r, opening, 2), UINT32_MAX, &fresh) ||
        !form_head(r, parents, "parents") || !form_head(r, reads, "reads") || !form_head(r, members, "members"))
        return false;
    node->rule = (size_t)rule;
    node->first_name = (uint32_t)first;
    node->nfresh = (uint32_t)fresh;
    node->nparents = parents->count - 1;
    node->nreads = reads->count - 1;
    node->nmember_reads = members->count - 1;
    if (node->nparents && !(node->parents = calloc(node->nparents, sizeof(*node->parents)))) return no_memory(r);
    if (node->nreads && !(node->reads = calloc(node->nreads, sizeof(*node->reads)))) return no_memory(r);
    if (node->nmember_reads && !(node->member_reads = calloc(node->nmember_reads, sizeof(*node->member_reads))))
        return no_memory(r);
    for (uint32_t i = 1; i < parents->count; ++i) {
        uint64_t cited;
        if (!receipt_count(item_of(r, parents, i), SIZE_MAX, &cited)) return false;
        node->parents[i - 1] = (size_t)cited;
    }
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
    if (form->kind != F_LIST || form->count < 3 ||
        !receipt_sequent(r, program, item_of(r, form, 1), node)) return false;
    if (form_head(r, form, "inference")) return receipt_inference(r, form, node);
    uint64_t position;
    if (!receipt_count(item_of(r, form, 2), SIZE_MAX, &position)) return false;
    if (form_head(r, form, "assumption") && form->count == 3 && position) {
        node->assumed = true;
        node->rule = TC_CALL_ASSUMED;
        node->assumption = (size_t)position;
        return true;
    }
    if (form_head(r, form, "computed") && form->count == 4) {
        Scope scope = {0};
        TcTerm claim = term_of(r, terms, item_of(r, form, 3), &scope, false);
        scope_free(&scope);
        node->rule = (size_t)position;
        node->produced = claim ? tr_code(program->context, claim) : TR_NONE;
        return node->produced != TR_NONE;
    }
    return false;
}

static bool judgment_read_derivation(Reader *r, TcTerms *terms, TcJudgments *program, const Form *form) {
    const Form *derivation = form->count == 2 ? item_of(r, form, 1) : NULL;
    if (program->receipt || !derivation || !form_head(r, derivation, "derivation") || derivation->count < 2)
        return fail(r, form->line, form->column, "expected one (read-judgment (derivation NODE ...))");
    program->receipt = calloc(derivation->count - 1, sizeof(*program->receipt));
    if (!program->receipt) return no_memory(r);
    program->nreceipt = derivation->count - 1;
    for (uint32_t i = 1; i < derivation->count; ++i) {
        const Form *node = item_of(r, derivation, i);
        if (!receipt_node(r, terms, program, node, &program->receipt[i - 1]))
            return fail(r, node->line, node->column, "invalid derivation node");
    }
    return true;
}

typedef struct {
    tr_state *frame;
    TcOccurrence *places;
    size_t count, capacity;
    uint64_t revision;
} JudgmentEntry;

typedef struct {
    const TcJudgmentStore *host;
    tr_ctx *context;
    TcTerms *terms;
    uint64_t revision;
} JudgmentReadView;

typedef struct {
    const JudgmentReadView *view;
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
    const JudgmentReadView *view = data;
    if (!judgment_view_current(view)) return TR_NO_VERDICT;
    if (space != TR_SPACE_DEFAULT) return TR_REFUSED;
    JudgmentOccurrenceCursor *cursor = calloc(1, sizeof(*cursor));
    if (!cursor) return TR_NO_VERDICT;
    cursor->view = view;
    *out = cursor;
    return TR_ADMITTED;
}

static tr_verdict judgment_next_read(void *data, tr_occ *occurrence, tr_term *label) {
    JudgmentOccurrenceCursor *cursor = data;
    const JudgmentReadView *view = cursor->view;
    const TcJudgmentStore *host = view->host;
    if (!judgment_view_current(view)) return TR_NO_VERDICT;
    while (!cursor->remaining) {
        if (cursor->position == host->size(host->ops.store)) return TR_REFUSED;
        size_t position = cursor->position++;
        cursor->remaining = host->ops.copies ? host->ops.copies(host->ops.store, position) : 1;
        if (!cursor->remaining) continue;
        TcTerm atom;
        TcStoreStatus status = host->ops.import(host->ops.store, NULL, view->terms, position, &atom);
        if (status != TC_STORE_READY)
            return status == TC_STORE_INTERRUPTED ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
        cursor->label = tc_scoped_template(view->terms, view->context, atom);
        uint32_t names = 0;
        if (!cursor->label || !tr_term_closed_scope(view->context, cursor->label, &names) || names)
            return TR_NO_VERDICT;
    }
    if (cursor->ordinal >= UINT64_MAX - 1) return TR_NO_VERDICT;
    --cursor->remaining;
    *occurrence = ++cursor->ordinal;
    *label = cursor->label;
    return TR_ADMITTED;
}

static void judgment_entry_free(JudgmentEntry *entry) {
    if (entry->frame) tr_state_free(entry->frame);
    free(entry->places);
    *entry = (JudgmentEntry){0};
}

static bool judgment_entry(TcJudgments *program, TcProgram *store, const TcJudgmentStore *host,
                            JudgmentEntry *entry) {
    entry->frame = tr_state_new(program->context);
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
            copies = host->ops.copies(host->ops.store, i);
        } else atom = atoms[i];
        tr_term label = tc_scoped_template(terms, program->context, atom);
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
        }
    }
    return !host || !host->revision || host->revision(host->ops.store) == entry->revision;
}

static tc_admission_status judgment_commit(TcJudgments *program, TcTerms *terms, const TcJudgmentStore *host,
                                            const JudgmentEntry *entry, tc_admission_view proposal, FILE *out) {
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
        made[i] = tc_scoped_value(terms, program->context, firing->makes[i].label);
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
    for (size_t i = 0; status == TC_ADMISSION_PUBLISHED && i < firing->nmakes; ++i) {
        fputs("(published ", out);
        tc_print_sexpr(out, program->context, firing->makes[i].label);
        fputs(")\n", out);
    }
    return status;
}

static tr_verdict judgment_formation(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                     tr_term tuple, TcTerm sorts, uint32_t first, uint32_t count,
                                     uint64_t *remaining) {
    if (!sorts || !count) return TR_ADMITTED;
    TcTerm arguments = tc_scoped_value(terms, program->context, tuple);
    if (!arguments || tc_length(terms, arguments) != (uint64_t)count + 1) return TR_NO_VERDICT;
    for (uint32_t i = 0; i < count; ++i) {
        TcTerm value = tc_item(terms, arguments, i + 1);
        TcTerm sort = tc_item(terms, sorts, first + i + 1);
        TcDecision status = tc_formed_at(terms, formation, value, sort, remaining);
        if (status == TC_DECIDED_DECLINED) return TR_REFUSED;
        if (status == TC_DECIDED_INTERRUPTED && !*remaining) return TR_BUDGET_EXHAUSTED;
        if (status != TC_DECIDED_ADMITTED) return TR_NO_VERDICT;
    }
    return TR_ADMITTED;
}

typedef struct {
    TcTerms *terms;
    const ProgramView *program;
    const TcInterpretation *how;
} JudgmentProof;

typedef struct {
    tc_call_producer producer;
    JudgmentProof proof;
    TcTerm sort, target_sort;
    bool step, exact;
} JudgmentSource;

typedef struct {
    TcProofCursor *cursor;
    uint64_t allowance;
} JudgmentCursorState;

static bool judgment_source_goal(const JudgmentSource *source, TcTerm arguments, TcGoal *goal) {
    TcTerms *terms = source->proof.terms;
    if (!tc_form_head(terms, arguments, "arguments")) return false;
    if (source->exact) {
        if (tc_length(terms, arguments) != 5) return false;
        TcTerm op = tc_item(terms, arguments, 3);
        *goal = (TcGoal){.source = tc_item(terms, arguments, 2), .target = tc_item(terms, arguments, 4),
                         .step = op == tc_symbol(terms, "~>", 2)};
        return (goal->step || op == tc_symbol(terms, "=", 1)) &&
            tc_decode_endpoint_sorts(terms, tc_item(terms, arguments, 1), &goal->sort, &goal->target_sort);
    }
    if (tc_length(terms, arguments) != 2) return false;
    *goal = (TcGoal){.sort = source->sort, .target_sort = source->target_sort,
                     .source = tc_item(terms, arguments, 1), .step = source->step};
    return true;
}

static void judgment_source_close(void *state) {
    JudgmentCursorState *cursor = state;
    tc_proof_cursor_free(cursor->cursor);
    free(cursor);
}

static tc_producer_answer judgment_source_next(const tc_producer_request *request, void **state,
                                               size_t *work, void *data) {
    const JudgmentSource *source = data;
    TcTerms *terms = source->proof.terms;
    tr_ctx *context = tr_state_ctx(request->snapshot);
    JudgmentCursorState *cursor = *state;
    if (!cursor) {
        cursor = calloc(1, sizeof(*cursor));
        if (!cursor) return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
        cursor->allowance = 1;
        *state = cursor;
    }
    uint64_t limit = *work < cursor->allowance ? *work : cursor->allowance;
    uint64_t left = limit;
    TcProofAnswer answer = {0};
    if (!cursor->cursor) {
        TcTerm arguments = tc_scoped_value(terms, context, request->input);
        TcGoal goal;
        if (!arguments || !judgment_source_goal(source, arguments, &goal))
            return (tc_producer_answer){.status = TC_PRODUCER_UNDECIDED};
        TcSortEntry *opened;
        size_t count;
        answer.status = tc_goal_scope(terms, source->proof.program, goal, &opened, &count, &left);
        if (answer.status == TC_DECIDED_ADMITTED)
            answer.status = tc_proof_cursor_open(terms, source->proof.program, source->proof.how, goal,
                                                 (TcOpenScope){opened, count}, &left, &cursor->cursor);
        free(opened);
        answer.more = answer.status == TC_DECIDED_ADMITTED;
    } else answer = tc_proof_cursor_next(cursor->cursor, &left);
    *work -= (size_t)(limit - left);
    if (answer.value) {
        tr_term value = source->exact ? TR_NONE : tc_scoped_template(terms, context, answer.value);
        tr_term tuple = source->exact ? tr_app(context, tr_symbol(context, "arguments", 0), NULL) :
                        value ? tr_app(context, tr_symbol(context, "arguments", 1), &value) : TR_NONE;
        /* Keep the proof in the term arena. A proof can distinguish an
         * empty application from the bare name of its head. */
        tr_term proof = tr_code(context, answer.claim);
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

static const char *judgment_name(const TcJudgments *program, uint32_t mode) {
    return mode == program->nmodes ? "prove" : program->modes[mode].name;
}

static void judgment_print_sequent(FILE *out, const tr_ctx *context, const tc_call_evidence *node) {
    fprintf(out, "(sequent %" PRIu32 " ", node->judgment);
    tc_print_sexpr(out, context, node->input);
    fputc(' ', out);
    tc_print_sexpr(out, context, node->output);
    fputs(" (context", out);
    for (size_t i = 0; i < node->ncontext; ++i) {
        const tc_assumption *fact = &node->context[i];
        fprintf(out, " (hypothesis %" PRIu32 " %" PRIu32 " ", fact->family, fact->judgment);
        tc_print_sexpr(out, context, fact->input);
        fputc(' ', out);
        tc_print_sexpr(out, context, fact->output);
        fputc(')', out);
    }
    fputs("))", out);
}

static bool judgment_write_derivation(FILE *out, const tr_ctx *context, const TcTerms *terms,
                                       const tc_call_report *report, size_t root) {
    size_t *positions = calloc(root, sizeof(*positions));
    if (!positions) return false;
    positions[root - 1] = 1;
    for (size_t i = root; i > 0; --i) {
        if (!positions[i - 1]) continue;
        const tc_call_evidence *node = &report->evidence[i - 1];
        for (size_t p = 0; p < node->nparents; ++p) positions[node->parents[p] - 1] = 1;
    }
    fputs("(derivation", out);
    for (size_t i = 0, next = 1; i < root; ++i) {
        if (!positions[i]) continue;
        positions[i] = next++;
        const tc_call_evidence *node = &report->evidence[i];
        fputs(node->assumed ? " (assumption " : node->produced ? " (computed " : " (inference ", out);
        judgment_print_sequent(out, context, node);
        if (node->assumed) fprintf(out, " %zu", node->assumption);
        else if (node->produced) {
            fprintf(out, " %zu ", node->rule);
            tc_print(terms, (TcTerm)tr_term_code(context, node->produced), out);
        } else {
            fprintf(out, " %zu (fresh %" PRIu32 " %" PRIu32 ") (parents", node->rule, node->first_name, node->nfresh);
            for (size_t p = 0; p < node->nparents; ++p) fprintf(out, " %zu", positions[node->parents[p] - 1]);
            fputs(") (reads", out);
            for (size_t j = 0; j < node->nreads; ++j) fprintf(out, " %" PRIu64, node->reads[j]);
            fputs(") (members", out);
            for (size_t j = 0; j < node->nmember_reads; ++j) fprintf(out, " %" PRIu32, node->member_reads[j].position);
            fputc(')', out);
        }
        fputc(')', out);
    }
    fputs(")\n", out);
    free(positions);
    return !ferror(out);
}

typedef struct {
    const tc_call_rule *rules;
    tr_ctx *context;
} JudgmentReplay;

static tr_verdict judgment_replay_computation(const tc_call_evidence *node, size_t *work, void *data) {
    const JudgmentReplay *replay = data;
    const JudgmentSource *source = replay->rules[node->rule].producer->data;
    TcTerms *terms = source->proof.terms;
    tr_ctx *context = replay->context;
    TcTerm arguments = tc_scoped_value(terms, context, node->input);
    TcGoal expected;
    if (!arguments || !judgment_source_goal(source, arguments, &expected) ||
        tr_term_kind(context, node->produced) != TR_CODE || tr_term_kind(context, node->output) != TR_APP)
        return TR_REFUSED;
    uint32_t fields = tr_term_arity(context, node->output);
    if ((source->exact ? fields != 0 : fields != 1) ||
        strcmp(tr_symbol_name(context, tr_term_symbol(context, node->output)), "arguments")) return TR_REFUSED;
    int64_t code = tr_term_code(context, node->produced);
    if (code <= 0 || (uint64_t)code >= terms->nodes) return TR_REFUSED;
    TcTerm claim = (TcTerm)code;
    uint64_t remaining = *work;
    TcSortEntry *opened;
    size_t count;
    TcDecision status = tc_goal_scope(terms, source->proof.program, expected, &opened, &count, &remaining);
    if (status == TC_DECIDED_ADMITTED) {
        TcTerm written;
        status = tc_open_premise_proof(terms, claim, (TcOpenScope){opened, count}, &written);
        if (status == TC_DECIDED_ADMITTED) {
            TcTerm from, to;
            TcTerm separator = expected.step ? tc_symbol(terms, "~>", 2) : tc_symbol(terms, "=", 1);
            tr_term actual_target = source->exact ? tc_scoped_template(terms, context, expected.target) :
                                    tr_term_arg(context, node->output, 0);
            if (!tc_form_head(terms, written, "prove") || tc_length(terms, written) != 6 ||
                !tc_decode_endpoint_sorts(terms, tc_item(terms, written, 1), &from, &to) ||
                from != expected.sort || to != expected.target_sort || tc_item(terms, written, 3) != separator ||
                tc_scoped_template(terms, context, tc_item(terms, written, 2)) !=
                    tc_scoped_template(terms, context, expected.source) ||
                tc_scoped_template(terms, context, tc_item(terms, written, 4)) != actual_target)
                status = TC_DECIDED_DECLINED;
        }
    }
    free(opened);
    if (status == TC_DECIDED_ADMITTED)
        status = tc_check_proof_claim(terms, source->proof.program, source->proof.how, claim, &remaining, NULL);
    *work = (size_t)remaining;
    return status == TC_DECIDED_ADMITTED ? TR_ADMITTED : status == TC_DECIDED_DECLINED ? TR_REFUSED :
           status == TC_DECIDED_INTERRUPTED && !remaining ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
}

static void judgment_replay(TcJudgments *program, TcProgram *store, const ProgramView *formation,
                            const tc_call_rule *rules, size_t nsites, const TcJudgmentStore *host,
                            JudgmentEntry *entry, uint64_t budget, FILE *out) {
    tr_verdict status = TR_REFUSED;
    bool stale = false;
    const tc_call_evidence *root = &program->receipt[program->nreceipt - 1];
    if (root->judgment < program->nmodes && !program->modes[root->judgment].provider && !program->modes[root->judgment].command) {
        if (!judgment_entry(program, store, host, entry)) status = TR_NO_VERDICT;
        else {
            TcTerms *terms = tc_program_terms(store);
            const JudgmentMode *mode = &program->modes[root->judgment];
            status = judgment_formation(program, terms, formation, root->input,
                                        mode->sorts, 0, mode->inputs, &budget);
            if (status == TR_ADMITTED)
                status = judgment_formation(program, terms, formation, root->output,
                                            mode->sorts, mode->inputs, mode->outputs, &budget);
            if (status == TR_ADMITTED) {
                JudgmentReplay replay = {rules, program->context};
                size_t work = (size_t)budget;
                status = tc_replay_derivation(entry->frame, rules, nsites, program->receipt, program->nreceipt,
                                              tc_set_providers, tc_set_nproviders, judgment_replay_computation,
                                              &replay, &work);
            }
            stale = host && host->revision && host->revision(host->ops.store) != entry->revision;
        }
    }
    const char *word = stale ? "stale" : status == TR_ADMITTED ? "checked" : status == TR_REFUSED ? "invalid" :
                       status == TR_BUDGET_EXHAUSTED ? "incomplete" : "undecided";
    fprintf(out, "(judgment-proof %s", word);
    if (!stale && status == TR_ADMITTED) {
        fprintf(out, " (%s ", judgment_name(program, root->judgment));
        tc_print_sexpr(out, program->context, root->input);
        fputc(' ', out);
        tc_print_sexpr(out, program->context, root->output);
        fputc(')', out);
    }
    fputs(")\n", out);
}

typedef struct {
    const tc_call_rule *rules;
    size_t count;
    tc_call_rule *owned_rules;
    JudgmentSource *sources;
} JudgmentSites;

static bool judgment_sites_open(TcJudgments *program, JudgmentProof proof_view, JudgmentSites *result) {
    TcTerms *terms = proof_view.terms;
    size_t nsites = program->nrules, nobservations = program->proofs;
    for (size_t i = 0; i < program->nmodes; ++i)
        nobservations += program->modes[i].observation != JUDGMENT_RULES;
    tc_call_rule *sites = NULL;
    JudgmentSource *sources = NULL;
    if (nobservations) {
        if (nobservations <= SIZE_MAX - nsites) sites = calloc(nsites + nobservations, sizeof(*sites));
        sources = calloc(nobservations, sizeof(*sources));
        if (!sites || !sources) { free(sites); free(sources); return false; }
        if (nsites) memcpy(sites, program->rules, nsites * sizeof(*sites));
        size_t next = 0;
        for (size_t i = 0; i < program->nmodes; ++i) {
            const JudgmentMode *mode = &program->modes[i];
            if (mode->observation == JUDGMENT_RULES) continue;
            JudgmentSource *source = &sources[next++];
            *source = (JudgmentSource){.producer = {judgment_source_next, judgment_source_close, source},
                .proof = proof_view, .sort = tc_item(terms, mode->sorts, 1), .target_sort = tc_item(terms, mode->sorts, 2),
                .step = mode->observation == JUDGMENT_STEPS};
            sites[nsites++] = (tc_call_rule){.judgment = (uint32_t)i, .producer = &source->producer};
        }
        if (program->proofs) {
            JudgmentSource *source = &sources[next];
            *source = (JudgmentSource){.producer = {judgment_source_next, judgment_source_close, source},
                                       .proof = proof_view, .exact = true};
            sites[nsites++] = (tc_call_rule){.judgment = (uint32_t)program->nmodes, .producer = &source->producer};
        }
    }
    *result = (JudgmentSites){sites ? sites : program->rules, nsites, sites, sources};
    return true;
}

static void judgment_sites_close(JudgmentSites *sites) {
    free(sites->sources);
    free(sites->owned_rules);
}

static tr_verdict judgment_check_input(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                       JudgmentQuery query, uint64_t *remaining) {
    const JudgmentMode *mode = &program->modes[query.mode];
    tr_verdict formed = judgment_formation(program, terms, formation, query.input,
                                           mode->sorts, 0, mode->inputs, remaining);
    if (formed == TR_ADMITTED && query.expected)
        formed = judgment_formation(program, terms, formation, query.expected,
                                    mode->sorts, mode->inputs, mode->outputs, remaining);
    return formed;
}

static void judgment_write_refusal(FILE *out, const char *name, tr_verdict formed) {
    fprintf(out, "(queried %s %s)\n", name, formed == TR_REFUSED ? "refused" :
            formed == TR_BUDGET_EXHAUSTED ? "incomplete" : "undecided");
}

static bool judgment_write_result(TcJudgments *program, TcTerms *terms, const ProgramView *formation,
                                  JudgmentQuery query, const tr_state *frame, uint64_t *remaining,
                                  const tc_call_report *result, bool stale, FILE *out) {
    const JudgmentMode *mode = &program->modes[query.mode];
    const char *name = mode->name;
    bool publish = mode->command;
    int status_code = 0;
    bool answered = false;
    tr_verdict unchecked = TR_REFUSED;
    for (size_t j = 0; j < result->nanswers && (!publish || result->verdict == TR_ADMITTED); ++j) {
        const tc_call_evidence *reply = &result->evidence[result->answers[j] - 1];
        if (query.expected && reply->output != query.expected) continue;
        if (!query.expected) {
            tr_verdict formed = judgment_formation(program, terms, formation, reply->output,
                                        mode->sorts, mode->inputs, mode->outputs, remaining);
            if (formed != TR_ADMITTED) {
                if (formed != TR_REFUSED && unchecked != TR_BUDGET_EXHAUSTED) unchecked = formed;
                continue;
            }
        }
        answered = true;
        fprintf(out, "(answer %s ", name);
        tc_print_sexpr(out, program->context, reply->output);
        fprintf(out, " (evidence %zu))\n", result->answers[j]);
        if (query.derive && !judgment_write_derivation(out, program->context, terms, result, result->answers[j]))
            status_code = 1;
    }
    for (size_t j = 0; j < result->nevidence; ++j) {
        const tc_call_evidence *proof = &result->evidence[j];
        const char *label = proof->assumed ? "assumption" : proof->produced ?
            judgment_name(program, proof->judgment) : program->labels[proof->rule];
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
            tc_print_sexpr(out, program->context, read->collection);
            fputc(' ', out);
            tc_print_sexpr(out, program->context, read->member);
            fputc(')', out);
        }
        for (size_t k = 0; k < proof->nabsences; ++k) {
            const tc_call_absence *empty = &proof->absences[k];
            fprintf(out, " (absent %zu %s ", empty->goal, judgment_name(program, empty->judgment));
            tc_print_sexpr(out, program->context, empty->input);
            fputs(" (context", out);
            for (size_t c = 0; c < empty->ncontext; ++c) {
                const tc_assumption *fact = &empty->context[c];
                fprintf(out, " (%s ", program->families[fact->family].name);
                tc_print_sexpr(out, program->context, fact->input);
                fputc(' ', out);
                tc_print_sexpr(out, program->context, fact->output);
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
        tc_print_sexpr(out, program->context, atom);
        fputs(")\n", out);
    }
    tr_verdict observed = result->verdict;
    if (query.expected) {
        if (answered) observed = TR_ADMITTED;
        else if (observed == TR_ADMITTED) observed = TR_REFUSED;
    } else if (mode->sorts && (observed == TR_ADMITTED || observed == TR_REFUSED)) {
        if (unchecked != TR_REFUSED) observed = unchecked;
        else if (!answered) observed = TR_REFUSED;
    }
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
                                  const JudgmentSites *sites, size_t budget,
                                  const tc_call_provider *providers, size_t nproviders) {
    borrow->frame = tr_state_new(borrow->view.context);
    if (!borrow->frame) return false;
    tc_call_reader reader = {
        .view = &borrow->view, .open = judgment_open_read, .next = judgment_next_read, .close = free};
    borrow->cursor = tc_query_open(borrow->frame, sites->rules, sites->count, query.mode, query.input,
                                   budget, &reader, providers, nproviders, judgment_borrow_current);
    return borrow->cursor != NULL;
}

static void judgment_borrow_close(JudgmentBorrow *borrow) {
    tc_query_close(borrow->cursor);
    tr_state_free(borrow->frame);
}

struct TcJudgmentRead {
    TcJudgments *program;
    JudgmentQuery query;
    TcInterpretation how;
    ProgramView formation;
    TcJudgmentStore host;
    JudgmentSites sites;
    JudgmentBorrow borrow;
    uint64_t remaining;
    tr_verdict formed;
    TcJudgmentReadStatus status;
    bool printed;
};

TcJudgmentRead *tc_judgment_read_open(TcJudgments *program, TcProgram *store,
                                     const TcInterpretation *how, const TcJudgmentStore *host,
                                     size_t query_index) {
    if (!program || !store || !how || !host || !host->revision || !host->size ||
        !host->ops.import || program->nreceipt || query_index >= program->nqueries)
        return NULL;
    JudgmentQuery query = program->queries[query_index];
    if (program->modes[query.mode].command) return NULL;
    ProgramView formation = tc_program_view(store);
    for (size_t i = 0; i < formation.rules; ++i)
        if (!formation.rule[i].contextual) return NULL;
    TcJudgmentRead *read = calloc(1, sizeof(*read));
    if (!read) return NULL;
    read->program = program;
    read->query = query;
    read->how = *how;
    read->formation = formation;
    read->host = *host;
    read->remaining = how->budget;
    TcTerms *terms = tc_program_terms(store);
    read->borrow.view = (JudgmentReadView){
        .host = &read->host, .context = program->context, .terms = terms,
        .revision = host->revision(host->ops.store)};
    read->formed = judgment_check_input(program, terms, &read->formation, query, &read->remaining);
    if (read->formed != TR_ADMITTED) {
        read->status = TC_JUDGMENT_READ_FINISHED;
        return read;
    }
    if (!judgment_sites_open(program, (JudgmentProof){terms, &read->formation, &read->how}, &read->sites) ||
        !judgment_borrow_start(&read->borrow, query, &read->sites, (size_t)how->budget,
                               tc_set_providers, tc_set_nproviders)) {
        tc_judgment_read_close(read);
        return NULL;
    }
    return read;
}

TcJudgmentReadStatus tc_judgment_read_advance(TcJudgmentRead *read, size_t turns, size_t *work_used) {
    if (work_used) *work_used = 0;
    if (!read) return TC_JUDGMENT_READ_INVALIDATED;
    if (read->printed || read->status == TC_JUDGMENT_READ_INVALIDATED) return read->status;
    if (read->formed != TR_ADMITTED) {
        if (!judgment_view_current(&read->borrow.view)) read->status = TC_JUDGMENT_READ_INVALIDATED;
        return read->status;
    }
    tc_query_status status = tc_query_advance(read->borrow.cursor, turns, work_used);
    if (status == TC_QUERY_FINISHED) read->status = TC_JUDGMENT_READ_FINISHED;
    if (status == TC_QUERY_STALE) read->status = TC_JUDGMENT_READ_INVALIDATED;
    return read->status;
}

bool tc_judgment_read_print(TcJudgmentRead *read, FILE *out) {
    if (!read || !out || read->printed || read->status == TC_JUDGMENT_READ_PAUSED) return false;
    read->printed = true;
    const char *name = read->program->modes[read->query.mode].name;
    if (read->status == TC_JUDGMENT_READ_FINISHED && read->formed != TR_ADMITTED &&
        judgment_view_current(&read->borrow.view)) {
        judgment_write_refusal(out, name, read->formed);
        return !ferror(out);
    }
    tc_call_report result = {0};
    if (read->status == TC_JUDGMENT_READ_INVALIDATED ||
        !tc_query_take_report(read->borrow.cursor, &result)) {
        read->status = TC_JUDGMENT_READ_INVALIDATED;
        fprintf(out, "(queried %s stale)\n", name);
        return !ferror(out);
    }
    bool ok = judgment_write_result(read->program, read->borrow.view.terms, &read->formation,
                                    read->query, read->borrow.frame, &read->remaining, &result, false, out);
    tc_call_report_free(&result);
    return ok;
}

void tc_judgment_read_close(TcJudgmentRead *read) {
    if (!read) return;
    judgment_borrow_close(&read->borrow);
    judgment_sites_close(&read->sites);
    free(read);
}

int tc_judgments_run_on(TcJudgments *program, TcProgram *store, const TcInterpretation *how,
                        const TcJudgmentStore *host, FILE *out, FILE *err) {
    uint64_t budget = how->budget;
    TcTerms *terms = tc_program_terms(store);
    ProgramView formation = tc_program_view(store);
    for (size_t i = 0; i < formation.rules; ++i) {
        if (formation.rule[i].contextual) continue;
        fputs("error: an explicit query program uses a command to advance its store\n", err);
        return 2;
    }
    const tc_call_provider *providers = tc_set_providers;
    size_t nproviders = tc_set_nproviders;
    JudgmentSites sites;
    if (!judgment_sites_open(program, (JudgmentProof){terms, &formation, how}, &sites)) return 1;
    const tc_call_rule *rules = sites.rules;
    size_t nsites = sites.count;
    JudgmentEntry entry = {0};
    if (program->nreceipt) {
        judgment_replay(program, store, &formation, rules, nsites, host, &entry, budget, out);
        judgment_entry_free(&entry);
        judgment_sites_close(&sites);
        return ferror(out) ? 1 : 0;
    }
    int status_code = 0;
    for (size_t i = 0; i < program->nqueries; ++i) {
        if (host) judgment_entry_free(&entry);
        JudgmentQuery query = program->queries[i];
        const JudgmentMode *mode = &program->modes[query.mode];
        const char *name = mode->name;
        bool publish = mode->command;
        uint64_t remaining = budget;
        tr_verdict formed = judgment_check_input(program, terms, &formation, query, &remaining);
        if (formed != TR_ADMITTED) {
            judgment_write_refusal(out, name, formed);
            continue;
        }
        bool borrow = host && host->revision && !publish;
        if (!borrow && !entry.frame && !judgment_entry(program, store, host, &entry)) {
            fputs("error: could not read the entry store as closed terms\n", err);
            status_code = 2;
            break;
        }
        JudgmentBorrow reading = {0};
        tc_call_report result;
        bool stale = false;
        if (borrow) {
            reading.view = (JudgmentReadView){
                .host = host, .context = program->context, .terms = tc_program_terms(store),
                .revision = host->revision(host->ops.store)};
            if (!judgment_borrow_start(&reading, query, &sites, (size_t)budget, providers, nproviders)) {
                judgment_borrow_close(&reading);
                status_code = 1;
                break;
            }
            while (tc_query_advance(reading.cursor, SIZE_MAX, NULL) == TC_QUERY_PAUSED) {}
            stale = !tc_query_take_report(reading.cursor, &result);
            if (stale) result = (tc_call_report){.verdict = TR_NO_VERDICT};
        } else if (publish && host) {
            tc_prepared_admission *proposal = NULL;
            tr_firing_ext authority = {.has_budget = true, .budget = budget};
            tc_admission_options options = {
                .authority = &authority, .providers = providers, .nproviders = nproviders,
                .version = host->revision ? judgment_read_version : NULL, .version_data = (void *)host};
            tc_admission_status status = tc_prepare_admission(entry.frame, rules, nsites,
                query.mode, query.input, (size_t)budget, &options, &proposal, &result);
            if (host->revision && host->revision(host->ops.store) != entry.revision)
                status = TC_ADMISSION_STALE;
            if (status == TC_ADMISSION_PREPARED) {
                tc_admission_view view;
                status = tc_check_admission(entry.frame, proposal);
                if (status == TC_ADMISSION_PREPARED)
                    status = tc_admission_inspect(proposal, &view) ?
                        judgment_commit(program, tc_program_terms(store), host, &entry, view, out) :
                        TC_ADMISSION_UNAVAILABLE;
            }
            stale = status == TC_ADMISSION_STALE;
            result.verdict = status == TC_ADMISSION_PUBLISHED ? TR_ADMITTED :
                             status == TC_ADMISSION_REFUSED ? TR_REFUSED :
                             status == TC_ADMISSION_EXHAUSTED ? TR_BUDGET_EXHAUSTED : TR_NO_VERDICT;
            tc_prepared_admission_free(proposal);
        } else if (publish) {
            result = tc_run_admission_with(entry.frame, rules, nsites, query.mode, query.input,
                                           (size_t)budget, NULL, providers, nproviders);
        } else {
            result = tc_run_calls_with(entry.frame, rules, nsites, query.mode, query.input,
                                       NULL, 0, (size_t)budget, providers, nproviders);
        }
        if (!judgment_write_result(program, terms, &formation, query, borrow ? reading.frame : entry.frame,
                                   &remaining, &result, stale, out))
            status_code = 1;
        tc_call_report_free(&result);
        judgment_borrow_close(&reading);
    }
    judgment_entry_free(&entry);
    judgment_sites_close(&sites);
    return status_code ? status_code : ferror(out) ? 1 : 0;
}

int tc_judgments_run(TcJudgments *program, TcProgram *store, const TcInterpretation *how, FILE *out, FILE *err) {
    return tc_judgments_run_on(program, store, how, NULL, out, err);
}
