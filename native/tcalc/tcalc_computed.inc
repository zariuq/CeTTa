/* Judgments about numbers that the machine answers.
 *
 *     (compute (J PATTERN ..) (OPERATION VARIABLE ..))
 *
 * says how to find the answers of J where its inputs are as the patterns say, and the variables stand for numbers in
 * the digits of the program (tcalc_digits.h): by an operation of tcalc_natural.h. What it finds is the only answer, and
 * where it finds none there is none. That is a strategy and no rule of the logic, so the inferences of J have to derive
 * the same of these numbers. They answer every other question: one with an input that is no number, and one that expects
 * something else than a number. The step of a computed answer has no premises, and its replay computes it again. */

/* The first way to compute answers of this judgment, counted from one, or zero. */
static uint32_t computed_ways(const TcJudgments *program, uint32_t judgment) {
    return judgment < program->nmodes ? program->modes[judgment].computed : 0;
}

/* Whether the machine answers questions of this judgment, and an answer of it can have this in one of its places. */
static bool judgment_computes(void *data, uint32_t judgment, tr_term part) {
    const TcJudgments *program = ((const JudgmentSites *)data)->program;
    size_t digits;
    return computed_ways(program, judgment) &&
           (!part || tc_digits_count(tr_ctx_table(program->context), tr_value_written(program->context, part), &digits));
}

/* A part of a pattern is an unknown or a closed term. An unknown has one value in all its places. */
static bool computed_part(const tr_ctx *context, const JudgmentComputed *way, tr_term pattern, tr_term value, tr_term *taken) {
    if (tr_term_kind(context, pattern) != TR_LOCAL) return pattern == value;
    for (uint32_t k = 0; k < COMPUTED_TAKEN; ++k) {
        if (way->taken[k] != pattern) continue;
        if (taken[k] && taken[k] != value) return false;
        taken[k] = value;
    }
    return true;
}

/* Whether the inputs are as the patterns say. The unknowns that the operation takes have their values then. */
static bool computed_match(const tr_ctx *context, const JudgmentComputed *way, tr_term input, tr_term *taken) {
    for (uint32_t i = 0; i < tr_term_arity(context, way->pattern); ++i) {
        tr_term pattern = tr_term_arg(context, way->pattern, i), value = tr_term_arg(context, input, i);
        if (computed_part(context, way, pattern, value, taken)) continue;
        uint32_t parts = tr_term_arity(context, pattern);
        if (tr_term_kind(context, pattern) != TR_APP || tr_term_kind(context, value) != TR_APP || !parts ||
            tr_term_symbol(context, pattern) != tr_term_symbol(context, value)) return false;
        for (uint32_t j = 0; j < parts; ++j)
            if (!computed_part(context, way, tr_term_arg(context, pattern, j), tr_term_arg(context, value, j), taken)) return false;
    }
    return true;
}

/* What the operation is given. */
typedef struct {
    bool digit[3];
    TcTerm number[TC_NATURAL_IN];
    size_t digits[TC_NATURAL_IN];
} ComputedInput;

/* False if one of the values is no digit or no number. */
static bool computed_input(const TcJudgments *program, const JudgmentComputed *way, tr_term input, ComputedInput *given) {
    const TcNaturalShape *shape = &tc_natural_shape[way->operation];
    tr_term taken[COMPUTED_TAKEN] = {TR_NONE};
    if (!computed_match(program->context, way, input, taken)) return false;
    *given = (ComputedInput){0};
    for (uint32_t k = 0; k < shape->digits; ++k) {
        TcTerm digit = tr_value_written(program->context, taken[k]);
        if (digit != program->digit[0] && digit != program->digit[1]) return false;
        given->digit[k] = digit == program->digit[1];
    }
    for (uint32_t k = 0; k < shape->in; ++k) {
        given->number[k] = tr_value_written(program->context, taken[shape->digits + k]);
        if (!tc_digits_count(tr_ctx_table(program->context), given->number[k], &given->digits[k])) return false;
    }
    return true;
}

/* Why the operation was not carried out, or what it found could not be kept. */
static tr_verdict computed_limit(tr_ctx *context, TcNaturalAnswer why) {
    tr_ctx_set_limit(context, why == TC_NATURAL_LIMIT ? TR_BUDGET : why == TC_NATURAL_TOO_LARGE ? TR_NUMBER : TR_MEMORY);
    return TR_BUDGET_EXHAUSTED;
}

/* A unit of work stands for this many words that are read, written or multiplied. */
enum { COMPUTED_WORDS = 64 };

static tr_verdict computed_answer(const TcJudgments *program, const JudgmentComputed *way, const ComputedInput *given,
                                  size_t *work, tr_term *output) {
    const TcNaturalShape *shape = &tc_natural_shape[way->operation];
    tr_ctx *context = program->context;
    TcTerms *terms = tr_ctx_table(context);
    TcNatural *in = program->numbers->in, *out = program->numbers->out;
    uint64_t most = (*work < UINT64_MAX / COMPUTED_WORDS ? *work : UINT64_MAX / COMPUTED_WORDS) * COMPUTED_WORDS, left = most;
    for (uint32_t k = 0; k < shape->in; ++k) {
        size_t words = (given->digits[k] + 63) / 64;
        if (!tc_natural_room(&in[k], words))
            return computed_limit(context, words > TC_NATURAL_WORDS ? TC_NATURAL_TOO_LARGE : TC_NATURAL_NO_MEMORY);
        tc_digits_read(terms, given->number[k], in[k].word);
        in[k].count = words;
    }
    TcNaturalAnswer found = tc_natural_compute(way->operation, given->digit, in, out, &left);
    if (found == TC_NATURAL_LIMIT) *work = 0;
    else *work -= (size_t)((most - left + COMPUTED_WORDS - 1) / COMPUTED_WORDS);
    if (found == TC_NATURAL_NOTHING) return TR_REFUSED;
    if (found != TC_NATURAL_FOUND) return computed_limit(context, found);
    tr_term place[TC_NATURAL_OUT];
    for (uint32_t k = 0; k < shape->out; ++k) {
        TcTerm number = tc_digits_term(terms, out[k].word, out[k].count);
        place[k] = number ? tr_term_of(context, number) : TR_NONE;
        if (!place[k]) return computed_limit(context, TC_NATURAL_NO_MEMORY);
    }
    *output = tr_app(context, way->answer, place);
    return *output ? TR_ADMITTED : computed_limit(context, TC_NATURAL_NO_MEMORY);
}

/* See `computed` in TcInputViews. */
static tr_verdict judgment_computed(void *data, uint32_t judgment, tr_term input, size_t *work, tr_term *output) {
    const TcJudgments *program = ((const JudgmentSites *)data)->program;
    for (uint32_t at = computed_ways(program, judgment); at; at = program->computed[at - 1].next) {
        const JudgmentComputed *way = &program->computed[at - 1];
        ComputedInput given;
        if (computed_input(program, way, input, &given)) return computed_answer(program, way, &given, work, output);
    }
    return TR_NO_VERDICT;
}

/* Whether a question expects something of its answer that no computed one has. */
static bool judgment_beyond_numbers(JudgmentSites *sites, uint32_t judgment, tr_term expected) {
    const tr_ctx *context = sites->program->context;
    if (!expected || !judgment_computes(sites, judgment, TR_NONE)) return false;
    for (uint32_t i = 0; i < tr_term_arity(context, expected); ++i)
        if (!judgment_computes(sites, judgment, tr_term_arg(context, expected, i))) return true;
    return false;
}

static bool computed_closed(const tr_ctx *context, tr_term term) {
    uint32_t names;
    return tr_term_closed_scope(context, term, &names);
}

/* Each pattern is a variable, a closed term, or a constructor of such parts. */
static bool computed_patterns(const tr_ctx *context, tr_term patterns) {
#define PART(term) (tr_term_kind(context, term) == TR_LOCAL || computed_closed(context, term))
    for (uint32_t i = 0; i < tr_term_arity(context, patterns); ++i) {
        tr_term pattern = tr_term_arg(context, patterns, i);
        if (PART(pattern)) continue;
        if (tr_term_kind(context, pattern) != TR_APP || tr_own_operation(tr_symbol_name(context, tr_term_symbol(context, pattern)))) return false;
        for (uint32_t j = 0; j < tr_term_arity(context, pattern); ++j)
            if (!PART(tr_term_arg(context, pattern, j))) return false;
    }
    return true;
#undef PART
}

/* Whether each output has this sort, whatever the inputs are. */
static bool computed_sorts(TcTerms *terms, const JudgmentMode *mode, TcTerm sort) {
    if (!mode->outputs || (!mode->sorts && !mode->telescope)) return true;
    if (!sort) return false;
    for (uint32_t i = 0; !mode->telescope && i < mode->outputs; ++i)
        if (!tc_same_sort(terms, tc_item(terms, mode->sorts, mode->inputs + i + 1), sort)) return false;
    TcTerm type = mode->telescope, domain, abstraction;
    for (uint32_t i = 0; type && i < mode->inputs + mode->outputs; ++i) {
        if (!tc_telescope_field(terms, type, &domain, &abstraction) ||
            (judgment_port_position(terms, mode, i) >= mode->inputs && !tc_same_sort(terms, domain, sort))) return false;
        type = tc_item(terms, abstraction, 1);
    }
    return true;
}

/* The variables that the operation takes, each one of the patterns. A name that begins with $_ is that of a part which nobody reads. */
static bool computed_variables(Reader *r, const TcJudgments *program, const Scope *variables, const Form *taken, tr_term *unknown) {
    const char *message = "an operation takes the variables of the patterns, and each of them but those that begin with $_";
    uint32_t count = taken->count - 1;
    for (uint32_t k = 0; k < count; ++k) {
        const Form *name = item_of(r, taken, k + 1);
        for (uint32_t i = 0; name->kind == F_VARIABLE && i < variables->count && !unknown[k]; ++i)
            if (variables->length[i] == name->length && !memcmp(variables->name[i], name->text, name->length) &&
                (name->length < 2 || name->text[1] != '_')) unknown[k] = tr_local(program->context, i);
        if (!unknown[k]) return fail(r, name->line, name->column, message);
    }
    for (uint32_t i = 0; i < variables->count; ++i) {
        bool used = variables->length[i] >= 2 && variables->name[i][1] == '_';
        for (uint32_t k = 0; k < count && !used; ++k) used = unknown[k] == tr_local(program->context, i);
        if (!used) return fail(r, taken->line, taken->column, message);
    }
    return true;
}

static bool computed_add(Reader *r, TcJudgments *program, uint32_t mode, JudgmentComputed way) {
    JudgmentComputed *ways = judgment_grow(program->computed, program->ncomputed, &program->computed_cap, sizeof *ways);
    if (!ways) return no_memory(r);
    program->computed = ways;
    if (!program->numbers && !(program->numbers = calloc(1, sizeof *program->numbers))) return no_memory(r);
    ways[program->ncomputed++] = way;
    uint32_t *end = &program->modes[mode].computed;
    while (*end) end = &ways[*end - 1].next;
    *end = (uint32_t)program->ncomputed;
    return true;
}

/* A declaration of this kind, once all inferences are read. */
static bool judgment_compute_decl(Reader *r, TcTerms *terms, const ProgramView *view, TcJudgments *program, const Form *form) {
    const Form *call = form->count == 3 ? item_of(r, form, 1) : NULL, *taken = call ? item_of(r, form, 2) : NULL;
    const Form *name = taken && taken->kind == F_LIST && taken->count ? item_of(r, taken, 0) : NULL;
    if (!name || name->kind != F_SYMBOL || call->kind != F_LIST)
        return fail(r, form->line, form->column, "a computed judgment is (compute (J PATTERN ..) (OPERATION VARIABLE ..))");
    uint32_t mode = judgment_head_mode(r, program, call), operation = 0;
    bool derived = false;
    for (size_t i = 0; i < program->nrules; ++i) derived |= program->rules[i].judgment == mode && !program->rules[i].admission;
    if (mode == UINT32_MAX || !derived)
        return fail(r, call->line, call->column, "only what inferences derive can be computed");
    while (operation < TC_NATURAL_OPERATIONS && !is_word(r, name, tc_natural_shape[operation].name)) ++operation;
    if (operation == TC_NATURAL_OPERATIONS)
        return fail(r, name->line, name->column, "there is no operation on numbers with this name");
    const JudgmentMode *m = &program->modes[mode];
    const TcNaturalShape *shape = &tc_natural_shape[operation];
    if (call->count - 1 != m->inputs) return fail(r, call->line, call->column, "a pattern stands for each input of the judgment");
    if (taken->count - 1 != (uint32_t)shape->digits + shape->in)
        return fail(r, taken->line, taken->column, "the operation takes another number of values");
    if (shape->out != m->outputs)
        return fail(r, taken->line, taken->column, "the operation gives another number of values than the judgment");
    TcTerm digit[3];
    if (!tc_digits_constructors(terms, digit) || (shape->digits && !r->digit[1]))
        return fail(r, form->line, form->column, shape->digits ?
                    "this operation needs (binary-digits ZERO EVEN ODD OFF ON)" : "an operation needs (binary-digits ZERO EVEN ODD)");
    if (!computed_sorts(terms, m, tc_digits_sort(terms, view)))
        return fail(r, call->line, call->column, "what is computed has the sort of the numbers");
    program->digit[0] = r->digit[0];
    program->digit[1] = r->digit[1];
    JudgmentReader patterns = {.reader = r, .terms = terms, .program = program, .variables.judgment = true};
    bool open = r->open_collections;
    r->open_collections = false;
    JudgmentComputed way = {.operation = (TcNaturalOperation)operation, .pattern = judgment_arguments(&patterns, call, 1, m->inputs),
                            .answer = tr_symbol(program->context, "arguments", m->outputs)};
    bool ok = way.pattern || no_memory(r);
    if (ok && (r->open_collections || !computed_patterns(program->context, way.pattern)))
        ok = fail(r, call->line, call->column, "a pattern is a variable, a closed term, or a constructor of these");
    r->open_collections = open;
    ok = ok && computed_variables(r, program, &patterns.variables, taken, way.taken) && computed_add(r, program, mode, way);
    scope_free(&patterns.variables);
    return ok;
}
