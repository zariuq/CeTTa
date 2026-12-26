#define _XOPEN_SOURCE 700

/*
 * GSLT core: Parsing, recognition and runs over input bytes: authored and compiled
 * parsers, compiled stages and folds, runtime occurrences, proof
 * execution, relation queries and the values results are given as.
 */

#include "native/gslt_core_internal.h"

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
Atom *langdef_expr(Arena *arena, const char *head,
                          Atom **arguments, uint32_t argument_len) {
    Atom **elements;
    Atom *result;
    uint32_t index;
    elements = arena_alloc(arena, sizeof(*elements) * (argument_len + 1u));
    elements[0] = atom_symbol(arena, head);
    for (index = 0u; index < argument_len; index++)
        elements[index + 1u] = arguments[index];
    result = atom_expr(arena, elements, argument_len + 1u);
    return result;
}

static bool langdef_context_text_copy(CettaLdTextV1 *out,
                                      const char *source) {
    CettaLdTextV1 result = {0};
    size_t len;

    if (!out || !source)
        return false;
    len = strlen(source);
    if (len > UINT32_MAX)
        return false;
    if (len > 0u) {
        result.bytes = malloc(len);
        if (!result.bytes)
            return false;
        memcpy(result.bytes, source, len);
    }
    result.len = (uint32_t)len;
    *out = result;
    return true;
}

static bool langdef_context_text_equal(const CettaLdTextV1 *left,
                                       const CettaLdTextV1 *right) {
    return left && right && left->len == right->len &&
        (left->len == 0u ||
         (left->bytes && right->bytes &&
          memcmp(left->bytes, right->bytes, left->len) == 0));
}

bool langdef_context_relation_env_decode(
    Atom *source, CettaLanguageDefRelationEnvV1 *out,
    char *error, size_t error_size) {
    CettaLanguageDefRelationEnvV1 result = {0};
    CettaExprLen row_count;
    CettaExprLen row_index;

    if (!source || !out || source->kind != ATOM_EXPR ||
        !source->expr.elems || source->expr.len < 1u ||
        !atom_is_symbol(source->expr.elems[0], "LangDef:RelationRows"))
        return langdef_set_error(
            error, error_size,
            "contextual relation provider must be a LangDef:RelationRows envelope");
    row_count = source->expr.len - 1u;
    if (row_count > UINT32_MAX)
        return langdef_set_error(
            error, error_size,
            "contextual relation provider has too many rows");
    if (row_count > 0u) {
        result.rows = calloc((size_t)row_count, sizeof(*result.rows));
        if (!result.rows)
            return langdef_set_error(
                error, error_size,
                "contextual relation provider allocation failed");
    }
    result.len = (uint32_t)row_count;
    for (row_index = 0u; row_index < row_count; row_index++) {
        Atom *wire = source->expr.elems[row_index + 1u];
        CettaLanguageDefRelationRowV1 *row = &result.rows[row_index];
        const char *relation;
        Atom *receipt;
        CettaExprLen tuple_len;
        CettaExprLen tuple_index;

        if (!wire || wire->kind != ATOM_EXPR || !wire->expr.elems ||
            wire->expr.len < 3u ||
            !atom_is_symbol(wire->expr.elems[0],
                            "LangDef:RelationRow") ||
            !cetta_langdef_text_arg(wire->expr.elems[1], &relation)) {
            (void)langdef_set_error(
                error, error_size,
                "contextual relation row is malformed");
            goto fail;
        }
        receipt = wire->expr.elems[2];
        if (!receipt || receipt->kind != ATOM_GROUNDED ||
            receipt->ground.gkind != GV_INT || receipt->ground.ival < 0) {
            (void)langdef_set_error(
                error, error_size,
                "contextual relation receipt must be a nonnegative integer");
            goto fail;
        }
        if (!langdef_context_text_copy(&row->relation, relation)) {
            (void)langdef_set_error(
                error, error_size,
                "contextual relation name allocation failed");
            goto fail;
        }
        row->receipt_id = (uint64_t)receipt->ground.ival;
        tuple_len = wire->expr.len - 3u;
        if (tuple_len > UINT32_MAX) {
            (void)langdef_set_error(
                error, error_size,
                "contextual relation tuple is too large");
            goto fail;
        }
        if (tuple_len > 0u) {
            row->tuple = calloc((size_t)tuple_len, sizeof(*row->tuple));
            if (!row->tuple) {
                (void)langdef_set_error(
                    error, error_size,
                    "contextual relation tuple allocation failed");
                goto fail;
            }
        }
        row->tuple_len = (uint32_t)tuple_len;
        for (tuple_index = 0u; tuple_index < tuple_len; tuple_index++) {
            CettaLdPatternAtomV1Status pattern_status =
                CETTA_LD_PATTERN_ATOM_V1_BAD_ARGUMENT;
            if (!cetta_ld_pattern_atom_v1_decode(
                    &row->tuple[tuple_index],
                    wire->expr.elems[tuple_index + 3u],
                    LANGDEF_DEFAULT_REPLAY_DEPTH,
                    LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS,
                    &pattern_status, error, error_size))
                goto fail;
            if (!cetta_ld_pattern_v1_well_scoped(&row->tuple[tuple_index], 0u)) {
                (void)langdef_set_error(
                    error, error_size,
                    "contextual relation rows are well-scoped Patterns: a bound variable lies outside every binder");
                goto fail;
            }
        }
    }
    *out = result;
    return true;

fail:
    language_def_relation_env_free(&result);
    return false;
}

bool langdef_context_relation_query(
    void *opaque, const CettaLdTextV1 *relation,
    const CettaLdPatternV1 *applied_arguments,
    uint32_t argument_len, uint32_t row_index,
    const CettaLdPatternV1 **row, uint32_t *row_len,
    uint64_t *receipt_id, bool *present,
    char *error, size_t error_size) {
    CettaLanguageDefRelationEnvV1 *environment = opaque;
    uint32_t index;
    uint32_t matching_index = 0u;
    (void)applied_arguments;
    (void)argument_len;

    if (!environment || !relation || !row || !row_len ||
        !receipt_id || !present)
        return langdef_set_error(
            error, error_size,
            "contextual relation provider received an invalid request");
    *row = NULL;
    *row_len = 0u;
    *receipt_id = 0u;
    *present = false;
    for (index = 0u; index < environment->len; index++) {
        CettaLanguageDefRelationRowV1 *candidate =
            &environment->rows[index];
        if (!langdef_context_text_equal(&candidate->relation, relation))
            continue;
        if (matching_index == row_index) {
            *row = candidate->tuple;
            *row_len = candidate->tuple_len;
            *receipt_id = candidate->receipt_id;
            *present = true;
            return true;
        }
        matching_index++;
    }
    return true;
}

static Atom *langdef_context_text_atom(Arena *arena,
                                       const CettaLdTextV1 *text) {
    char *copy;
    Atom *result;

    if (!arena || !text || (text->len > 0u && !text->bytes))
        return NULL;
    copy = malloc((size_t)text->len + 1u);
    if (!copy)
        return NULL;
    if (text->len > 0u)
        memcpy(copy, text->bytes, text->len);
    copy[text->len] = '\0';
    result = atom_string(arena, copy);
    free(copy);
    return result;
}

static Atom *langdef_context_trace_atom(
    Arena *arena, const CettaLanguageDefCoreV1 *language,
    const CettaLdCrV1Trace *trace, uint32_t depth) {
    Atom **arguments;
    Atom *result;
    uint32_t premise_index;

    if (!arena || !language || !trace ||
        trace->rule_index >= language->rewrite_len ||
        depth > LANGDEF_DEFAULT_REPLAY_DEPTH)
        return NULL;
    arguments = arena_alloc(
        arena, sizeof(*arguments) * ((size_t)trace->premise_len + 2u));
    arguments[0] = atom_int(arena, trace->rule_index);
    arguments[1] = langdef_context_text_atom(
        arena, &language->rewrites[trace->rule_index].name);
    if (!arguments[1])
        return NULL;
    for (premise_index = 0u; premise_index < trace->premise_len;
         premise_index++) {
        const CettaLdCrV1PremiseEvidence *evidence =
            &trace->premises[premise_index];
        Atom *evidence_arguments[5];

        evidence_arguments[0] = atom_int(arena, evidence->premise_index);
        switch (evidence->kind) {
        case CETTA_LD_PREMISE_FRESHNESS_V1:
            arguments[premise_index + 2u] = langdef_expr(
                arena, "LangDef:FreshnessEvidence",
                evidence_arguments, 1u);
            break;
        case CETTA_LD_PREMISE_CONGRUENCE_V1:
            evidence_arguments[1] = langdef_context_trace_atom(
                arena, language, evidence->as.congruence.step, depth + 1u);
            if (!evidence_arguments[1])
                return NULL;
            arguments[premise_index + 2u] = langdef_expr(
                arena, "LangDef:CongruenceEvidence",
                evidence_arguments, 2u);
            break;
        case CETTA_LD_PREMISE_RELATION_QUERY_V1:
            if (evidence->as.relation_query.receipt_id > INT64_MAX)
                return NULL;
            evidence_arguments[1] = atom_symbol(
                arena,
                evidence->as.relation_query.source ==
                        CETTA_LD_CR_V1_RELATION_BUILTIN
                    ? "LangDef:BuiltInRelation"
                    : "LangDef:ExternalRelation");
            evidence_arguments[2] = atom_int(
                arena, evidence->as.relation_query.row_index);
            evidence_arguments[3] = atom_int(
                arena,
                (int64_t)evidence->as.relation_query.receipt_id);
            arguments[premise_index + 2u] = langdef_expr(
                arena, "LangDef:RelationEvidence",
                evidence_arguments, 4u);
            break;
        case CETTA_LD_PREMISE_FOR_ALL_V1:
        case CETTA_LD_PREMISE_SCOPED_STEP_V1:
            return NULL;
        }
    }
    result = langdef_expr(arena, "LangDef:RuleTrace", arguments,
                          trace->premise_len + 2u);
    return result;
}

Atom *langdef_context_results_atom(
    Arena *arena, const CettaLanguageDefCoreV1 *language,
    const CettaLdCrV1Results *results, char *error, size_t error_size) {
    Atom **arguments;
    uint32_t index;

    if (!arena || !language || !results)
        return NULL;
    arguments = arena_alloc(
        arena, sizeof(*arguments) * ((size_t)results->len + 1u));
    arguments[0] = atom_symbol(
        arena, results->context_fuel_exhausted
            ? "LangDef:ContextFuelExhausted"
            : "LangDef:ContextComplete");
    for (index = 0u; index < results->len; index++) {
        Atom *item_arguments[2];
        CettaLdPatternAtomV1Status pattern_status =
            CETTA_LD_PATTERN_ATOM_V1_BAD_ARGUMENT;
        item_arguments[0] = cetta_ld_pattern_atom_v1_encode(
            arena, &results->items[index].term,
            LANGDEF_DEFAULT_REPLAY_DEPTH,
            LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS,
            &pattern_status, error, error_size);
        item_arguments[1] = langdef_context_trace_atom(
            arena, language, results->items[index].trace, 0u);
        if (!item_arguments[0] || !item_arguments[1]) {
            if (error && error_size > 0u && error[0] == '\0')
                (void)snprintf(
                    error, error_size,
                    "contextual result trace could not be encoded");
            return NULL;
        }
        arguments[index + 1u] = langdef_expr(
            arena, "LangDef:ContextualResult", item_arguments, 2u);
    }
    return langdef_expr(arena, "LangDef:ContextualResults",
                        arguments, results->len + 1u);
}

Atom *langdef_context_term_results_atom(
    Arena *arena, const CettaLanguageDefCoreV1 *language,
    const char *target_category, const CettaLdCrV1Results *results,
    uint64_t codec_work_limit,
    CettaLdGroundTermV1Status *codec_status,
    bool *target_decode_failed,
    char *error, size_t error_size) {
    Atom **arguments;
    uint32_t index;

    if (target_decode_failed)
        *target_decode_failed = false;
    if (!arena || !language || !target_category || !results ||
        !codec_status || !target_decode_failed)
        return NULL;
    arguments = arena_alloc(
        arena, sizeof(*arguments) * ((size_t)results->len + 1u));
    arguments[0] = atom_symbol(
        arena, results->context_fuel_exhausted
            ? "LangDef:ContextFuelExhausted"
            : "LangDef:ContextComplete");
    for (index = 0u; index < results->len; index++) {
        Atom *item_arguments[2];
        item_arguments[0] =
            cetta_language_def_ground_term_v1_from_pattern(
                arena, language, target_category,
                &results->items[index].term,
                LANGDEF_DEFAULT_REPLAY_DEPTH, codec_work_limit,
                codec_status, error, error_size);
        if (!item_arguments[0]) {
            *target_decode_failed = true;
            return NULL;
        }
        item_arguments[1] = langdef_context_trace_atom(
            arena, language, results->items[index].trace, 0u);
        if (!item_arguments[1]) {
            if (error && error_size > 0u && error[0] == '\0')
                (void)snprintf(
                    error, error_size,
                    "contextual result trace could not be encoded");
            return NULL;
        }
        arguments[index + 1u] = langdef_expr(
            arena, "LangDef:ContextualTermResult",
            item_arguments, 2u);
    }
    return langdef_expr(
        arena, "LangDef:ContextualTermResults",
        arguments, results->len + 1u);
}

static bool langdef_result_value(Atom *result, Atom **value_out) {
    if (!cetta_langdef_expr_head(result, "result", 2u) ||
        !atom_is_symbol(result->expr.elems[2], "nil"))
        return false;
    *value_out = result->expr.elems[1];
    return true;
}

static uint32_t authored_parser_work_limit(size_t source_len) {
    const uint64_t minimum = UINT64_C(4000000);
    const uint64_t per_byte = UINT64_C(1024);
    uint64_t limit;

    if (source_len > (UINT64_MAX - minimum) / per_byte)
        return UINT32_MAX;
    limit = minimum + (uint64_t)source_len * per_byte;
    return limit > UINT32_MAX ? UINT32_MAX : (uint32_t)limit;
}

static bool authored_parser_results_agree(
    const PPNativeV1Result *left, const PPNativeV1Result *right) {
    uint32_t index;

    if (!left || !right || left->outcome != right->outcome ||
        left->accepted != right->accepted ||
        left->semantic_result_len != right->semantic_result_len ||
        strcmp(left->forest_digest, right->forest_digest) != 0) {
        return false;
    }
    for (index = 0u; index < left->semantic_result_len; index++) {
        if (!atom_eq(left->semantic_results[index],
                     right->semantic_results[index])) {
            return false;
        }
    }
    return true;
}

static Atom *authored_parser_expected(
    const CettaAuthoredParserV1 *resource,
    const CettaLpNativeUtf8Forest *forest, Arena *arena) {
    Atom **items = NULL;
    uint32_t index;

    if (!resource || !forest || !arena)
        return NULL;
    if (forest->expected_terminal_len > 0u) {
        items = arena_alloc(
            arena, sizeof(*items) * forest->expected_terminal_len);
        if (!items)
            return NULL;
    }
    for (index = 0u; index < forest->expected_terminal_len; index++) {
        uint32_t terminal = forest->expected_terminal_ids[index];
        if (terminal < resource->compiled.pack.terminal_len) {
            items[index] = atom_deep_copy(arena, resource->compiled.pack.terminals[terminal].identity);
        } else {
            const PPNativeV1ForestExtension *extension = &resource->compiled.token_bindings.extension;
            uint32_t id = terminal - resource->compiled.pack.terminal_len;
            if (!resource->compiled.tokenized || id >= extension->terminal_len) return NULL;
            items[index] = atom_deep_copy(arena, extension->terminals[id].identity);
        }
        if (!items[index])
            return NULL;
    }
    return atom_expr(arena, items, forest->expected_terminal_len);
}

static bool authored_parser_resource_outcome(PPNativeV1Outcome outcome) {
    return outcome == PPNATIVE_V1_RECOGNIZER_LIMIT ||
        outcome == PPNATIVE_V1_REPLAY_DEPTH ||
        outcome == PPNATIVE_V1_RESULT_LIMIT;
}

static Atom *authored_parser_incomplete(
    const CettaAuthoredParserV1 *resource, const char *input_sha256,
    const PPNativeV1Result *parsed, const char *backend, Arena *arena) {
    char detail[640];
    (void)snprintf(detail, sizeof(detail), "%s: %s", backend, parsed->detail);
    Atom *arguments[5] = {
        atom_symbol(arena, resource->name),
        atom_string(arena, resource->compiled.binding_sha256),
        atom_string(arena, input_sha256),
        atom_int(arena, parsed->outcome),
        atom_string(arena, detail),
    };
    return langdef_expr(
        arena, "LangDef:AuthoredParseIncomplete", arguments, 5u);
}

typedef struct {
    bool *productions;
    const CettaLpNativeUnicodeRange *ranges;
    CettaLpNativeUnicodeRange *owned_ranges;
    uint32_t range_len;
} AuthoredParserFollowingClassGuard;

typedef struct {
    AuthoredParserFollowingClassGuard *guards;
    uint32_t len;
    bool unresolved;
    char detail[512];
} AuthoredParserFamilySelection;

static void authored_parser_selection_free(AuthoredParserFamilySelection *selection) {
    for (uint32_t i = 0u; i < selection->len; ++i) {
        free(selection->guards[i].productions);
        free(selection->guards[i].owned_ranges);
    }
    free(selection->guards);
    memset(selection, 0, sizeof(*selection));
}

static bool authored_parser_selection_string(const Atom *value) {
    return value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_STRING;
}

static Atom *authored_parser_action_label(const Atom *action) {
    if (!cetta_langdef_expr_head(action, "pa-apply", 2u) ||
        !atom_is_symbol(action->expr.elems[1], "CstRuleV1")) return NULL;
    const Atom *arguments = action->expr.elems[2];
    if (!cetta_langdef_expr_head(arguments, "pa-cons", 2u) ||
        !cetta_langdef_expr_head(arguments->expr.elems[1], "pa-const", 1u)) return NULL;
    return arguments->expr.elems[1]->expr.elems[1];
}

/* These guards select derivation families, not recognizer productions. They
 * are evaluated before semantic child products and never mutate the forest. */
static bool authored_parser_selection_accepts(
    void *context, const PPABIV1Pack *pack,
    const CettaLpNativeUtf8Forest *forest,
    uint32_t node_index, uint32_t production_index) {
    const AuthoredParserFamilySelection *selection = context;
    if (selection->unresolved) return false;
    if (production_index >= pack->production_len) return true;
    const CettaLpNativeUtf8ForestNode *node = &forest->nodes[node_index];
    if (node->scalar_right >= forest->scalar_len) return true;
    uint32_t scalar = forest->codepoints[node->scalar_right];
    for (uint32_t i = 0u; i < selection->len; ++i) {
        const AuthoredParserFollowingClassGuard *guard = &selection->guards[i];
        if (!guard->productions[production_index]) continue;
        uint32_t low = 0u, high = guard->range_len;
        while (low < high) {
            uint32_t middle = low + (high - low) / 2u;
            if (guard->ranges[middle].high < scalar) low = middle + 1u;
            else high = middle;
        }
        if (low < guard->range_len && guard->ranges[low].low <= scalar) return false;
    }
    return true;
}

static bool authored_parser_selection_build(
    const CettaAuthoredParserV1 *resource, Atom *descriptor,
    AuthoredParserFamilySelection *selection, char *error, size_t error_size) {
    if (!cetta_langdef_expr_head(descriptor, "ParserSelectionV1", 1u)) {
        (void)snprintf(error, error_size, "expected ParserSelectionV1 with an ordered guard list");
        return false;
    }
    const PPABIV1Pack *pack = &resource->compiled.pack;
    PPNativeV1PreparedView prepared = {0};
    (void)ppnative_v1_prepared_immutable_view(&resource->prepared, &prepared);
    Atom *list = descriptor->expr.elems[1];
    while (!atom_is_symbol(list, "LNil")) {
        if (!cetta_langdef_expr_head(list, "LCons", 2u)) {
            (void)snprintf(error, error_size, "selection guards must be an LCons/LNil list");
            return false;
        }
        Atom *declaration = list->expr.elems[1];
        list = list->expr.elems[2];
        if (!cetta_langdef_expr_head(declaration, "ParserRejectFollowingClassV1", 2u)) {
            selection->unresolved = true;
            (void)snprintf(selection->detail, sizeof(selection->detail),
                "family selection declaration has no supplied interpretation");
            continue;
        }
        Atom *label = declaration->expr.elems[1];
        Atom *name = declaration->expr.elems[2];
        if (!authored_parser_selection_string(label) || !authored_parser_selection_string(name)) {
            (void)snprintf(error, error_size, "selection labels and class names must be strings");
            return false;
        }
        if (selection->len == UINT32_MAX ||
            (size_t)selection->len + 1u > SIZE_MAX / sizeof(*selection->guards)) return false;
        AuthoredParserFollowingClassGuard *guards = realloc(selection->guards,
            ((size_t)selection->len + 1u) * sizeof(*guards));
        if (!guards) return false;
        selection->guards = guards;
        AuthoredParserFollowingClassGuard *guard = &guards[selection->len++];
        memset(guard, 0, sizeof(*guard));
        guard->productions = calloc(pack->production_len ? pack->production_len : 1u,
                                    sizeof(*guard->productions));
        if (!guard->productions) return false;
        bool found_label = false;
        for (uint32_t i = 0u; i < pack->production_len; ++i) {
            Atom *actual = authored_parser_action_label(pack->productions[i].action);
            if (actual && atom_eq(actual, label)) {
                guard->productions[i] = true;
                found_label = true;
            }
        }
        Atom *class_expression = NULL;
        for (uint32_t i = 0u; i < pack->class_clause_len; ++i) {
            Atom *candidate = pack->class_clauses[i].class_identity;
            Atom *actual = cetta_langdef_expr_head(candidate, "pp-class", 1u)
                ? candidate->expr.elems[1] : NULL;
            if (actual && atom_eq(actual, name)) { class_expression = candidate; break; }
        }
        if (!found_label || !class_expression) {
            selection->unresolved = true;
            (void)snprintf(selection->detail, sizeof(selection->detail),
                !found_label ? "selection label has no authored CST production" :
                               "selection class is absent from the parser authority");
            continue;
        }
        for (uint32_t i = 0u; prepared.terminal_plan && i < pack->terminal_len; ++i) {
            if (pack->terminals[i].kind != PPABI_V1_TERMINAL_CLASS ||
                !atom_eq(pack->terminals[i].class_expression, class_expression)) continue;
            const CettaLpNativeUtf8Terminal *terminal = &prepared.terminal_plan->terminals[i];
            guard->ranges = terminal->ranges;
            guard->range_len = terminal->range_len;
            break;
        }
        /* A declared class need not be a terminal in a tokenized reader.
         * Interpret its existing admitted clauses once for this selection. */
        if (!guard->ranges && !ppnative_v1_class_ranges_build(pack, class_expression,
                &guard->owned_ranges, &guard->range_len, error, error_size)) return false;
        if (guard->owned_ranges) guard->ranges = guard->owned_ranges;
    }
    return true;
}

/* A consumer observes the parse while the replayed values are still owned
 * by the parse result. Its own result is published in place of the
 * observation, so a native composition never copies the borrowed values. */
Atom *authored_parser_parse_values(
    const CettaAuthoredParserV1 *resource,
    bool predictive,
    const uint8_t *bytes, size_t len, uint32_t forest_item_limit,
    bool include_forest, Atom *selection_descriptor, Arena *arena,
    CettaLangdefParseConsumerV1 consume, void *consume_context) {
    PPNativeV1Result parsed;
    CettaParserTokenScanV1 scan;
    Atom *result = NULL;
    char error[512] = {0};
    AuthoredParserFamilySelection selection_plan = {0};
    PPNativeV1FamilySelection selection = {
        .accepts = authored_parser_selection_accepts, .context = &selection_plan};
    const PPNativeV1FamilySelection *selected = selection_descriptor ? &selection : NULL;
    bool unbounded = forest_item_limit == UINT32_MAX;
    uint32_t work_limit = unbounded ? UINT32_MAX : authored_parser_work_limit(len);
    uint32_t result_limit = unbounded ? UINT32_MAX : LANGDEF_DEFAULT_RESULT_LIMIT;
    /* Value replay and AST projection are iterative. Their allowance follows
     * execution work, not a C-stack recursion bound. */
    uint32_t replay_depth = work_limit;
    ppnative_v1_result_init(&parsed);
    /* A consumed observation never leaves this call: its values are built
     * without global interning, as in any detached arena. */
    if (consume)
        parsed.arena.hashcons = NULL;
    cetta_parser_token_scan_v1_init(&scan);
    if (selection_descriptor && !authored_parser_selection_build(resource,
            selection_descriptor, &selection_plan, error, sizeof(error))) goto failed;
    if (resource->compiled.tokenized) {
        if (!cetta_parser_token_runtime_v1_scan_values(&resource->token_runtime,
                bytes, len, work_limit, &scan, error, sizeof(error))) goto failed;
        if (scan.outcome != CETTA_PARSER_TOKEN_SCAN_V1_COMPLETED) {
            Atom *args[] = {atom_int(arena, scan.failure_scalar),
                atom_int(arena, scan.failure_byte), atom_string(arena, scan.detail)};
            result = langdef_expr(arena,
                scan.outcome == CETTA_PARSER_TOKEN_SCAN_V1_WORK_LIMIT
                    ? "ParserIncompleteV1" : "ParserLexicalRejectedV1", args, 3u);
            goto done;
        }
    }
    bool executed;
    bool corridor_completed = false;
    /* Value-only observation may use a locally deterministic execution of
     * the same stored LR program. Full evidence and every unresolved branch
     * continue through the canonical general parser. */
    if (resource->corridor_licensed && !predictive && !resource->compiled.tokenized && !include_forest &&
        unbounded && !selection_plan.unresolved) {
        /* The corridor's unique derivation is replayed as it is recorded;
         * no packed forest is built for a value-only observation. */
        PPNativeV1PreparedView view;
        CettaLpNativeSlrLatticeOutcome outcome;
        CettaLpNativeLrTrace trace = {0};
        if (!ppnative_v1_prepared_immutable_view(&resource->prepared, &view) ||
            !cetta_lp_native_glr_prepared_parse_owned_utf8_deterministic_trace(view.glr,
                view.terminal_plan->terminals, view.terminal_plan->len,
                bytes, len, work_limit, &outcome, &parsed.forest, &trace, error, sizeof(error))) {
            cetta_lp_native_lr_trace_free(&trace); goto failed;
        }
        if (outcome == CETTA_LP_NATIVE_SLR_LATTICE_ACCEPTED) {
            parsed.accepted = true;
            bool replayed = ppnative_v1_finish_values_trace(&parsed, &resource->compiled.pack,
                &trace, replay_depth, result_limit, selected, error, sizeof(error));
            cetta_lp_native_lr_trace_free(&trace);
            if (!replayed) goto failed;
            corridor_completed = parsed.outcome == PPNATIVE_V1_COMPLETED;
        } else if (outcome == CETTA_LP_NATIVE_SLR_LATTICE_RESOURCE_LIMIT) {
            parsed.outcome = PPNATIVE_V1_RECOGNIZER_LIMIT;
            (void)snprintf(parsed.detail, sizeof(parsed.detail),
                "deterministic LR work limit %u", work_limit);
            corridor_completed = true;
        }
        cetta_lp_native_lr_trace_free(&trace);
        if (!corridor_completed) {
            ppnative_v1_result_free(&parsed);
            ppnative_v1_result_init(&parsed);
            if (consume)
                parsed.arena.hashcons = NULL;
        }
    }
    if (corridor_completed) {
        executed = true;
    } else if (predictive && resource->compiled.tokenized) {
        executed = cetta_parser_token_runtime_v1_parse_predictive_values_selected(&resource->token_runtime,
            &resource->predictive, &scan, work_limit, replay_depth,
            result_limit, selected, &parsed, error, sizeof(error));
    } else if (predictive) {
        PPNativeV1PreparedView view;
        executed = ppnative_v1_prepared_immutable_view(&resource->prepared, &view) &&
            cetta_lp_native_predictive_parse_owned_utf8_forest(view.gll, &resource->predictive,
                view.terminal_plan->terminals, view.terminal_plan->len, bytes, len, work_limit,
                &parsed.forest, error, sizeof(error));
        if (executed && parsed.forest.outcome == CETTA_LP_NATIVE_UTF8_FOREST_RESOURCE_LIMIT) {
            parsed.outcome = PPNATIVE_V1_RECOGNIZER_LIMIT;
            (void)snprintf(parsed.detail, sizeof(parsed.detail), "predictive work limit %u", work_limit);
        } else if (executed) {
            parsed.accepted = parsed.forest.root_len != 0u;
            executed = ppnative_v1_finish_values_selected(&parsed, &resource->compiled.pack, NULL,
                replay_depth, result_limit, selected, error, sizeof(error));
        }
    } else {
        executed = resource->compiled.tokenized
          ? cetta_parser_token_runtime_v1_parse_values_selected(&resource->token_runtime,
                &scan, false, work_limit, replay_depth,
                result_limit, selected, &parsed, error, sizeof(error))
          : ppgll_v1_prepared_parse_values_selected(&resource->prepared, bytes, len,
                work_limit, replay_depth,
                result_limit, selected, &parsed, error, sizeof(error));
    }
    if (!executed) goto failed;
    /* a layout grammar was parsed from its text with the layout written
       out: its farthest position is reported in the source */
    if (resource->compiled.tokenized && parsed.outcome != PPNATIVE_V1_CYCLIC_FOREST &&
        (parsed.outcome != PPNATIVE_V1_COMPLETED || !parsed.accepted))
        cetta_parser_token_scan_v1_source_position(&scan, &parsed.forest.farthest_scalar,
                                                   &parsed.forest.farthest_byte);
    if (parsed.outcome == PPNATIVE_V1_CYCLIC_FOREST) {
        Atom *args[] = {atom_bool(arena, parsed.accepted)};
        result = langdef_expr(arena, "ParserCyclicV1", args, 1u);
    } else if (parsed.outcome != PPNATIVE_V1_COMPLETED) {
        Atom *args[] = {atom_int(arena, parsed.forest.farthest_scalar),
            atom_int(arena, parsed.forest.farthest_byte), atom_string(arena, parsed.detail)};
        result = langdef_expr(arena, "ParserIncompleteV1", args, 3u);
    } else if (!parsed.accepted) {
        Atom *expected = authored_parser_expected(resource, &parsed.forest, arena);
        if (!expected) goto failed;
        Atom *args[] = {atom_int(arena, parsed.forest.farthest_scalar),
            atom_int(arena, parsed.forest.farthest_byte), expected};
        result = langdef_expr(arena, "ParserRejectedV1", args, 3u);
    } else if (selection_plan.unresolved) {
        Atom *args[] = {atom_deep_copy(arena, selection_descriptor),
                        atom_string(arena, selection_plan.detail)};
        result = langdef_expr(arena, "ParserSelectionObligationV1", args, 2u);
    } else {
        Atom **values = parsed.semantic_result_len
            ? arena_alloc(arena, sizeof(*values) * parsed.semantic_result_len) : NULL;
        if (parsed.semantic_result_len && !values) goto failed;
        for (uint32_t i = 0u; i < parsed.semantic_result_len; ++i) {
            Atom *value = NULL;
            if (!langdef_result_value(parsed.semantic_results[i], &value)) goto failed;
            if (resource->compiled.tokenized) {
                CettaParserTokenAstOutcomeV1 outcome;
                if (!cetta_parser_token_ast_v1_project_owned_outcome(arena, resource->profile.tokens,
                        &resource->profile.start_sort, &scan.source.view, value,
                        replay_depth, work_limit, &values[i], &outcome, error, sizeof(error))) {
                    if (outcome == CETTA_PARSER_TOKEN_AST_INCOMPLETE_V1) {
                        Atom *args[] = {atom_int(arena, parsed.forest.farthest_scalar),
                            atom_int(arena, parsed.forest.farthest_byte), atom_string(arena, error)};
                        result = langdef_expr(arena, "ParserIncompleteV1", args, 3u);
                        goto done;
                    }
                    goto failed;
                }
            } else values[i] = consume ? value : atom_deep_copy(arena, value);
            if (!values[i]) goto failed;
        }
        Atom *span_args[] = {atom_int(arena, 0), atom_int(arena, len),
            atom_int(arena, 0), atom_int(arena, parsed.forest.scalar_len)};
        Atom *args[] = {atom_expr(arena, values, parsed.semantic_result_len),
            langdef_expr(arena, "ParserSpanV1", span_args, 4u)};
        result = langdef_expr(arena, "ParserAcceptedV1", args, 2u);
    }
    bool retain_forest = include_forest || (selection_descriptor &&
        (selection_plan.unresolved || !parsed.accepted || parsed.outcome == PPNATIVE_V1_CYCLIC_FOREST));
    if (retain_forest && forest_item_limit &&
        (parsed.outcome == PPNATIVE_V1_COMPLETED || parsed.outcome == PPNATIVE_V1_CYCLIC_FOREST)) {
        bool encoded = resource->compiled.tokenized
            ? cetta_parser_token_runtime_v1_materialize(&resource->token_runtime, &scan,
                &parsed, forest_item_limit, error, sizeof(error))
            : ppnative_v1_materialize_canonical_forest(&parsed, &resource->compiled.pack,
                resource->compiled.start_state, forest_item_limit, error, sizeof(error));
        if (!encoded) {
            Atom *args[] = {atom_int(arena, parsed.forest.farthest_scalar),
                atom_int(arena, parsed.forest.farthest_byte), atom_string(arena, error)};
            result = langdef_expr(arena, "ParserIncompleteV1", args, 3u);
        } else {
            Atom *args[] = {result, atom_deep_copy(arena, parsed.canonical_forest)};
            result = langdef_expr(arena, "ParserWithForestV1", args, 2u);
        }
    }
    goto done;
failed:
    {
        Atom *args[] = {atom_string(arena,
            error[0] ? error : "parser value execution failed")};
        result = langdef_expr(arena, "ParserFailureV1", args, 1u);
    }
done:
    if (consume && result)
        result = consume(consume_context, arena, result);
    authored_parser_selection_free(&selection_plan);
    cetta_parser_token_scan_v1_free(&scan);
    ppnative_v1_result_free(&parsed);
    return result;
}

Atom *authored_parser_parse_bytes(
    const CettaAuthoredParserV1 *resource,
    const uint8_t *bytes, size_t len,
    bool include_forest, uint32_t forest_item_limit,
    Arena *arena, GsltCoreRefusal *refusal) {
    PPNativeV1Result parsed;
    PPNativeV1Result checked;
    CettaParserTokenScanV1 token_scan = {0};
    Atom *result = NULL;
    Atom **values = NULL;
    char input_sha256[65];
    char error[512] = {0};
    uint32_t index;

    if (!resource || (!bytes && len > 0u) || !arena || !refusal)
        return NULL;
    cetta_native_sha256_hex(
        bytes ? bytes : (const uint8_t *)"", len, input_sha256);
    ppnative_v1_result_init(&parsed);
    ppnative_v1_result_init(&checked);
    if (resource->compiled.tokenized) {
        cetta_parser_token_scan_v1_init(&token_scan);
        if (!cetta_parser_token_runtime_v1_scan(&resource->token_runtime, bytes, len,
                authored_parser_work_limit(len), &token_scan, error, sizeof(error))) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED, error[0] ? error : "authored lexical execution failed");
            goto done;
        }
        if (token_scan.outcome != CETTA_PARSER_TOKEN_SCAN_V1_COMPLETED) {
            Atom *witness[] = {
                atom_int(arena, token_scan.outcome), atom_int(arena, token_scan.failure_scalar),
                atom_int(arena, token_scan.failure_byte), atom_string(arena, token_scan.detail),
            };
            Atom *args[] = {
                atom_symbol(arena, resource->name), atom_string(arena, resource->compiled.binding_sha256),
                atom_string(arena, input_sha256), atom_deep_copy(arena, resource->profile.tokens->policy),
                langdef_expr(arena, "ParserLexicalWitnessV1", witness, 4u),
            };
            result = langdef_expr(arena, "LangDef:AuthoredLexicalRefusedV1", args, 5u);
            goto done;
        }
    }
    /* Only the evidence shows the forest, and the answer to a cyclic one names it. */
    parsed.without_identity = !include_forest;
again:
    if (!(resource->compiled.tokenized ?
        cetta_parser_token_runtime_v1_parse(&resource->token_runtime, &token_scan, false,
            authored_parser_work_limit(len), LANGDEF_DEFAULT_REPLAY_DEPTH,
            LANGDEF_DEFAULT_RESULT_LIMIT, &parsed, error, sizeof(error))
        : ppgll_v1_prepared_parse(
            &resource->prepared, bytes, len,
            authored_parser_work_limit(len),
            LANGDEF_DEFAULT_REPLAY_DEPTH,
            LANGDEF_DEFAULT_RESULT_LIMIT,
            &parsed, error, sizeof(error)))) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
            error[0] ? error : "authored parser execution failed");
        goto done;
    }
    if (parsed.without_identity && parsed.outcome == PPNATIVE_V1_CYCLIC_FOREST) {
        ppnative_v1_result_free(&parsed);
        ppnative_v1_result_init(&parsed);
        goto again;
    }
    if (authored_parser_resource_outcome(parsed.outcome)) {
        result = authored_parser_incomplete(
            resource, input_sha256, &parsed, "GLL execution incomplete", arena);
        goto done;
    }
    if (include_forest) {
        error[0] = '\0';
        if (!(resource->compiled.tokenized ?
            cetta_parser_token_runtime_v1_parse(&resource->token_runtime, &token_scan, true,
                authored_parser_work_limit(len), LANGDEF_DEFAULT_REPLAY_DEPTH,
                LANGDEF_DEFAULT_RESULT_LIMIT, &checked, error, sizeof(error))
            : ppglr_v1_prepared_parse(
                &resource->prepared, bytes, len,
                authored_parser_work_limit(len),
                LANGDEF_DEFAULT_REPLAY_DEPTH,
                LANGDEF_DEFAULT_RESULT_LIMIT,
                &checked, error, sizeof(error)))) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                error[0] ? error :
                    "independent authored parser check failed");
            goto done;
        }
        if (authored_parser_resource_outcome(checked.outcome)) {
            result = authored_parser_incomplete(
                resource, input_sha256, &checked,
                "independent GLR check incomplete", arena);
            goto done;
        }
        if (!authored_parser_results_agree(&parsed, &checked)) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                "independent authored GLL and GLR results disagree");
            goto done;
        }
    }
    if (include_forest && (parsed.outcome == PPNATIVE_V1_COMPLETED ||
                           parsed.outcome == PPNATIVE_V1_CYCLIC_FOREST)) {
        error[0] = '\0';
        if (!(resource->compiled.tokenized ?
            (cetta_parser_token_runtime_v1_materialize(&resource->token_runtime, &token_scan,
                &parsed, forest_item_limit, error, sizeof(error)) &&
             cetta_parser_token_runtime_v1_materialize(&resource->token_runtime, &token_scan,
                &checked, forest_item_limit, error, sizeof(error)))
            : (ppnative_v1_materialize_canonical_forest(
                &parsed, &resource->compiled.pack,
                resource->compiled.start_state, forest_item_limit,
                error, sizeof(error)) &&
            ppnative_v1_materialize_canonical_forest(
                &checked, &resource->compiled.pack,
                resource->compiled.start_state, forest_item_limit,
                error, sizeof(error))))) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                error[0] ? error :
                    "authored parser forest materialization failed");
            goto done;
        }
        if (!atom_eq(parsed.canonical_forest, checked.canonical_forest)) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                "independent authored GLL and GLR forests disagree");
            goto done;
        }
    }
    if (parsed.outcome == PPNATIVE_V1_CYCLIC_FOREST) {
        Atom *arguments[6] = {
            atom_symbol(arena, resource->name),
            atom_string(arena, resource->compiled.binding_sha256),
            atom_string(arena, input_sha256),
            atom_bool(arena, parsed.accepted),
            atom_string(arena, parsed.forest_digest),
            NULL,
        };
        if (include_forest) {
            arguments[5] = atom_deep_copy(arena, parsed.canonical_forest);
            if (!arguments[5]) {
                result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_RESOURCE, "authored cyclic forest allocation failed");
                goto done;
            }
        }
        result = langdef_expr(arena,
            include_forest ? "LangDef:AuthoredParseEvidenceCyclic"
                           : "LangDef:AuthoredParseCyclic",
            arguments, include_forest ? 6u : 5u);
        goto done;
    }
    if (parsed.outcome != PPNATIVE_V1_COMPLETED) {
        result = authored_parser_incomplete(
            resource, input_sha256, &parsed, "GLL execution incomplete", arena);
        goto done;
    }
    if (!parsed.accepted && resource->compiled.tokenized)
        cetta_parser_token_scan_v1_source_position(&token_scan, &parsed.forest.farthest_scalar,
                                                   &parsed.forest.farthest_byte);
    if (!parsed.accepted) {
        Atom *expected = authored_parser_expected(
            resource, &parsed.forest, arena);
        Atom *arguments[5];
        if (!expected) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                "authored parser expected-set construction failed");
            goto done;
        }
        arguments[0] = atom_symbol(arena, resource->name);
        arguments[1] = atom_string(
            arena, resource->compiled.binding_sha256);
        arguments[2] = atom_string(arena, input_sha256);
        arguments[3] = atom_int(arena, parsed.forest.farthest_byte);
        arguments[4] = expected;
        if (include_forest) {
            Atom *evidence_arguments[7] = {
                arguments[0], arguments[1], arguments[2],
                arguments[3], arguments[4],
                atom_string(arena, parsed.forest_digest),
                atom_deep_copy(arena, parsed.canonical_forest),
            };
            if (!evidence_arguments[5] || !evidence_arguments[6]) {
                result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_RESOURCE,
                    "authored parser rejection evidence allocation failed");
                goto done;
            }
            result = langdef_expr(
                arena, "LangDef:AuthoredParseEvidenceRejected",
                evidence_arguments, 7u);
        } else {
            result = langdef_expr(
                arena, "LangDef:AuthoredParseRejected", arguments, 5u);
        }
        goto done;
    }
    if (parsed.semantic_result_len > 0u) {
        values = arena_alloc(
            arena, sizeof(*values) * parsed.semantic_result_len);
        if (!values) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_RESOURCE,
                "authored parser result allocation failed");
            goto done;
        }
    }
    for (index = 0u; index < parsed.semantic_result_len; index++) {
        Atom *value;
        if (!langdef_result_value(parsed.semantic_results[index], &value)) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                "authored parser returned an open semantic result");
            goto done;
        }
        if (resource->compiled.tokenized) {
            if (!cetta_parser_token_ast_v1_project(arena, resource->profile.tokens,
                    &resource->profile.start_sort, &token_scan.source.view, value,
                    LANGDEF_DEFAULT_REPLAY_DEPTH, authored_parser_work_limit(len),
                    &values[index], error, sizeof(error))) {
                result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED, error[0] ? error : "labelled AST projection failed");
                goto done;
            }
        } else {
            values[index] = atom_deep_copy(arena, value);
        }
        if (!values[index]) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_RESOURCE,
                "authored parser result copy failed");
            goto done;
        }
    }
    {
        Atom *value_list = atom_expr(
            arena, values, parsed.semantic_result_len);
        Atom *arguments[4] = {
            atom_symbol(arena, resource->name),
            atom_string(arena, resource->compiled.binding_sha256),
            atom_string(arena, input_sha256),
            value_list,
        };
        if (include_forest) {
            Atom *evidence_arguments[6] = {
                arguments[0], arguments[1], arguments[2],
                atom_string(arena, parsed.forest_digest),
                atom_deep_copy(arena, parsed.canonical_forest),
                arguments[3],
            };
            if (!evidence_arguments[3] || !evidence_arguments[4]) {
                result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_RESOURCE,
                    "authored parser acceptance evidence allocation failed");
                goto done;
            }
            result = langdef_expr(
                arena, "LangDef:AuthoredParseEvidenceAccepted",
                evidence_arguments, 6u);
        } else {
            result = langdef_expr(
                arena, "LangDef:AuthoredParseAccepted", arguments, 4u);
        }
    }

done:
    ppnative_v1_result_free(&checked);
    ppnative_v1_result_free(&parsed);
    if (resource->compiled.tokenized) cetta_parser_token_scan_v1_free(&token_scan);
    return result;
}

#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
typedef struct {
    Arena *arena;
    const PPOccurrenceFoldV1Plan *plan;
    Atom **values;
    uint32_t value_len;
    uint32_t value_cap;
    bool materialize_values;
    bool committed;
} CettaLangDefCompiledFoldV1;

static bool langdef_compiled_fold_apply(
    void *raw,
    const PPOccurrenceFoldV1Step *step,
    char *error_buf,
    size_t error_buf_size) {
    CettaLangDefCompiledFoldV1 *fold = raw;
    Atom **elements;
    Atom *operation;
    const char *operation_name;
    uint32_t index;

    if (!fold || !fold->arena || !fold->plan || !step || fold->committed)
        return langdef_set_error(error_buf, error_buf_size,
                                 "invalid compiled fold step");
    operation_name = ppoccurrence_fold_v1_operation_name(
        fold->plan, step->operation_id);
    if (!operation_name)
        return langdef_set_error(error_buf, error_buf_size,
                                 "compiled fold step has no operation");
    if (!fold->materialize_values) {
        if (fold->value_len == UINT32_MAX)
            return langdef_set_error(error_buf, error_buf_size,
                                     "compiled fold result is too large");
        fold->value_len++;
        return true;
    }
    elements = arena_alloc(
        fold->arena, sizeof(*elements) * ((size_t)step->value_len + 1u));
    elements[0] = atom_symbol(fold->arena, operation_name);
    for (index = 0u; index < step->value_len; index++) {
        const PPOccurrenceFoldV1Value *value = &step->values[index];
        const char *role_name = ppoccurrence_fold_v1_role_name(
            fold->plan, value->role_id);
        char *text;
        if (!role_name || memchr(value->bytes, 0, value->byte_len) != NULL)
            return langdef_set_error(
                error_buf, error_buf_size,
                "compiled fold value cannot be represented as text");
        text = arena_alloc(fold->arena, value->byte_len + 1u);
        memcpy(text, value->bytes, value->byte_len);
        text[value->byte_len] = '\0';
        elements[index + 1u] = atom_expr2(
            fold->arena, atom_symbol(fold->arena, role_name),
            atom_string(fold->arena, text));
    }
    operation = atom_expr(
        fold->arena, elements, (CettaExprLen)(step->value_len + 1u));
    if (fold->value_len == fold->value_cap) {
        uint32_t next_cap = fold->value_cap ? fold->value_cap * 2u : 32u;
        Atom **next;
        if (next_cap < fold->value_cap)
            return langdef_set_error(error_buf, error_buf_size,
                                     "compiled fold result is too large");
        next = realloc(fold->values, sizeof(*next) * next_cap);
        if (!next)
            return langdef_set_error(error_buf, error_buf_size,
                                     "cannot allocate compiled fold result");
        fold->values = next;
        fold->value_cap = next_cap;
    }
    fold->values[fold->value_len++] = operation;
    return true;
}

static bool langdef_compiled_fold_commit(void *raw,
                                         char *error_buf,
                                         size_t error_buf_size) {
    CettaLangDefCompiledFoldV1 *fold = raw;
    if (!fold || fold->committed)
        return langdef_set_error(error_buf, error_buf_size,
                                 "invalid compiled fold commit");
    fold->committed = true;
    return true;
}

static void langdef_compiled_fold_abort(void *raw) {
    CettaLangDefCompiledFoldV1 *fold = raw;
    if (!fold)
        return;
    fold->value_len = 0u;
    fold->committed = false;
}

typedef struct {
    uint32_t role_id;
    uint8_t *bytes;
    size_t byte_len;
} CettaLangDefRuntimeValueV1;

typedef struct {
    uint32_t source_id;
    uint32_t operation_id;
    uint32_t production_index;
    uint32_t left_scalar;
    uint32_t right_scalar;
    uint32_t left_byte;
    uint32_t right_byte;
    CettaLangDefRuntimeValueV1 *values;
    uint32_t value_len;
} CettaLangDefRuntimeOccurrenceV1;

typedef struct {
    const PPOccurrenceFoldV1Plan *plan;
    CettaLangDefRuntimeOccurrenceV1 *occurrences;
    uint32_t occurrence_len;
    uint32_t occurrence_cap;
    bool committed;
} CettaLangDefRuntimeOccurrenceCollectorV1;

static void langdef_runtime_occurrence_collector_clear(
    CettaLangDefRuntimeOccurrenceCollectorV1 *collector) {
    uint32_t occurrence_index;
    if (!collector)
        return;
    for (occurrence_index = 0u;
         occurrence_index < collector->occurrence_len;
         occurrence_index++) {
        CettaLangDefRuntimeOccurrenceV1 *occurrence =
            &collector->occurrences[occurrence_index];
        uint32_t value_index;
        for (value_index = 0u;
             value_index < occurrence->value_len;
             value_index++) {
            free(occurrence->values[value_index].bytes);
        }
        free(occurrence->values);
    }
    free(collector->occurrences);
    collector->occurrences = NULL;
    collector->occurrence_len = 0u;
    collector->occurrence_cap = 0u;
    collector->committed = false;
}

static bool langdef_runtime_occurrence_apply(
    void *raw,
    const PPOccurrenceFoldV1Step *step,
    char *error_buf,
    size_t error_buf_size) {
    CettaLangDefRuntimeOccurrenceCollectorV1 *collector = raw;
    CettaLangDefRuntimeOccurrenceV1 staged = {0};
    uint32_t value_index;

    if (!collector || !collector->plan || !step || collector->committed ||
        step->operation_id >= collector->plan->operation_len) {
        return langdef_set_error(
            error_buf, error_buf_size,
            "runtime occurrence collector received an invalid step");
    }
    if (step->value_len > 0u) {
        staged.values = calloc(step->value_len, sizeof(*staged.values));
        if (!staged.values) {
            return langdef_set_error(
                error_buf, error_buf_size,
                "cannot allocate runtime occurrence values");
        }
    }
    staged.source_id = step->source_id;
    staged.operation_id = step->operation_id;
    staged.production_index = step->production_index;
    staged.left_scalar = step->left_scalar;
    staged.right_scalar = step->right_scalar;
    staged.left_byte = step->left_byte;
    staged.right_byte = step->right_byte;
    staged.value_len = step->value_len;
    for (value_index = 0u; value_index < step->value_len; value_index++) {
        const PPOccurrenceFoldV1Value *source = &step->values[value_index];
        CettaLangDefRuntimeValueV1 *target = &staged.values[value_index];
        if (source->role_id >= collector->plan->role_len ||
            source->byte_len > UINT32_MAX) {
            langdef_set_error(
                error_buf, error_buf_size,
                "runtime occurrence value exceeds its admitted domain");
            goto fail;
        }
        target->role_id = source->role_id;
        target->byte_len = source->byte_len;
        if (source->byte_len > 0u) {
            target->bytes = malloc(source->byte_len);
            if (!target->bytes) {
                langdef_set_error(
                    error_buf, error_buf_size,
                    "cannot copy a runtime occurrence value");
                goto fail;
            }
            memcpy(target->bytes, source->bytes, source->byte_len);
        }
    }
    if (collector->occurrence_len == collector->occurrence_cap) {
        uint32_t next_cap = collector->occurrence_cap
            ? collector->occurrence_cap * 2u : 64u;
        CettaLangDefRuntimeOccurrenceV1 *next;
        if (next_cap <= collector->occurrence_cap) {
            langdef_set_error(
                error_buf, error_buf_size,
                "runtime occurrence stream is too large");
            goto fail;
        }
        next = realloc(
            collector->occurrences, sizeof(*next) * next_cap);
        if (!next) {
            langdef_set_error(
                error_buf, error_buf_size,
                "cannot grow the runtime occurrence stream");
            goto fail;
        }
        collector->occurrences = next;
        collector->occurrence_cap = next_cap;
    }
    collector->occurrences[collector->occurrence_len++] = staged;
    return true;

fail:
    for (value_index = 0u; value_index < staged.value_len; value_index++)
        free(staged.values[value_index].bytes);
    free(staged.values);
    return false;
}

static bool langdef_runtime_occurrence_commit(
    void *raw, char *error_buf, size_t error_buf_size) {
    CettaLangDefRuntimeOccurrenceCollectorV1 *collector = raw;
    if (!collector || collector->committed) {
        return langdef_set_error(
            error_buf, error_buf_size,
            "runtime occurrence collector cannot commit");
    }
    collector->committed = true;
    return true;
}

static void langdef_runtime_occurrence_abort(void *raw) {
    langdef_runtime_occurrence_collector_clear(raw);
}

static bool langdef_runtime_role_admitted(
    const PPOccurrenceFoldV1Plan *plan,
    const CettaLangDefRuntimeOccurrenceV1 *occurrence,
    uint32_t role_id) {
    uint32_t binding_index;
    const PPOccurrenceFoldV1ProductionBinding *binding;
    const PPOccurrenceFoldV1Contract *contract;
    uint32_t transition_index;

    if (!plan || !occurrence ||
        occurrence->production_index >= plan->cursor_production_len)
        return false;
    binding_index =
        plan->production_binding_by_index[occurrence->production_index];
    if (binding_index == UINT32_MAX || binding_index >= plan->production_len)
        return false;
    binding = &plan->productions[binding_index];
    if (binding->contract_index >= plan->contract_len)
        return false;
    contract = &plan->contracts[binding->contract_index];
    for (transition_index = 0u;
         transition_index < contract->transition_len;
         transition_index++) {
        const PPOccurrenceFoldV1Transition *transition =
            &plan->transitions[
                contract->transition_begin + transition_index];
        if (transition->kind == PPOCCURRENCE_FOLD_V1_TRANSITION_ROLE &&
            transition->role_id == role_id)
            return true;
    }
    return false;
}

static Atom *langdef_runtime_byte_values(
    Arena *arena, const uint8_t *bytes, size_t len) {
    Atom *result = atom_symbol(arena, "ByteValuesNilV1");
    while (len > 0u) {
        Atom *arguments[2];
        len--;
        arguments[0] = atom_int(arena, bytes[len]);
        arguments[1] = result;
        result = langdef_expr(arena, "ByteValuesConsV1", arguments, 2u);
    }
    return result;
}

static Atom *langdef_runtime_values_tree(
    Arena *arena, Atom *const *values, uint32_t begin, uint32_t end) {
    Atom *arguments[2];
    uint32_t middle;
    if (begin == end)
        return atom_symbol(arena, "ValuesTreeEmptyV1");
    if (end - begin == 1u) {
        arguments[0] = values[begin];
        return langdef_expr(arena, "ValuesTreeLeafV1", arguments, 1u);
    }
    middle = begin + (end - begin) / 2u;
    arguments[0] = langdef_runtime_values_tree(
        arena, values, begin, middle);
    arguments[1] = langdef_runtime_values_tree(
        arena, values, middle, end);
    return langdef_expr(arena, "ValuesTreeNodeV1", arguments, 2u);
}

static Atom *langdef_runtime_values_sequence(
    Arena *arena, Atom *const *values, uint32_t len) {
    Atom *arguments[2];
    arguments[0] = langdef_runtime_values_tree(arena, values, 0u, len);
    arguments[1] = atom_symbol(arena, "ValuesTreeStackNilV1");
    return langdef_expr(arena, "ValuesSequenceV1", arguments, 2u);
}

static Atom *langdef_runtime_digest_atom(Arena *arena, const char *digest) {
    char identity[72];
    if (!digest)
        return NULL;
    if (strncmp(digest, "sha256-", 7u) == 0)
        return atom_symbol(arena, digest);
    if (strlen(digest) != 64u)
        return NULL;
    snprintf(identity, sizeof(identity), "sha256-%s", digest);
    return atom_symbol(arena, identity);
}

static Atom *langdef_runtime_roles(
    Arena *arena,
    const PPOccurrenceFoldV1Plan *plan,
    const CettaLangDefRuntimeOccurrenceV1 *occurrence) {
    Atom *roles = atom_symbol(arena, "StateRuntimeRolesNilV1");
    uint32_t role_id;
    for (role_id = plan->role_len; role_id > 0u; role_id--) {
        uint32_t selected_role = role_id - 1u;
        uint32_t count = 0u;
        uint32_t value_index;
        Atom **values;
        Atom *value_sequence;
        Atom *arguments[4];
        bool admitted = langdef_runtime_role_admitted(
            plan, occurrence, selected_role);
        for (value_index = 0u;
             value_index < occurrence->value_len;
             value_index++) {
            if (occurrence->values[value_index].role_id == selected_role)
                count++;
        }
        if (!admitted && count == 0u)
            continue;
        values = count ? malloc(sizeof(*values) * count) : NULL;
        if (count && !values) {
            free(values);
            return NULL;
        }
        count = 0u;
        for (value_index = 0u;
             value_index < occurrence->value_len;
             value_index++) {
            const CettaLangDefRuntimeValueV1 *value =
                &occurrence->values[value_index];
            Atom *source_arguments[2];
            Atom *runtime_source_value;
            Atom *state_source_arguments[1];
            SymbolId symbol;
            if (value->role_id != selected_role)
                continue;
            symbol = symbol_intern_bytes(
                g_symbols, value->bytes, (uint32_t)value->byte_len);
            source_arguments[0] = atom_symbol_id(arena, symbol);
            source_arguments[1] = langdef_runtime_byte_values(
                arena, value->bytes, value->byte_len);
            runtime_source_value = langdef_expr(
                arena, "StateRuntimeSourceValueV1",
                source_arguments, 2u);
            state_source_arguments[0] = runtime_source_value;
            values[count] = langdef_expr(
                arena, "StateSourceValueV1",
                state_source_arguments, 1u);
            count++;
        }
        value_sequence = langdef_runtime_values_sequence(
            arena, values, count);
        arguments[0] = atom_symbol(arena, plan->roles[selected_role]);
        arguments[1] = value_sequence;
        arguments[2] = value_sequence;
        arguments[3] = roles;
        roles = langdef_expr(
            arena, "StateRuntimeRolesConsV1", arguments, 4u);
        free(values);
    }
    return roles;
}

static Atom *langdef_runtime_occurrence_stream(
    CettaLangDefV1 *langdef,
    CettaLangDefRuntimeOccurrenceCollectorV1 *collector,
    const char *source_digest,
    Arena *arena) {
    Atom *stream_identity_arguments[3];
    Atom *stream_identity;
    Atom *package_arguments[1];
    Atom *package;
    Atom *tail = atom_symbol(arena, "StateOccurrenceLastTailV1");
    Atom *first = atom_symbol(arena, "StateRuntimeOccurrenceEmptyV1");
    uint32_t index;

    package_arguments[0] = langdef_runtime_digest_atom(
        arena, langdef->compiled_state.compiler_answer_digest);
    if (!package_arguments[0])
        return NULL;
    package = langdef_expr(
        arena, "StateProgramDigestV1", package_arguments, 1u);
    stream_identity_arguments[0] = langdef_runtime_digest_atom(
        arena, langdef->compiled_fold.plan_digest);
    stream_identity_arguments[1] = langdef_runtime_digest_atom(
        arena, source_digest);
    if (!stream_identity_arguments[0] || !stream_identity_arguments[1])
        return NULL;
    stream_identity_arguments[2] = package;
    stream_identity = langdef_expr(
        arena, "StateOccurrenceStreamIdentityV1",
        stream_identity_arguments, 3u);

    for (index = collector->occurrence_len; index > 0u; index--) {
        const CettaLangDefRuntimeOccurrenceV1 *occurrence =
            &collector->occurrences[index - 1u];
        const char *operation_name = ppoccurrence_fold_v1_operation_name(
            &langdef->compiled_fold, occurrence->operation_id);
        Atom *identity_arguments[2];
        Atom *source_identity_arguments[2];
        Atom *position_arguments[5];
        Atom *occurrence_arguments[5];
        Atom *roles;
        Atom *current;
        if (!operation_name)
            return NULL;
        identity_arguments[0] = stream_identity;
        identity_arguments[1] = atom_int(arena, index - 1u);
        source_identity_arguments[0] = langdef_runtime_digest_atom(
            arena, source_digest);
        if (!source_identity_arguments[0])
            return NULL;
        source_identity_arguments[1] = atom_int(
            arena, occurrence->source_id);
        position_arguments[0] = langdef_expr(
            arena, "SourceIdentityV1", source_identity_arguments, 2u);
        position_arguments[1] = atom_int(arena, occurrence->left_scalar);
        position_arguments[2] = atom_int(arena, occurrence->right_scalar);
        position_arguments[3] = atom_int(arena, occurrence->left_byte);
        position_arguments[4] = atom_int(arena, occurrence->right_byte);
        roles = langdef_runtime_roles(
            arena, &langdef->compiled_fold, occurrence);
        if (!roles)
            return NULL;
        occurrence_arguments[0] = langdef_expr(
            arena, "StateOccurrenceIdentityV1",
            identity_arguments, 2u);
        occurrence_arguments[1] = atom_symbol(arena, operation_name);
        occurrence_arguments[2] = langdef_expr(
            arena, "SourcePositionV1", position_arguments, 5u);
        occurrence_arguments[3] = roles;
        occurrence_arguments[4] = tail;
        current = langdef_expr(
            arena, "StateRuntimeOccurrenceV1",
            occurrence_arguments, 5u);
        first = current;
        {
            Atom *next_arguments[1] = {current};
            tail = langdef_expr(
                arena, "StateOccurrenceNextTailV1",
                next_arguments, 1u);
        }
    }
    {
        Atom *stream_arguments[3] = {package, stream_identity, first};
        return langdef_expr(
            arena, "StateRuntimeOccurrenceStreamV1",
            stream_arguments, 3u);
    }
}

typedef struct {
    PPOccurrenceFoldV1Backend state;
    PPOccurrenceFoldV1Backend fold;
    const PPRelationalStateProgramV1Plan *state_plan;
} CettaLangDefCompiledStagesV1;

static bool langdef_compiled_stages_apply(
    void *raw,
    const PPOccurrenceFoldV1Step *step,
    char *error_buf,
    size_t error_buf_size) {
    CettaLangDefCompiledStagesV1 *stages = raw;
    if (!stages ||
        !stages->state.apply(stages->state.context, step,
                             error_buf, error_buf_size))
        return false;
    if (pprelational_state_program_v1_operation_resolves_source(
            stages->state_plan, step->operation_id))
        return true;
    return stages->fold.apply(stages->fold.context, step,
                              error_buf, error_buf_size);
}

static bool langdef_compiled_stages_commit(
    void *raw, char *error_buf, size_t error_buf_size) {
    CettaLangDefCompiledStagesV1 *stages = raw;
    return stages &&
           stages->state.commit(stages->state.context,
                                error_buf, error_buf_size) &&
           stages->fold.commit(stages->fold.context,
                               error_buf, error_buf_size);
}

static void langdef_compiled_stages_abort(void *raw) {
    CettaLangDefCompiledStagesV1 *stages = raw;
    if (!stages)
        return;
    stages->state.abort(stages->state.context);
    stages->fold.abort(stages->fold.context);
}

static bool langdef_compiled_stages_nested_commit(
    void *raw, char *error_buf, size_t error_buf_size) {
    (void)raw;
    if (error_buf && error_buf_size > 0u)
        error_buf[0] = '\0';
    return true;
}

static void langdef_compiled_stages_nested_abort(void *raw) {
    (void)raw;
}

static Atom *langdef_compiled_state_failure(
    CettaLangDefV1 *langdef,
    const PPRelationalStateProgramV1Run *state_run,
    Arena *arena,
    GsltCoreRefusal *refusal,
    const char *detail) {
    const char *head;
    Atom *arguments[4];

    if (!state_run)
        return gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_REQUEST, "compiled state run is absent");
    if (state_run->receipt.failure ==
            PPRELATIONAL_STATE_FAILURE_V1_REJECTED)
        head = "LangDef:StageRejected";
    else if (state_run->receipt.failure ==
                 PPRELATIONAL_STATE_FAILURE_V1_UNSUPPORTED)
        head = "LangDef:StageUnsupported";
    else if (state_run->receipt.failure ==
                 PPRELATIONAL_STATE_FAILURE_V1_RESOURCE)
        head = "LangDef:StageIncomplete";
    else
        return gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
            detail && detail[0] ? detail : "compiled state execution failed");
    arguments[0] = atom_symbol(arena, langdef->name);
    arguments[1] = atom_string(arena, langdef->pack.pack_digest);
    arguments[2] = atom_string(arena, langdef->compiled_state.plan_digest);
    arguments[3] = atom_string(
        arena, detail && detail[0] ? detail : "state stage failed");
    return langdef_expr(arena, head, arguments, 4u);
}

static PPRelationalStateProofV1Result langdef_proof_extension_execute(
    void *raw_context,
    const PPRelationalStateProofV1Request *request,
    char *error_buf,
    size_t error_buf_size) {
    CettaLangDefV1 *resource = raw_context;
    PPCertificateGSLTRelationalMachineV1Receipt receipt;
    PPCertificateGSLTRelationalMachineV1Result result;
    PPCertificateGSLTArticleV1Limits limits;
    PPCertificateGSLTRelationalMachineV1Workspace *workspace = NULL;

    if (!resource || !resource->proof_extension_ready || !request ||
        !request->store || !request->state_plan) {
        langdef_set_error(error_buf, error_buf_size,
                          "invalid proof-extension execution request");
        return PPRELATIONAL_STATE_PROOF_V1_INVALID;
    }
    limits = ppcertificate_gslt_article_v1_default_limits();
    if (resource->proof_storage_plan_ready &&
        resource->proof_workspace_ready && request->operation &&
        resource->proof_relational.execution.machine) {
        const PPProofStorageCallV1 *call =
            ppproof_storage_plan_v1_call(
                &resource->proof_storage_plan, request->operation,
                request->action_index);
        if (call) {
            const PPProofWorkspacePlanV1 *workspace_plan =
                ppproof_storage_plan_v1_workspace(
                    &resource->proof_storage_plan, request->operation,
                    request->action_index);
            const PPProofRepetitionCachePlanV1 *repetition_cache_plan =
                ppproof_storage_plan_v1_repetition_cache(
                    &resource->proof_storage_plan, request->operation,
                    request->action_index);
            const char *machine =
                resource->proof_relational.execution.machine;
            const char *workspace_carrier =
                request->compressed
                    ? "indexed-stack-proof-call-workspace-v1"
                    : "stack-proof-call-workspace-v1";
            if (!ppproof_storage_call_v1_admits_reusable_workspace(
                    call, request->operation, request->action_index,
                    machine, "proof-call-region-v1") ||
                !ppproof_workspace_plan_v1_admits(
                    workspace_plan, request->operation,
                    request->action_index, machine, workspace_carrier,
                    "proof-call-region-v1") ||
                (resource->proof_storage_plan.repetition_cache_len != 0u &&
                 !ppproof_repetition_cache_plan_v1_admits(
                     repetition_cache_plan, request->operation,
                     request->action_index, machine,
                     "proof-call-region-v1"))) {
                langdef_set_error(
                    error_buf, error_buf_size,
                    "proof workspace realization does not match its generated call site");
                return PPRELATIONAL_STATE_PROOF_V1_INVALID;
            }
            workspace = &resource->proof_workspace;
        }
    }
    if (request->compressed) {
        const PPProofIndexedProgramPlanV1 *indexed_program_plan;
        const PPProofFrameIndexPlanV1 *frame_index_plan;
        PPProofIndexedEffectUnknownV1 indexed_unknown;
        const char *machine;
        PPCertificateGSLTRelationalCompressedInputV1 input = {
            .label = request->label,
            .claim = request->claim,
            .claim_len = request->claim_len,
            .header = request->proof,
            .header_len = request->proof_len,
            .code = request->code,
            .code_len = request->code_len,
        };
        if (!resource->proof_storage_plan_ready ||
            !resource->proof_relational.execution.machine) {
            langdef_set_error(
                error_buf, error_buf_size,
                "compressed proof lacks generated indexed-value admission");
            return PPRELATIONAL_STATE_PROOF_V1_INVALID;
        }
        indexed_program_plan = ppproof_storage_plan_v1_indexed_program(
            &resource->proof_storage_plan,
            resource->proof_relational.execution.machine);
        frame_index_plan = ppproof_storage_plan_v1_frame_index(
            &resource->proof_storage_plan,
            resource->proof_relational.execution.machine);
        machine = resource->proof_relational.execution.machine;
        if (!indexed_program_plan) {
            langdef_set_error(
                error_buf, error_buf_size,
                "compressed proof lacks generated indexed-program admission");
            return PPRELATIONAL_STATE_PROOF_V1_INVALID;
        }
        if (!frame_index_plan) {
            langdef_set_error(
                error_buf, error_buf_size,
                "compressed proof lacks generated frame-index admission");
            return PPRELATIONAL_STATE_PROOF_V1_INVALID;
        }
        indexed_unknown =
            resource->proof_relational.execution.unknown_policy ==
                                  PPRELATIONAL_STACK_PROOF_V1_UNKNOWN_PUSH_CLAIM
                              ? PPPROOF_INDEXED_EFFECT_UNKNOWN_V1_USE
                              : PPPROOF_INDEXED_EFFECT_UNKNOWN_V1_REJECT;
        if (!ppproof_indexed_program_plan_v1_admits(
                indexed_program_plan, request->operation,
                request->action_index, machine,
                request->header_role, request->code_role,
                indexed_program_plan->region, indexed_unknown,
                resource->proof_relational.execution.save_placement,
                resource->proof_relational.execution
                    .header_hypothesis_policy)) {
            langdef_set_error(
                error_buf, error_buf_size,
                "compressed proof indexed-program admission does not match its generated call site");
            return PPRELATIONAL_STATE_PROOF_V1_INVALID;
        }
        if (!ppproof_frame_index_plan_v1_admits(
                frame_index_plan, request->operation,
                request->action_index, machine,
                indexed_program_plan->region)) {
            langdef_set_error(
                error_buf, error_buf_size,
                "compressed proof frame-index admission does not match its generated call site");
            return PPRELATIONAL_STATE_PROOF_V1_INVALID;
        }
        result =
            ppcertificate_gslt_relational_machine_v1_compressed_with_workspace(
            request->store, request->state_plan, &resource->proof_plan,
            &resource->proof_evidence, &resource->proof_relational,
            indexed_program_plan, frame_index_plan,
            workspace, &input, &limits, &receipt,
            error_buf, error_buf_size);
    } else {
        PPCertificateGSLTRelationalNormalInputV1 input = {
            .label = request->label,
            .claim = request->claim,
            .claim_len = request->claim_len,
            .steps = request->proof,
            .step_len = request->proof_len,
        };
        if (!resource->proof_storage_plan_ready ||
            !resource->proof_relational.execution.machine ||
            !resource->proof_exact_action_cases ||
            resource->proof_exact_action_case_len == 0u) {
            langdef_set_error(
                error_buf, error_buf_size,
                "normal proof lacks generated action admission");
            return PPRELATIONAL_STATE_PROOF_V1_INVALID;
        }
        result = ppcertificate_gslt_relational_machine_v1_normal_with_workspace(
            request->store, request->state_plan, &resource->proof_plan,
            &resource->proof_evidence, &resource->proof_relational,
            resource->proof_exact_action_cases,
            resource->proof_exact_action_case_len, workspace,
            &input, &limits, &receipt,
            error_buf, error_buf_size);
    }
    switch (result) {
    case PPCERTIFICATE_GSLT_RELATIONAL_MACHINE_V1_OK:
        return PPRELATIONAL_STATE_PROOF_V1_VERIFIED;
    case PPCERTIFICATE_GSLT_RELATIONAL_MACHINE_V1_INCOMPLETE:
        return PPRELATIONAL_STATE_PROOF_V1_INCOMPLETE;
    case PPCERTIFICATE_GSLT_RELATIONAL_MACHINE_V1_REJECTED:
        return PPRELATIONAL_STATE_PROOF_V1_REJECTED;
    case PPCERTIFICATE_GSLT_RELATIONAL_MACHINE_V1_RESOURCE:
        return PPRELATIONAL_STATE_PROOF_V1_RESOURCE;
    case PPCERTIFICATE_GSLT_RELATIONAL_MACHINE_V1_UNSUPPORTED:
        return PPRELATIONAL_STATE_PROOF_V1_UNSUPPORTED;
    case PPCERTIFICATE_GSLT_RELATIONAL_MACHINE_V1_INVALID:
    default:
        return PPRELATIONAL_STATE_PROOF_V1_INVALID;
    }
}

#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
static Atom *langdef_recognize_compiled_bytes(
    CettaLangDefV1 *langdef,
    const uint8_t *bytes,
    size_t len,
    Arena *arena,
    GsltCoreRefusal *refusal,
    uint32_t *value_len_out) {
    PPGuardedLexCursorV1Receipt receipt = {0};
    char error[512] = {0};

    if (!langdef->compiled_program_ready ||
        !ppguarded_lex_cursor_v1_program_run_bytes(
            &langdef->compiled_program, bytes, len,
            langdef_source_work_limit(len), &receipt,
            error, sizeof(error))) {
        return gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
            error[0] ? error : "compiled langdef recognition failed");
    }
    if (receipt.outcome == PPGUARDED_LEX_CURSOR_V1_WORK_LIMIT) {
        Atom *arguments[4] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, receipt.outcome),
            atom_string(arena, "compiled cursor work limit"),
        };
        return langdef_expr(
            arena, "LangDef:ParseIncomplete", arguments, 4u);
    }
    if (receipt.outcome != PPGUARDED_LEX_CURSOR_V1_ACCEPTED) {
        Atom *arguments[4] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, receipt.farthest_byte),
            atom_expr(arena, NULL, 0u),
        };
        return langdef_expr(
            arena, "LangDef:ParseRejected", arguments, 4u);
    }
    {
        Atom *arguments[3] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, 1u),
        };
        if (value_len_out)
            *value_len_out = 1u;
        return langdef_expr(
            arena, "LangDef:RunAccepted", arguments, 3u);
    }
}

#endif
static Atom *langdef_parse_compiled_bytes(
    CettaLangDefV1 *langdef,
    const uint8_t *bytes,
    size_t len,
    const char *source_path,
    Arena *arena,
    GsltCoreRefusal *refusal,
    bool execute_state,
    CettaLangDefProofExecutionV1 proof_execution,
    bool materialize_values,
    Atom ***values_out,
    uint32_t *value_len_out) {
    CettaLangDefCompiledFoldV1 fold = {
        .arena = arena,
        .plan = &langdef->compiled_fold,
        .materialize_values = materialize_values,
    };
    PPOccurrenceFoldV1Backend backend = {
        .context = &fold,
        .apply = langdef_compiled_fold_apply,
        .commit = langdef_compiled_fold_commit,
        .abort = langdef_compiled_fold_abort,
    };
    PPRelationalStateProgramV1Run state_run = {0};
    PPRelationalStateProofV1Backend proof_backend = {0};
    CettaLangDefCompiledStagesV1 stages = {0};
    PPOccurrenceFileResolverV1 source_resolver;
    PPOccurrenceSourceResolverV1 source_resolver_interface = {0};
    PPOccurrenceFoldV1Backend nested_backend = {0};
    PPOccurrenceFoldV1Receipt receipt = {0};
    Atom *result = NULL;
    char error[512] = {0};
    bool state_run_ready = false;
    PPGuardedLexCursorV1Observation parser_observation =
        materialize_values
            ? PPGUARDED_LEX_CURSOR_V1_EXACT_TRACE
            : PPGUARDED_LEX_CURSOR_V1_COUNTERS_ONLY;
    PPRelationalStateObservationV1 state_observation =
        materialize_values
            ? PPRELATIONAL_STATE_OBSERVATION_V1_EXACT_RECEIPT
            : PPRELATIONAL_STATE_OBSERVATION_V1_COUNTERS_ONLY;
    bool use_direct_frame_machine = false;

    ppoccurrence_file_resolver_v1_init(&source_resolver);

#if !CETTA_BUILD_WITH_LANGDEF_DIAGNOSTIC_BACKENDS
    if (proof_execution ==
        CETTA_LANGDEF_PROOF_EXECUTION_V1_FRAME_CACHE_DIAGNOSTIC) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_REQUEST,
            "diagnostic proof backend is absent from this build");
        goto done;
    }
#endif
#if CETTA_BUILD_WITH_LANGDEF_DIAGNOSTIC_BACKENDS
    if (execute_state && proof_execution ==
            CETTA_LANGDEF_PROOF_EXECUTION_V1_FRAME_CACHE_DIAGNOSTIC &&
        !langdef->compiled_state_ready) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_REQUEST,
            "diagnostic frame-cache backend requires a compiled state program");
        goto done;
    }
#endif
    if (execute_state && proof_execution ==
            CETTA_LANGDEF_PROOF_EXECUTION_V1_GENERATED_RELATIONAL_AUDIT &&
        !langdef_generated_proof_prepare(
            langdef, error, sizeof(error))) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
            error[0] ? error
                     : "generated relational proof backend preparation failed");
        goto done;
    }
    if (execute_state && proof_execution ==
            CETTA_LANGDEF_PROOF_EXECUTION_V1_AUTHORITY &&
        langdef->proof_extension_ready &&
        langdef->proof_native_types_ready &&
        langdef->proof_storage_plan_ready) {
        if (!langdef_proof_frame_prepare(
                langdef, error, sizeof(error))) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                error[0] ? error
                         : "direct frame-machine admission failed");
            goto done;
        }
        use_direct_frame_machine = true;
    }

    if (execute_state && langdef->compiled_state_ready) {
        stages.fold = backend;
        stages.state_plan = &langdef->compiled_state;
        if (source_path) {
            if (!ppoccurrence_file_resolver_v1_configure(
                    &source_resolver,
                    &langdef->compiled_program, &langdef->compiled_fold,
                    source_path, bytes, len,
                    parser_observation,
                    LANGDEF_MINIMUM_WORK_LIMIT,
                    LANGDEF_WORK_PER_SOURCE_BYTE,
                    LANGDEF_DEFAULT_INCLUDE_DEPTH,
                    error, sizeof(error))) {
                result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                    error[0] ? error
                             : "source resolver initialization failed");
                goto done;
            }
            source_resolver_interface =
                ppoccurrence_file_resolver_v1_interface(
                    &source_resolver);
            nested_backend = (PPOccurrenceFoldV1Backend){
                .context = &stages,
                .apply = langdef_compiled_stages_apply,
                .commit = langdef_compiled_stages_nested_commit,
                .abort = langdef_compiled_stages_nested_abort,
            };
        }
        if (proof_execution ==
            CETTA_LANGDEF_PROOF_EXECUTION_V1_AUTHORITY &&
            langdef->proof_extension_ready &&
            !use_direct_frame_machine) {
            proof_backend.context = langdef;
            proof_backend.execute = langdef_proof_extension_execute;
        }
        if (proof_execution ==
                CETTA_LANGDEF_PROOF_EXECUTION_V1_GENERATED_RELATIONAL_AUDIT &&
            langdef->proof_generated_runtime_ready) {
            proof_backend = ppcertificate_gslt_relational_runtime_v1_backend(
                &langdef->proof_generated_runtime);
        }
#if CETTA_BUILD_WITH_LANGDEF_DIAGNOSTIC_BACKENDS
        if (proof_execution ==
                CETTA_LANGDEF_PROOF_EXECUTION_V1_FRAME_CACHE_DIAGNOSTIC &&
            !langdef_proof_frame_prepare(
                langdef, error, sizeof(error))) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                error[0] ? error
                         : "diagnostic frame-cache admission failed");
            goto done;
        }
        bool state_initialized;
        if (use_direct_frame_machine || proof_execution ==
                CETTA_LANGDEF_PROOF_EXECUTION_V1_FRAME_CACHE_DIAGNOSTIC) {
            state_initialized =
                pprelational_state_program_v1_run_init_with_frame_cache(
                  &state_run, &langdef->compiled_fold,
                  &langdef->compiled_state,
                  source_path ? &source_resolver_interface : NULL,
                  source_path ? &nested_backend : NULL,
                  langdef->proof_frame_cache_admissions,
                  langdef->proof_frame_decoder_len,
                  state_observation,
                  error, sizeof(error));
        } else
#else
        bool state_initialized;
#endif
        {
            if (use_direct_frame_machine) {
                state_initialized =
                    pprelational_state_program_v1_run_init_with_frame_cache(
                      &state_run, &langdef->compiled_fold,
                      &langdef->compiled_state,
                      source_path ? &source_resolver_interface : NULL,
                      source_path ? &nested_backend : NULL,
                      langdef->proof_frame_cache_admissions,
                      langdef->proof_frame_decoder_len,
                      state_observation,
                      error, sizeof(error));
            } else {
                state_initialized =
                    pprelational_state_program_v1_run_init_with_proof_backend(
                      &state_run, &langdef->compiled_fold,
                      &langdef->compiled_state,
                      source_path ? &source_resolver_interface : NULL,
                      source_path ? &nested_backend : NULL,
                      proof_backend.execute ? &proof_backend : NULL,
                      state_observation,
                      error, sizeof(error));
            }
        }
        if (!state_initialized) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                error[0] ? error : "compiled state initialization failed");
            goto done;
        }
        state_run_ready = true;
        stages.state = pprelational_state_program_v1_backend(&state_run);
        backend = (PPOccurrenceFoldV1Backend){
            .context = &stages,
            .apply = langdef_compiled_stages_apply,
            .commit = langdef_compiled_stages_commit,
            .abort = langdef_compiled_stages_abort,
        };
    }

    bool fold_ok = langdef->compiled_span_mask_ready
        ? ppoccurrence_fold_v1_run_bytes_with_span_mask_prevalidated(
              &langdef->compiled_program, &langdef->compiled_fold,
              &langdef->compiled_span_mask,
              bytes, len, &backend, parser_observation,
              langdef_source_work_limit(len), &receipt,
              error, sizeof(error))
        : ppoccurrence_fold_v1_run_bytes_prevalidated(
              &langdef->compiled_program, &langdef->compiled_fold,
              bytes, len, &backend, parser_observation,
              langdef_source_work_limit(len), &receipt,
              error, sizeof(error));
    if (!fold_ok) {
        if (receipt.parser_receipt.outcome ==
            PPGUARDED_LEX_CURSOR_V1_WORK_LIMIT) {
            Atom *arguments[4] = {
                atom_symbol(arena, langdef->name),
                atom_string(arena, langdef->pack.pack_digest),
                atom_int(arena, receipt.parser_receipt.outcome),
                atom_string(arena, "compiled cursor work limit"),
            };
            result = langdef_expr(arena, "LangDef:ParseIncomplete",
                                  arguments, 4u);
        } else {
            result = state_run_ready &&
                         state_run.receipt.failure !=
                             PPRELATIONAL_STATE_FAILURE_V1_NONE
                         ? langdef_compiled_state_failure(
                               langdef, &state_run, arena, refusal, error)
                         : gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                               error[0] ? error
                                        : "compiled langdef parser failed");
        }
        goto done;
    }
    if (receipt.parser_receipt.outcome ==
        PPGUARDED_LEX_CURSOR_V1_WORK_LIMIT) {
        Atom *arguments[4] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, receipt.parser_receipt.outcome),
            atom_string(arena, "compiled cursor work limit"),
        };
        result = langdef_expr(arena, "LangDef:ParseIncomplete",
                              arguments, 4u);
        goto done;
    }
    if (receipt.parser_receipt.outcome !=
            PPGUARDED_LEX_CURSOR_V1_ACCEPTED ||
        !receipt.committed || !fold.committed) {
        Atom *arguments[4] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, receipt.parser_receipt.farthest_byte),
            atom_expr(arena, NULL, 0u),
        };
        result = langdef_expr(arena, "LangDef:ParseRejected",
                              arguments, 4u);
        goto done;
    }
    if (state_run_ready && !state_run.committed) {
        result = langdef_compiled_state_failure(
            langdef, &state_run, arena, refusal, error);
        goto done;
    }
    if (state_run_ready &&
        state_run.receipt.incomplete_proof_len != 0u) {
        Atom *arguments[4] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_string(arena, langdef->compiled_state.plan_digest),
            atom_string(arena, "proof stage contains an incomplete proof"),
        };
        result = langdef_expr(
            arena, "LangDef:StageAcceptedIncomplete", arguments, 4u);
        goto done;
    }
    if (!materialize_values) {
        Atom *arguments[3] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, fold.value_len),
        };
        result = langdef_expr(
            arena, "LangDef:RunAccepted", arguments, 3u);
        if (value_len_out)
            *value_len_out = fold.value_len;
    } else {
        Atom **published = NULL;
        Atom *value_list;
        Atom *arguments[3];
        if (fold.value_len > 0u) {
            published = arena_alloc(arena,
                                    sizeof(*published) * fold.value_len);
            memcpy(published, fold.values,
                   sizeof(*published) * fold.value_len);
        }
        value_list = atom_expr(arena, published, fold.value_len);
        arguments[0] = atom_symbol(arena, langdef->name);
        arguments[1] = atom_string(arena, langdef->pack.pack_digest);
        arguments[2] = value_list;
        result = langdef_expr(arena, "LangDef:ParseAccepted", arguments, 3u);
        if (values_out)
            *values_out = published;
        if (value_len_out)
            *value_len_out = fold.value_len;
    }

done:
    if (state_run_ready)
        pprelational_state_program_v1_run_free(&state_run);
    ppoccurrence_file_resolver_v1_free(&source_resolver);
    free(fold.values);
    return result;
}

Atom *langdef_parse_runtime_occurrence_bytes(
    CettaLangDefV1 *langdef,
    const uint8_t *bytes,
    size_t len,
    const char *source_path,
    Arena *arena,
    GsltCoreRefusal *refusal) {
    CettaLangDefRuntimeOccurrenceCollectorV1 collector = {
        .plan = &langdef->compiled_fold,
    };
    PPOccurrenceFoldV1Backend collector_backend = {
        .context = &collector,
        .apply = langdef_runtime_occurrence_apply,
        .commit = langdef_runtime_occurrence_commit,
        .abort = langdef_runtime_occurrence_abort,
    };
    PPOccurrenceFileResolverV1 resolver;
    PPOccurrenceSourceResolverV1 resolver_interface = {0};
    PPOccurrenceSourceCompositionV1 composition = {0};
    PPOccurrenceFoldV1Backend backend = {0};
    PPOccurrenceFoldV1Receipt receipt = {0};
    Atom *result = NULL;
    char error[512] = {0};
    bool configured = false;
    bool composition_ready = false;
    bool fold_ok;

    if (!langdef || (!bytes && len != 0u) || !source_path || !arena ||
        !langdef->compiled_program_ready ||
        !langdef->compiled_fold_ready ||
        !langdef->compiled_state_ready ||
        !langdef->compiled_source_control_ready) {
        return gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_REQUEST,
            "runtime occurrence parsing requires a fully compiled source package");
    }
    ppoccurrence_file_resolver_v1_init(&resolver);
    configured = ppoccurrence_file_resolver_v1_configure_controlled(
        &resolver,
        &langdef->compiled_program,
        &langdef->compiled_fold,
        &langdef->compiled_source_control,
        source_path,
        bytes,
        len,
        PPGUARDED_LEX_CURSOR_V1_EXACT_TRACE,
        LANGDEF_MINIMUM_WORK_LIMIT,
        LANGDEF_WORK_PER_SOURCE_BYTE,
        LANGDEF_DEFAULT_INCLUDE_DEPTH,
        error,
        sizeof(error));
    if (!configured) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
            error[0] ? error : "runtime source resolver initialization failed");
        goto done;
    }
    resolver_interface = ppoccurrence_file_resolver_v1_interface(&resolver);
    composition_ready = ppoccurrence_source_composition_v1_init(
        &composition,
        &langdef->compiled_fold,
        &langdef->compiled_state,
        &resolver_interface,
        &collector_backend,
        error,
        sizeof(error));
    if (!composition_ready) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
            error[0] ? error : "runtime source composition initialization failed");
        goto done;
    }
    backend = ppoccurrence_source_composition_v1_backend(&composition);
    fold_ok = langdef->compiled_span_mask_ready
        ? ppoccurrence_fold_v1_run_bytes_with_span_mask_prevalidated(
              &langdef->compiled_program,
              &langdef->compiled_fold,
              &langdef->compiled_span_mask,
              bytes,
              len,
              &backend,
              PPGUARDED_LEX_CURSOR_V1_EXACT_TRACE,
              langdef_source_work_limit(len),
              &receipt,
              error,
              sizeof(error))
        : ppoccurrence_fold_v1_run_bytes_prevalidated(
              &langdef->compiled_program,
              &langdef->compiled_fold,
              bytes,
              len,
              &backend,
              PPGUARDED_LEX_CURSOR_V1_EXACT_TRACE,
              langdef_source_work_limit(len),
              &receipt,
              error,
              sizeof(error));
    if (!fold_ok || receipt.parser_receipt.outcome !=
            PPGUARDED_LEX_CURSOR_V1_ACCEPTED ||
        !receipt.committed || !composition.committed ||
        !collector.committed) {
        Atom *arguments[3];
        const char *head = receipt.parser_receipt.outcome ==
                PPGUARDED_LEX_CURSOR_V1_WORK_LIMIT
            ? "LangDef:OccurrenceStreamIncomplete"
            : "LangDef:OccurrenceStreamRejected";
        arguments[0] = atom_symbol(arena, langdef->name);
        arguments[1] = atom_string(arena, langdef->pack.pack_digest);
        arguments[2] = atom_string(
            arena, error[0] ? error : "source parsing did not accept");
        result = langdef_expr(arena, head, arguments, 3u);
        goto done;
    }
    {
        Atom *stream = langdef_runtime_occurrence_stream(
            langdef, &collector, composition.source_digest, arena);
        Atom *arguments[5];
        if (!stream) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                "runtime occurrence stream construction failed");
            goto done;
        }
        arguments[0] = atom_symbol(arena, langdef->name);
        arguments[1] = atom_string(arena, langdef->pack.pack_digest);
        arguments[2] = atom_string(
            arena, langdef->compiled_state.plan_digest);
        arguments[3] = atom_symbol(arena, composition.source_digest);
        arguments[4] = stream;
        result = langdef_expr(
            arena, "LangDef:OccurrenceStreamAccepted", arguments, 5u);
    }

done:
    if (composition_ready && composition.active)
        backend.abort(backend.context);
    ppoccurrence_file_resolver_v1_free(&resolver);
    langdef_runtime_occurrence_collector_clear(&collector);
    return result;
}

#endif
static Atom *langdef_expected(Arena *arena, const CettaLangDefV1 *langdef,
                              const CettaLpNativeUtf8Forest *forest) {
    Atom **items = NULL;
    Atom *result;
    uint32_t index;
    if (forest->expected_terminal_len > 0u)
        items = arena_alloc(arena, sizeof(*items) * forest->expected_terminal_len);
    for (index = 0u; index < forest->expected_terminal_len; index++) {
        uint32_t terminal = forest->expected_terminal_ids[index];
        if (terminal >= langdef->pack.terminal_len)
            return NULL;
        items[index] = atom_deep_copy(
            arena, langdef->pack.terminals[terminal].identity);
    }
    result = atom_expr(arena, items, forest->expected_terminal_len);
    return result;
}

static bool langdef_forest_has_nonempty_state_span(
    const CettaLpNativeUtf8Forest *forest, uint32_t state_id) {
    uint32_t index;

    if (!forest)
        return false;
    for (index = 0u; index < forest->node_len; index++) {
        const CettaLpNativeUtf8ForestNode *node = &forest->nodes[index];
        if (node->kind == CETTA_LP_NATIVE_UTF8_FOREST_SYMBOL &&
            node->symbol_id == state_id &&
            node->byte_left < node->byte_right) {
            return true;
        }
    }
    return false;
}

static bool langdef_sequence_buffer_append(
    uint8_t **buffer, size_t *len, size_t *capacity,
    size_t limit, uint8_t byte,
    char *error, size_t error_size) {
    size_t next_capacity;
    uint8_t *next;

    if (!buffer || !len || !capacity || *len >= limit)
        return false;
    if (*len == *capacity) {
        next_capacity = *capacity ? *capacity * 2u : 4096u;
        if (next_capacity < *capacity || next_capacity > limit)
            next_capacity = limit;
        if (next_capacity <= *capacity)
            return false;
        next = realloc(*buffer, next_capacity);
        if (!next)
            return langdef_set_error(
                error, error_size,
                "out of memory growing delimited recognition buffer");
        *buffer = next;
        *capacity = next_capacity;
    }
    (*buffer)[(*len)++] = byte;
    return true;
}

/*
 * Recognize a file whose top-level language is a concatenable sequence of
 * records.  Delimiter bytes are candidate boundaries only: the unchanged
 * ParserPack must accept the complete buffered prefix, and the accepted
 * forest must contain a nonempty occurrence of record_state, before a prefix
 * is committed.  The caller remains responsible for establishing that
 * concatenation of accepted prefixes preserves its top-level language.
 */
Atom *langdef_recognize_delimited_sequence_file(
    CettaLangDefV1 *langdef, const Atom *record_state,
    uint8_t delimiter, uint32_t candidate_limit,
    size_t buffer_limit, const char *source_path,
    Arena *arena, GsltCoreRefusal *refusal) {
    static const size_t read_capacity = 65536u;
    PPNativeV1Prepared prepared;
    PPNativeV1Result recognized;
    FILE *stream = NULL;
    uint8_t *buffer = NULL;
    uint8_t read_buffer[65536];
    size_t buffer_len = 0u;
    size_t buffer_capacity = 0u;
    size_t max_buffer_len = 0u;
    size_t committed_byte_len = 0u;
    uint32_t candidate_count = 0u;
    uint32_t committed_chunk_count = 0u;
    int32_t record_state_id;
    char error[512] = {0};
    Atom *result = NULL;

    ppnative_v1_prepared_init(&prepared);
    ppnative_v1_result_init(&recognized);
    if (!langdef || !record_state || !source_path || candidate_limit == 0u ||
        buffer_limit == 0u) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_REQUEST, "invalid delimited sequence recognition request");
        goto done;
    }
    record_state_id = ppnative_v1_state_find(&langdef->pack, record_state);
    if (record_state_id < 0) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_REQUEST,
            "delimited sequence record state is absent from ParserPack");
        goto done;
    }
    if (!ppnative_v1_prepare(
            &prepared, &langdef->pack, langdef->wire.start,
            error, sizeof(error))) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
            error[0] ? error : "failed to prepare delimited recognizer");
        goto done;
    }
    stream = fopen(source_path, "rb");
    if (!stream) {
        (void)snprintf(error, sizeof(error), "cannot open %s: %s",
                       source_path, strerror(errno));
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED, error);
        goto done;
    }
    for (;;) {
        size_t read_len = fread(read_buffer, 1u, read_capacity, stream);
        size_t read_index;
        for (read_index = 0u; read_index < read_len; read_index++) {
            uint8_t byte = read_buffer[read_index];
            if (buffer_len >= buffer_limit) {
                Atom *arguments[4];
                (void)snprintf(
                    error, sizeof(error),
                    "delimited recognition buffer limit %zu at byte %zu",
                    buffer_limit, committed_byte_len + buffer_len);
                arguments[0] = atom_symbol(arena, langdef->name);
                arguments[1] = atom_string(arena, langdef->pack.pack_digest);
                arguments[2] = atom_int(arena, PPNATIVE_V1_RECOGNIZER_LIMIT);
                arguments[3] = atom_string(arena, error);
                result = langdef_expr(
                    arena, "LangDef:ParseIncomplete", arguments, 4u);
                goto done;
            }
            if (!langdef_sequence_buffer_append(
                    &buffer, &buffer_len, &buffer_capacity,
                    buffer_limit, byte, error, sizeof(error))) {
                result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_RESOURCE,
                    error[0] ? error
                             : "delimited recognition buffer limit reached");
                goto done;
            }
            if (buffer_len > max_buffer_len)
                max_buffer_len = buffer_len;
            if (byte != delimiter)
                continue;
            if (candidate_count == candidate_limit) {
                Atom *arguments[4];
                (void)snprintf(
                    error, sizeof(error),
                    "delimited recognition candidate limit %u at byte %zu",
                    candidate_limit, committed_byte_len + buffer_len - 1u);
                arguments[0] = atom_symbol(arena, langdef->name);
                arguments[1] = atom_string(arena, langdef->pack.pack_digest);
                arguments[2] = atom_int(arena, PPNATIVE_V1_RECOGNIZER_LIMIT);
                arguments[3] = atom_string(arena, error);
                result = langdef_expr(
                    arena, "LangDef:ParseIncomplete", arguments, 4u);
                goto done;
            }
            candidate_count++;
            ppnative_v1_result_free(&recognized);
            ppnative_v1_result_init(&recognized);
            error[0] = '\0';
            if (!ppgll_v1_prepared_recognize(
                    &prepared, buffer, buffer_len,
                    langdef_source_work_limit_u32(buffer_len),
                    &recognized, error, sizeof(error))) {
                result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                    error[0] ? error : "delimited ParserPack recognition failed");
                goto done;
            }
            if (recognized.outcome != PPNATIVE_V1_COMPLETED) {
                Atom *arguments[4] = {
                    atom_symbol(arena, langdef->name),
                    atom_string(arena, langdef->pack.pack_digest),
                    atom_int(arena, recognized.outcome),
                    atom_string(arena, recognized.detail),
                };
                result = langdef_expr(
                    arena, "LangDef:ParseIncomplete", arguments, 4u);
                goto done;
            }
            if (recognized.accepted &&
                langdef_forest_has_nonempty_state_span(
                    &recognized.forest, (uint32_t)record_state_id)) {
                if (committed_chunk_count == UINT32_MAX) {
                    result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_RESOURCE,
                        "delimited recognition chunk count overflow");
                    goto done;
                }
                committed_chunk_count++;
                committed_byte_len += buffer_len;
                buffer_len = 0u;
            }
        }
        if (read_len < read_capacity) {
            if (ferror(stream)) {
                (void)snprintf(error, sizeof(error), "cannot read %s",
                               source_path);
                result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED, error);
                goto done;
            }
            break;
        }
    }

    ppnative_v1_result_free(&recognized);
    ppnative_v1_result_init(&recognized);
    error[0] = '\0';
    if (!ppgll_v1_prepared_recognize(
            &prepared, buffer, buffer_len,
            langdef_source_work_limit_u32(buffer_len),
            &recognized, error, sizeof(error))) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
            error[0] ? error : "final delimited ParserPack recognition failed");
        goto done;
    }
    if (recognized.outcome != PPNATIVE_V1_COMPLETED) {
        Atom *arguments[4] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, recognized.outcome),
            atom_string(arena, recognized.detail),
        };
        result = langdef_expr(
            arena, "LangDef:ParseIncomplete", arguments, 4u);
        goto done;
    }
    if (!recognized.accepted) {
        Atom *expected = langdef_expected(
            arena, langdef, &recognized.forest);
        Atom *arguments[4];
        if (!expected) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                "delimited recognition expected-set construction failed");
            goto done;
        }
        arguments[0] = atom_symbol(arena, langdef->name);
        arguments[1] = atom_string(arena, langdef->pack.pack_digest);
        arguments[2] = atom_int(
            arena, committed_byte_len + recognized.forest.farthest_byte);
        arguments[3] = expected;
        result = langdef_expr(
            arena, "LangDef:ParseRejected", arguments, 4u);
        goto done;
    }
    {
        Atom *arguments[5] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, committed_chunk_count),
            atom_int(arena, candidate_count),
            atom_int(arena, max_buffer_len),
        };
        result = langdef_expr(
            arena, "LangDef:DelimitedRunAccepted", arguments, 5u);
    }

done:
    if (stream)
        (void)fclose(stream);
    free(buffer);
    ppnative_v1_result_free(&recognized);
    ppnative_v1_prepared_free(&prepared);
    return result;
}

Atom *langdef_parse_bytes(CettaLangDefV1 *langdef,
                                 const uint8_t *bytes, size_t len,
                                 const char *source_path,
                                 Arena *arena, GsltCoreRefusal *refusal,
                                 bool execute_state,
                                 CettaLangDefProofExecutionV1 proof_execution,
                                 bool materialize_values,
                                 Atom ***values_out, uint32_t *value_len_out) {
    PPNativeV1Result parsed;
#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
    PPGuardedLexExecV1Result guarded;
#endif
    PPNativeV1Result *parsed_result = &parsed;
    Atom **values = NULL;
    char error[512] = {0};
    Atom *result = NULL;
    uint32_t index;
    bool recognition_only = !execute_state && !materialize_values;

#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
    if (langdef->compiled_cursor && recognition_only)
        return langdef_recognize_compiled_bytes(
            langdef, bytes, len, arena, refusal, value_len_out);
    if (langdef->compiled_cursor)
        return langdef_parse_compiled_bytes(
            langdef, bytes, len, source_path, arena, refusal,
            execute_state, proof_execution, materialize_values,
            values_out, value_len_out);
#endif

    if (proof_execution !=
        CETTA_LANGDEF_PROOF_EXECUTION_V1_AUTHORITY)
        return gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_REQUEST,
            "diagnostic proof backend requires a compiled admitted state program");

    (void)execute_state;
    (void)source_path;

    ppnative_v1_result_init(&parsed);
#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
    ppguarded_lex_exec_v1_result_init(&guarded);
    if (!recognition_only && langdef->parser_guarded_exec_ready) {
        PPGuardedLexExecV1Limits limits =
            langdef_guarded_parser_limits();
        if (!ppguarded_lex_exec_v1_run_bytes(
                &langdef->pack, langdef->wire.start,
                &langdef->parser_lexical_plan,
                &langdef->parser_guard_plan,
                &langdef->parser_guarded_plan,
                &langdef->parser_guarded_exec,
                bytes, len, &limits, &guarded,
                error, sizeof(error))) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                error[0] ? error : "guarded langdef parser failed");
            goto done;
        }
        parsed_result = &guarded.gll;
    } else
#endif
    if (!(recognition_only
              ? ppgll_v1_recognize(
                    &langdef->pack, langdef->wire.start,
                    bytes, len, langdef_source_work_limit_u32(len),
                    &parsed, error, sizeof(error))
              : ppgll_v1_parse(
                    &langdef->pack, langdef->wire.start,
                    bytes, len, langdef_source_work_limit_u32(len),
                    LANGDEF_DEFAULT_REPLAY_DEPTH,
                    LANGDEF_DEFAULT_RESULT_LIMIT, &parsed,
                    error, sizeof(error)))) {
        result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                               error[0] ? error : "langdef parser failed");
        goto done;
    }
    if (parsed_result->outcome != PPNATIVE_V1_COMPLETED) {
        Atom *arguments[4] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, parsed_result->outcome),
            atom_string(arena, parsed_result->detail),
        };
        result = langdef_expr(arena, "LangDef:ParseIncomplete", arguments, 4u);
        goto done;
    }
    if (!parsed_result->accepted) {
        Atom *expected = langdef_expected(
            arena, langdef, &parsed_result->forest);
        Atom *arguments[4] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, parsed_result->forest.farthest_byte),
            expected,
        };
        if (!expected) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                                   "langdef expected-set construction failed");
            goto done;
        }
        result = langdef_expr(arena, "LangDef:ParseRejected", arguments, 4u);
        goto done;
    }
    if (recognition_only) {
        Atom *arguments[3] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, 1u),
        };
        result = langdef_expr(
            arena, "LangDef:RunAccepted", arguments, 3u);
        if (value_len_out)
            *value_len_out = 1u;
        goto done;
    }
    if (!materialize_values) {
        Atom *arguments[3] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            atom_int(arena, parsed_result->semantic_result_len),
        };
        result = langdef_expr(
            arena, "LangDef:RunAccepted", arguments, 3u);
        if (value_len_out)
            *value_len_out = parsed_result->semantic_result_len;
        goto done;
    }
    if (parsed_result->semantic_result_len > 0u)
        values = arena_alloc(arena,
                             sizeof(*values) *
                                 parsed_result->semantic_result_len);
    for (index = 0u; index < parsed_result->semantic_result_len; index++) {
        Atom *value;
        if (!langdef_result_value(
                parsed_result->semantic_results[index], &value)) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_FAILED,
                                   "compiled parser returned an open result");
            goto done;
        }
        values[index] = atom_deep_copy(arena, value);
        if (!values[index]) {
            result = gslt_core_refuse(refusal, GSLT_CORE_REFUSAL_RESOURCE,
                                   "langdef result copy failed");
            goto done;
        }
    }
    {
        Atom *value_list = atom_expr(
            arena, values, parsed_result->semantic_result_len);
        Atom *arguments[3] = {
            atom_symbol(arena, langdef->name),
            atom_string(arena, langdef->pack.pack_digest),
            value_list,
        };
        result = langdef_expr(arena, "LangDef:ParseAccepted", arguments, 3u);
    }
    if (values_out)
        *values_out = values;
    if (value_len_out)
        *value_len_out = parsed_result->semantic_result_len;

done:
#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
    ppguarded_lex_exec_v1_result_free(&guarded);
#endif
    ppnative_v1_result_free(&parsed);
    return result;
}

static CettaLangDefRunStatusV1 langdef_run_status(Atom *result) {
    if (!result || atom_is_error(result))
        return CETTA_LANGDEF_RUN_V1_ERROR;
    if (cetta_langdef_expr_head(result, "LangDef:ParseAccepted", 3u))
        return CETTA_LANGDEF_RUN_V1_ACCEPTED;
    if (cetta_langdef_expr_head(result, "LangDef:RunAccepted", 3u))
        return CETTA_LANGDEF_RUN_V1_ACCEPTED;
    if (cetta_langdef_expr_head(
            result, "LangDef:StageAcceptedIncomplete", 4u))
        return CETTA_LANGDEF_RUN_V1_ACCEPTED_INCOMPLETE;
    if (cetta_langdef_expr_head(result, "LangDef:ParseRejected", 4u) ||
        cetta_langdef_expr_head(result, "LangDef:StageRejected", 4u))
        return CETTA_LANGDEF_RUN_V1_REJECTED;
    if (cetta_langdef_expr_head(result, "LangDef:ParseIncomplete", 4u) ||
        cetta_langdef_expr_head(result, "LangDef:StageIncomplete", 4u))
        return CETTA_LANGDEF_RUN_V1_INCOMPLETE;
    if (cetta_langdef_expr_head(result, "LangDef:StageUnsupported", 4u))
        return CETTA_LANGDEF_RUN_V1_UNSUPPORTED;
    return CETTA_LANGDEF_RUN_V1_ERROR;
}

bool cetta_langdef_run_bytes_with_proof_execution_v1(
    const char *manifest_path,
    const uint8_t *bytes, size_t len,
    const char *source_path,
    CettaLangDefProofExecutionV1 proof_execution,
    Arena *arena, CettaLangDefRunReceiptV1 *receipt,
    char *error, size_t error_size) {
    CettaLangDefV1 *resource = NULL;
    Atom *parsed;
    CettaLangDefRunStatusV1 status;
    bool ok = false;

    if (!manifest_path || (!bytes && len != 0u) || !arena || !receipt ||
        proof_execution >
            CETTA_LANGDEF_PROOF_EXECUTION_V1_GENERATED_RELATIONAL_AUDIT)
        return langdef_set_error(error, error_size,
                                 "invalid language-definition run request");
    receipt->status = CETTA_LANGDEF_RUN_V1_ERROR;
    receipt->result = NULL;
    gslt_core_refusal_clear(&receipt->refusal);
    resource = langdef_load_resource(manifest_path, error, error_size);
    if (!resource)
        goto done;
    if (resource->program_path || resource->import_entry) {
        langdef_set_error(
            error, error_size,
            "language definition requires its generated import program");
        goto done;
    }
    if (resource->compiled_cursor_path) {
#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
        if (!resource->compiled_cursor) {
            langdef_set_error(error, error_size,
                              "compiled language-definition cursor is unavailable");
            goto done;
        }
#else
        langdef_set_error(error, error_size,
                          "compiled language-definition cursor is unavailable");
        goto done;
#endif
    }
    gslt_core_refusal_clear(&receipt->refusal);
    parsed = langdef_parse_bytes(resource, bytes, len, source_path,
                                 arena, &receipt->refusal, true,
                                 proof_execution, false,
                                 NULL, NULL);
    if (!parsed && receipt->refusal.code != GSLT_CORE_REFUSAL_NONE) {
        /* A refusal is the run's outcome; the host shows it. */
        receipt->status = CETTA_LANGDEF_RUN_V1_ERROR;
        ok = true;
        goto done;
    }
    status = langdef_run_status(parsed);
    if (status == CETTA_LANGDEF_RUN_V1_ACCEPTED &&
        cetta_langdef_expr_head(parsed, "LangDef:ParseAccepted", 3u)) {
        Atom *values = parsed->expr.elems[3];
        Atom *arguments[3];
        if (!values || values->kind != ATOM_EXPR) {
            langdef_set_error(error, error_size,
                              "language-definition result has no value list");
            goto done;
        }
        arguments[0] = atom_symbol(arena, resource->name);
        arguments[1] = atom_string(arena, resource->pack.pack_digest);
        arguments[2] = atom_int(arena, values->expr.len);
        parsed = langdef_expr(arena, "LangDef:RunAccepted", arguments, 3u);
    } else if (status == CETTA_LANGDEF_RUN_V1_ACCEPTED &&
               !cetta_langdef_expr_head(
                   parsed, "LangDef:RunAccepted", 3u)) {
        langdef_set_error(error, error_size,
                          "language-definition run returned an invalid acceptance receipt");
        goto done;
    } else if (status == CETTA_LANGDEF_RUN_V1_ERROR &&
               (!parsed || !atom_is_error(parsed))) {
        langdef_set_error(error, error_size,
                          "language-definition run returned an invalid receipt");
        goto done;
    }
    receipt->status = status;
    receipt->result = parsed;
    ok = parsed != NULL;

done:
    langdef_resource_free(resource);
    return ok;
}

bool cetta_langdef_run_bytes_v1(
    const char *manifest_path,
    const uint8_t *bytes, size_t len,
    const char *source_path,
    Arena *arena, CettaLangDefRunReceiptV1 *receipt,
    char *error, size_t error_size) {
    return cetta_langdef_run_bytes_with_proof_execution_v1(
        manifest_path, bytes, len, source_path,
        CETTA_LANGDEF_PROOF_EXECUTION_V1_AUTHORITY,
        arena, receipt, error, error_size);
}

bool cetta_langdef_run_file_with_proof_execution_v1(
    const char *manifest_path, const char *source_path,
    CettaLangDefProofExecutionV1 proof_execution,
    Arena *arena, CettaLangDefRunReceiptV1 *receipt,
    char *error, size_t error_size) {
    uint8_t *bytes = NULL;
    size_t len = 0u;
    bool ok;

    if (!cetta_langdef_slurp(source_path, &bytes, &len, error, error_size))
        return false;
    ok = cetta_langdef_run_bytes_with_proof_execution_v1(
        manifest_path, bytes, len, source_path, proof_execution,
        arena, receipt, error, error_size);
    free(bytes);
    return ok;
}

bool cetta_langdef_run_file_v1(
    const char *manifest_path, const char *source_path,
    Arena *arena, CettaLangDefRunReceiptV1 *receipt,
    char *error, size_t error_size) {
    return cetta_langdef_run_file_with_proof_execution_v1(
        manifest_path, source_path,
        CETTA_LANGDEF_PROOF_EXECUTION_V1_AUTHORITY,
        arena, receipt, error, error_size);
}

#endif
