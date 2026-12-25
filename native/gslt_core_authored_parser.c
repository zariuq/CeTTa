#define _XOPEN_SOURCE 700

/*
 * GSLT core: Authored parsers: decoding a LanguageDef and its parser profile, preparing
 * and freezing a parser, and the structured values that carry them.
 */

#include "native/gslt_core_internal.h"

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
void language_def_term_resource_free(void *opaque) {
    CettaLanguageDefTermV1 *resource = opaque;

    if (!resource)
        return;
    cetta_language_def_core_v1_free(&resource->language);
    cetta_op_lang_v1_free(&resource->wire);
    free(resource);
}

const char *authored_parser_strategy_name(CettaParserStrategyV1 strategy) {
    return strategy == PARSER_STRATEGY_GENERAL_V1 ? "general"
        : strategy == PARSER_STRATEGY_AUTO_V1 ? "auto" : "predictive";
}

bool authored_parser_instance_predictive(const CettaParserInstanceV1 *instance) {
    return instance && instance->strategy != PARSER_STRATEGY_GENERAL_V1 &&
        instance->owner->predictive_ready &&
        instance->owner->predictive.status == CETTA_LP_NATIVE_PREDICTIVE_ELIGIBLE;
}

/* The names a grammar gives its states, productions and terminals. The tokens of
 * a tokenized grammar extend the pack; what has no name keeps its number. */
static Atom *authored_parser_state_name(Arena *arena, const CettaAuthoredParserV1 *owner, uint32_t id) {
    const PPNativeV1ForestExtension *tokens = &owner->compiled.token_bindings.extension;
    if (id < owner->compiled.pack.state_len) return atom_deep_copy(arena, owner->compiled.pack.states[id].identity);
    for (uint32_t i = 0u; i < tokens->state_len; ++i)
        if (tokens->states[i].state_id == id) return atom_deep_copy(arena, tokens->states[i].identity);
    return atom_int(arena, id);
}

static Atom *authored_parser_production_name(Arena *arena, const CettaAuthoredParserV1 *owner, uint32_t id) {
    const PPNativeV1ForestExtension *tokens = &owner->compiled.token_bindings.extension;
    if (id < owner->compiled.pack.production_len)
        return atom_deep_copy(arena, owner->compiled.pack.productions[id].identity);
    for (uint32_t i = 0u; i < tokens->production_len; ++i)
        if (tokens->productions[i].production_id == id) return atom_deep_copy(arena, tokens->productions[i].identity);
    return atom_int(arena, id);
}

static Atom *authored_parser_terminal_name(Arena *arena, const CettaAuthoredParserV1 *owner, uint32_t id) {
    const PPNativeV1ForestExtension *tokens = &owner->compiled.token_bindings.extension;
    if (id < owner->compiled.pack.terminal_len) return atom_deep_copy(arena, owner->compiled.pack.terminals[id].identity);
    for (uint32_t i = 0u; i < tokens->terminal_len; ++i)
        if (tokens->terminals[i].terminal_id == id) return atom_deep_copy(arena, tokens->terminals[i].identity);
    return atom_int(arena, id);
}

Atom *authored_parser_predictive_witness(Arena *arena, const CettaAuthoredParserV1 *owner) {
    if (!owner->predictive_ready) return atom_symbol(arena, "ParserLegacyGeneralProgramV1");
    const CettaLpNativePredictiveProgram *program = &owner->predictive;
    if (program->status == CETTA_LP_NATIVE_PREDICTIVE_ELIGIBLE)
        return atom_symbol(arena, "ParserPredictiveEligibleV1");
    if (program->status == CETTA_LP_NATIVE_PREDICTIVE_ZERO_PROGRESS_CYCLE) {
        Atom **items = arena_alloc(arena, (size_t)program->cycle_len * sizeof(*items));
        if (!items) return NULL;
        for (uint32_t i = 0u; i < program->cycle_len; ++i)
            items[i] = authored_parser_production_name(arena, owner, program->cycle_productions[i]);
        Atom *args[] = {authored_parser_state_name(arena, owner, program->conflict_nonterminal),
            atom_expr(arena, items, program->cycle_len)};
        return langdef_expr(arena, "ParserZeroProgressCycleV1", args, 2u);
    }
    Atom *args[] = {authored_parser_state_name(arena, owner, program->conflict_nonterminal),
        authored_parser_production_name(arena, owner, program->conflict_productions[0]),
        authored_parser_production_name(arena, owner, program->conflict_productions[1]),
        authored_parser_terminal_name(arena, owner, program->conflict_terminals[0]),
        authored_parser_terminal_name(arena, owner, program->conflict_terminals[1]),
        atom_int(arena, program->conflict_scalar)};
    return langdef_expr(arena, "ParserSelectConflictV1", args, 6u);
}

void language_def_relation_env_free(
    CettaLanguageDefRelationEnvV1 *environment) {
    uint32_t row_index;

    if (!environment)
        return;
    for (row_index = 0u; row_index < environment->len; row_index++) {
        CettaLanguageDefRelationRowV1 *row = &environment->rows[row_index];
        uint32_t item_index;
        free(row->relation.bytes);
        for (item_index = 0u; item_index < row->tuple_len; item_index++)
            cetta_ld_pattern_v1_free(&row->tuple[item_index]);
        free(row->tuple);
    }
    free(environment->rows);
    memset(environment, 0, sizeof(*environment));
}

void structural_tree_relabel_resource_free(void *opaque) {
    cetta_structural_tree_relabel_v1_free(opaque);
}

bool structural_tree_relabel_resource_load_composition(
    const char *composition_path, const char *entry_operator,
    const char *label_operator, CettaStructuralTreeRelabelV1 **out,
    CettaStructuralTreeRelabelV1Status *status,
    char *error, size_t error_size) {
    Arena composition_arena;
    Atom *root;
    char resolved[CETTA_LANGDEF_MAX_SOURCES][PATH_MAX];
    const char *sources[CETTA_LANGDEF_MAX_SOURCES];
    size_t source_count = 0u;
    bool saw_name = false;
    bool ok = false;

    if (out)
        *out = NULL;
    if (status)
        *status = CETTA_TREE_RELABEL_V1_BAD_ARGUMENT;
    if (!composition_path || !entry_operator || !label_operator || !out) {
        langdef_set_error(
            error, error_size,
            "invalid structural tree relabel composition request");
        return false;
    }

    arena_init(&composition_arena);
    root = cetta_langdef_read_single_form(
        composition_path, &composition_arena, error, error_size);
    if (!root || root->kind != ATOM_EXPR || root->expr.len < 3u ||
        !atom_is_symbol(root->expr.elems[0], "gslt-composition-v1")) {
        if (root)
            langdef_set_error(
                error, error_size,
                "structural tree relabel composition is malformed");
        if (status)
            *status = CETTA_TREE_RELABEL_V1_INVALID_PRESENTATION;
        goto done;
    }
    for (CettaExprIndex index = 1u; index < root->expr.len; index++) {
        Atom *field = root->expr.elems[index];
        const char *value = NULL;

        if (cetta_langdef_expr_head(field, "name", 1u)) {
            if (saw_name ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value) ||
                value[0] == '\0') {
                langdef_set_error(
                    error, error_size,
                    "structural tree relabel composition has an invalid name");
                if (status)
                    *status = CETTA_TREE_RELABEL_V1_INVALID_PRESENTATION;
                goto done;
            }
            saw_name = true;
        } else if (cetta_langdef_expr_head(field, "source", 1u)) {
            if (source_count >= CETTA_LANGDEF_MAX_SOURCES ||
                !cetta_langdef_text_arg(field->expr.elems[1], &value) ||
                value[0] == '\0') {
                langdef_set_error(
                    error, error_size,
                    "structural tree relabel composition has an invalid source");
                if (status)
                    *status = CETTA_TREE_RELABEL_V1_INVALID_PRESENTATION;
                goto done;
            }
            if (!cetta_langdef_path_join(
                    composition_path, value, resolved[source_count],
                    sizeof(resolved[source_count]), error, error_size)) {
                if (status)
                    *status = CETTA_TREE_RELABEL_V1_INVALID_PRESENTATION;
                goto done;
            }
            for (size_t prior = 0u; prior < source_count; prior++) {
                if (strcmp(resolved[prior], resolved[source_count]) == 0) {
                    langdef_set_error(
                        error, error_size,
                        "structural tree relabel composition repeats a source");
                    if (status)
                        *status = CETTA_TREE_RELABEL_V1_INVALID_PRESENTATION;
                    goto done;
                }
            }
            sources[source_count] = resolved[source_count];
            source_count++;
        } else {
            langdef_set_error(
                error, error_size,
                "structural tree relabel composition has an unknown field");
            if (status)
                *status = CETTA_TREE_RELABEL_V1_INVALID_PRESENTATION;
            goto done;
        }
    }
    if (!saw_name || source_count == 0u) {
        langdef_set_error(
            error, error_size,
            "structural tree relabel composition requires a name and sources");
        if (status)
            *status = CETTA_TREE_RELABEL_V1_INVALID_PRESENTATION;
        goto done;
    }
    ok = cetta_structural_tree_relabel_v1_load_paths(
        sources, source_count, entry_operator, label_operator,
        out, status, error, error_size);

done:
    arena_free(&composition_arena);
    return ok;
}

void deterministic_equation_resource_free(void *opaque) {
    cetta_deterministic_equation_plan_v1_free(opaque);
}

CettaLanguageDefTermV1 *language_def_term_resource_load(
    const char *path, char *error, size_t error_size) {
    CettaLanguageDefTermV1 *resource;
    CettaOpLangV1Status wire_status = CETTA_OP_LANG_V1_INTERNAL_FAILURE;
    CettaLdCoreV1Status core_status = CETTA_LD_CORE_V1_BAD_ARGUMENT;

    if (!path) {
        langdef_set_error(error, error_size,
                          "language definition path is missing");
        return NULL;
    }
    resource = calloc(1u, sizeof(*resource));
    if (!resource) {
        langdef_set_error(error, error_size,
                          "language definition allocation failed");
        return NULL;
    }
    cetta_op_lang_v1_init(&resource->wire);
    cetta_language_def_core_v1_init(&resource->language);
    cetta_ld_cr_v1_program_init(&resource->contextual_program);
    if (!cetta_op_lang_v1_parse_file(
            &resource->wire, path, 4000000u, 8000000u,
            &wire_status, error, error_size) ||
        !cetta_language_def_core_v1_decode(
            &resource->language, &resource->wire, 200000u,
            &core_status, error, error_size)) {
        language_def_term_resource_free(resource);
        return NULL;
    }
    resource->contextual_status = CETTA_LD_CR_V1_OK;
    resource->contextual_ready = cetta_ld_cr_v1_compile(
        &resource->contextual_program, &resource->language,
        &resource->contextual_status, resource->contextual_error,
        sizeof(resource->contextual_error));
    return resource;
}

CettaAuthoredParserV1 *authored_parser_resource_alloc(
    char *error, size_t error_size) {
    CettaAuthoredParserV1 *resource;
    resource = calloc(1u, sizeof(*resource));
    if (!resource) {
        langdef_set_error(error, error_size,
                          "authored parser allocation failed");
        return NULL;
    }
    cetta_op_lang_v1_init(&resource->wire);
    cetta_language_def_core_v1_init(&resource->language);
    cetta_op_lang_v1_document_init(&resource->profile_document);
    cetta_ld_parser_profile_v1_init(&resource->profile);
    cetta_ld_parser_pack_v1_init(&resource->compiled);
    ppnative_v1_prepared_init(&resource->prepared);
    cetta_parser_token_runtime_v1_init(&resource->token_runtime);
    arena_init(&resource->storage);
    resource->users = 1u;
    return resource;
}

bool authored_parser_resource_decode(
    CettaAuthoredParserV1 *resource,
    char *error, size_t error_size) {
    CettaLdCoreV1Status core_status = CETTA_LD_CORE_V1_BAD_ARGUMENT;
    CettaLdParserPackV1Status parser_status =
        CETTA_LD_PARSER_PACK_V1_BAD_ARGUMENT;

    if (error && error_size > 0u)
        error[0] = '\0';
    if (!cetta_language_def_core_v1_decode(
            &resource->language, &resource->wire, 500000u,
            &core_status, error, error_size) ||
        core_status != CETTA_LD_CORE_V1_OK) {
        if (error && error_size > 0u && error[0] == '\0') {
            (void)snprintf(
                error, error_size, "authored LanguageDef status: %s",
                cetta_ld_core_v1_status_name(core_status));
        }
        return false;
    }
    if (error && error_size > 0u)
        error[0] = '\0';
    if (!cetta_ld_parser_profile_v1_decode(
            &resource->profile, &resource->profile_document, 100000u,
            &parser_status, error, error_size) ||
        parser_status != CETTA_LD_PARSER_PACK_V1_OK) {
        if (error && error_size > 0u && error[0] == '\0') {
            (void)snprintf(
                error, error_size, "authored parser profile decode: %s",
                cetta_ld_parser_pack_v1_status_name(parser_status));
        }
        return false;
    }
    return true;
}

static bool authored_parser_build_predictive(
    CettaAuthoredParserV1 *resource, char *error, size_t error_size) {
    bool ok;
    if (resource->compiled.tokenized) {
        ok = cetta_parser_token_runtime_v1_build_predictive(&resource->token_runtime,
            &resource->predictive, error, error_size);
    } else {
        PPNativeV1PreparedView view;
        ok = ppnative_v1_prepared_immutable_view(&resource->prepared, &view) &&
            cetta_lp_native_predictive_build(view.gll, view.terminal_plan->terminals,
                view.terminal_plan->len, false, UINT32_MAX, UINT32_MAX, &resource->predictive, error, error_size);
    }
    resource->predictive_ready = ok;
    return ok;
}

bool authored_parser_resource_finish(
    CettaAuthoredParserV1 *resource, char *error, size_t error_size) {
    CettaLdParserPackV1Status parser_status = CETTA_LD_PARSER_PACK_V1_BAD_ARGUMENT;
    if (!authored_parser_resource_decode(resource, error, error_size)) return false;
    if (error && error_size > 0u)
        error[0] = '\0';
    if (!cetta_language_def_parser_pack_v1_compile(
            &resource->compiled, &resource->language,
            resource->wire.authority_sha256, &resource->profile,
            2000000u, &parser_status, error, error_size) ||
        parser_status != CETTA_LD_PARSER_PACK_V1_OK) {
        if (error && error_size > 0u && error[0] == '\0') {
            (void)snprintf(
                error, error_size, "authored parser compile status: %s",
                cetta_ld_parser_pack_v1_status_name(parser_status));
        }
        return false;
    }
    if (error && error_size > 0u)
        error[0] = '\0';
    if (!(resource->compiled.tokenized ?
        cetta_parser_token_runtime_v1_prepare(&resource->token_runtime,
            &resource->compiled, resource->profile.tokens, 2000000u, error, error_size)
        : ppnative_v1_prepare(
            &resource->prepared, &resource->compiled.pack,
            resource->compiled.start_state, error, error_size))) {
        return false;
    }
    if (!authored_parser_build_predictive(resource, error, error_size)) return false;
    resource->name = malloc((size_t)resource->language.name.len + 1u);
    if (!resource->name) {
        langdef_set_error(error, error_size,
                          "authored parser name allocation failed");
        return false;
    }
    if (resource->language.name.len > 0u) {
        memcpy(resource->name, resource->language.name.bytes,
               resource->language.name.len);
    }
    resource->name[resource->language.name.len] = '\0';
    resource->preparation_ready = true;
    resource->corridor_licensed = true;
    return true;
}

static void authored_parser_structured_root_free(
    CettaOpLangV1SExpr *root) {
    CettaOpLangV1Document document;

    cetta_op_lang_v1_document_init(&document);
    document.root = root;
    cetta_op_lang_v1_document_free(&document);
}

static char *authored_parser_structured_text_copy(
    AuthoredParserStructuredValueContext *context,
    const char *text, size_t length) {
    char *copy;

    if (!context || !text || length > UINT32_MAX) {
        langdef_set_error(context ? context->error : NULL,
                          context ? context->error_size : 0u,
                          "structured parser value text is too large");
        return NULL;
    }
    copy = malloc(length + 1u);
    if (!copy) {
        langdef_set_error(context->error, context->error_size,
                          "structured parser value allocation failed");
        return NULL;
    }
    if (length > 0u)
        memcpy(copy, text, length);
    copy[length] = '\0';
    return copy;
}

static CettaOpLangV1SExpr *authored_parser_structured_value_decode_node(
    Atom *value, AuthoredParserStructuredValueContext *context) {
    CettaOpLangV1SExpr *node = NULL;
    const char *text;
    size_t length;
    if (!value || !context || context->remaining_work == 0u) {
        langdef_set_error(
            context ? context->error : NULL,
            context ? context->error_size : 0u,
            "structured parser value exceeded its decoding bound");
        return NULL;
    }
    context->remaining_work--;
    node = calloc(1u, sizeof(*node));
    if (!node) {
        langdef_set_error(context->error, context->error_size,
                          "structured parser value allocation failed");
        return NULL;
    }
    if (value->kind == ATOM_SYMBOL) {
        text = atom_name_cstr(value);
        if (!text)
            goto unsupported;
        if (strlen(text) != symbol_len(g_symbols, atom_symbol_current_id(value))) goto unsupported_symbol;
        node->kind = CETTA_OP_LANG_V1_SEXPR_SYMBOL;
        node->as.symbol = authored_parser_structured_text_copy(
            context, text, strlen(text));
        if (!node->as.symbol)
            goto failed;
        return node;
    }
    if (value->kind == ATOM_GROUNDED &&
        value->ground.gkind == GV_STRING) {
        text = value->ground.sval;
        length = atom_string_len(value);
        if (length > UINT32_MAX)
            goto too_large;
        node->kind = CETTA_OP_LANG_V1_SEXPR_STRING;
        node->as.string.bytes = (uint8_t *)
            authored_parser_structured_text_copy(context, text, length);
        if (!node->as.string.bytes)
            goto failed;
        node->as.string.len = (uint32_t)length;
        return node;
    }
    if (value->kind == ATOM_GROUNDED && value->ground.gkind == GV_BIGINT) {
        const char *digits = atom_bigint_cstr(value);
        if (!digits || !*digits || strspn(digits, "0123456789") != strlen(digits)) goto unsupported;
        node->kind = CETTA_OP_LANG_V1_SEXPR_NATURAL;
        node->as.natural = authored_parser_structured_text_copy(context, digits, strlen(digits));
        if (!node->as.natural) goto failed;
        return node;
    }
    if (value->kind == ATOM_GROUNDED &&
        value->ground.gkind == GV_INT && value->ground.ival >= 0) {
        char digits[32];
        int written = snprintf(digits, sizeof(digits), "%" PRId64,
                               value->ground.ival);
        if (written < 0 || (size_t)written >= sizeof(digits))
            goto too_large;
        node->kind = CETTA_OP_LANG_V1_SEXPR_NATURAL;
        node->as.natural = authored_parser_structured_text_copy(
            context, digits, (size_t)written);
        if (!node->as.natural)
            goto failed;
        return node;
    }
    if (value->kind == ATOM_EXPR && value->expr.len > 0u &&
        value->expr.len - 1u <= UINT32_MAX &&
        value->expr.elems[0] &&
        value->expr.elems[0]->kind == ATOM_SYMBOL) {
        text = atom_name_cstr(value->expr.elems[0]);
        if (!text)
            goto unsupported;
        if (strlen(text) != symbol_len(g_symbols, atom_symbol_current_id(value->expr.elems[0]))) goto unsupported_symbol;
        node->kind = CETTA_OP_LANG_V1_SEXPR_APPLICATION;
        node->as.application.head = authored_parser_structured_text_copy(
            context, text, strlen(text));
        if (!node->as.application.head)
            goto failed;
        if (value->expr.len > 1u) {
            if (value->expr.len - 1u > context->remaining_work) {
                langdef_set_error(context->error, context->error_size,
                    "structured parser value exceeded its decoding bound");
                goto failed;
            }
            node->as.application.arguments = calloc(
                (size_t)(value->expr.len - 1u),
                sizeof(*node->as.application.arguments));
            if (!node->as.application.arguments) {
                langdef_set_error(
                    context->error, context->error_size,
                    "structured parser value child allocation failed");
                goto failed;
            }
        }
        /* The iterative caller attaches children in source order. Until
         * then argument_len is zero, so every partial node is releasable. */
        return node;
    }

    goto unsupported;
unsupported_symbol:
    langdef_set_error(context->error, context->error_size,
        "structured parser value contains a NUL-bearing wire symbol");
    goto failed;
unsupported:
    langdef_set_error(
        context->error, context->error_size,
        "structured parser value contains a variable or unsupported grounded atom");
    goto failed;
too_large:
    langdef_set_error(context->error, context->error_size,
                      "structured parser value is too large");
failed:
    authored_parser_structured_root_free(node);
    return NULL;
}

static void authored_parser_structured_digest_u32(
    CettaNativeSha256 *sha, uint32_t value) {
    uint8_t bytes[4] = {
        (uint8_t)(value >> 24u),
        (uint8_t)(value >> 16u),
        (uint8_t)(value >> 8u),
        (uint8_t)value,
    };

    cetta_native_sha256_update(sha, bytes, sizeof(bytes));
}

static void authored_parser_structured_digest_header(
    CettaNativeSha256 *sha, const CettaOpLangV1SExpr *node,
    uint32_t argument_len) {
    uint8_t tag = (uint8_t)node->kind;
    size_t length;

    cetta_native_sha256_update(sha, &tag, 1u);
    switch (node->kind) {
    case CETTA_OP_LANG_V1_SEXPR_SYMBOL:
        length = strlen(node->as.symbol);
        authored_parser_structured_digest_u32(sha, (uint32_t)length);
        cetta_native_sha256_update(
            sha, (const uint8_t *)node->as.symbol, length);
        break;
    case CETTA_OP_LANG_V1_SEXPR_STRING:
        authored_parser_structured_digest_u32(
            sha, node->as.string.len);
        cetta_native_sha256_update(
            sha, node->as.string.bytes, node->as.string.len);
        break;
    case CETTA_OP_LANG_V1_SEXPR_NATURAL:
        length = strlen(node->as.natural);
        authored_parser_structured_digest_u32(sha, (uint32_t)length);
        cetta_native_sha256_update(
            sha, (const uint8_t *)node->as.natural, length);
        break;
    case CETTA_OP_LANG_V1_SEXPR_APPLICATION:
        length = strlen(node->as.application.head);
        authored_parser_structured_digest_u32(sha, (uint32_t)length);
        cetta_native_sha256_update(
            sha, (const uint8_t *)node->as.application.head, length);
        authored_parser_structured_digest_u32(
            sha, argument_len);
        break;
    }
}

CettaOpLangV1SExpr *authored_parser_structured_value_decode(
    Atom *value, AuthoredParserStructuredValueContext *context,
    char authority_sha256[65]) {
    typedef struct {
        Atom *value;
        CettaOpLangV1SExpr *node;
    } Frame;
    Frame *frames = NULL;
    size_t frame_len = 0u, frame_cap = 0u;
    CettaOpLangV1SExpr *root = NULL;
    CettaNativeSha256 sha;
    static const uint8_t domain[] =
        "cetta-structured-language-value-v1";

    if (authority_sha256) {
        cetta_native_sha256_init(&sha);
        cetta_native_sha256_update(&sha, domain, sizeof(domain) - 1u);
    }
    /* Preorder decoding also emits exactly the existing tagged digest
     * stream: node header, then each child from left to right. No text
     * round trip or second tree traversal is needed. */
    for (;;) {
        CettaOpLangV1SExpr *node =
            authored_parser_structured_value_decode_node(value, context);
        if (!node)
            goto failed;
        if (frame_len > 0u) {
            CettaOpLangV1SExpr *parent = frames[frame_len - 1u].node;
            parent->as.application.arguments[
                parent->as.application.argument_len++] = node;
        } else {
            root = node;
        }
        uint32_t argument_len = node->kind == CETTA_OP_LANG_V1_SEXPR_APPLICATION
            ? (uint32_t)(value->expr.len - 1u) : 0u;
        if (authority_sha256) authored_parser_structured_digest_header(&sha, node, argument_len);
        if (argument_len > 0u) {
            if (frame_len == frame_cap) {
                size_t next = frame_cap ? frame_cap * 2u : 32u;
                if (next < frame_cap || next > SIZE_MAX / sizeof(*frames))
                    goto allocation_failed;
                Frame *grown = realloc(frames, next * sizeof(*frames));
                if (!grown)
                    goto allocation_failed;
                frames = grown;
                frame_cap = next;
            }
            frames[frame_len++] = (Frame){.value = value, .node = node};
        }
        while (frame_len > 0u) {
            Frame *frame = &frames[frame_len - 1u];
            uint32_t attached = frame->node->as.application.argument_len;
            if (attached < frame->value->expr.len - 1u) {
                value = frame->value->expr.elems[attached + 1u];
                break;
            }
            --frame_len;
        }
        if (frame_len == 0u)
            break;
    }
    free(frames);
    if (authority_sha256) cetta_native_sha256_finish_hex(&sha, authority_sha256);
    return root;

allocation_failed:
    langdef_set_error(context->error, context->error_size,
                     "structured parser value frame allocation failed");
failed:
    free(frames);
    authored_parser_structured_root_free(root);
    return NULL;
}

bool authored_parser_structured_value_decode_language(
    CettaOperationalLanguageDefV1 *out, Atom *value,
    char *error, size_t error_size) {
    AuthoredParserStructuredValueContext context = {
        .remaining_work = 500000u,
        .error = error,
        .error_size = error_size,
    };
    CettaOpLangV1Status status = CETTA_OP_LANG_V1_INTERNAL_FAILURE;
    char authority_sha256[65];
    CettaOpLangV1SExpr *root = authored_parser_structured_value_decode(
        value, &context, authority_sha256);

    if (!root)
        return false;
    if (!cetta_op_lang_v1_adopt_structured_root(
            out, root, authority_sha256,
            &status, error, error_size)) {
        if (error && error_size > 0u && error[0] == '\0') {
            (void)snprintf(
                error, error_size,
                "structured LanguageDef decode status: %s",
                cetta_op_lang_v1_status_name(status));
        }
        return false;
    }
    return true;
}

bool authored_parser_structured_value_decode_document(
    CettaOpLangV1Document *out, Atom *value,
    char *error, size_t error_size) {
    AuthoredParserStructuredValueContext context = {
        .remaining_work = 200000u,
        .error = error,
        .error_size = error_size,
    };
    char authority_sha256[65];
    CettaOpLangV1SExpr *root = authored_parser_structured_value_decode(
        value, &context, authority_sha256);

    if (!root)
        return false;
    cetta_op_lang_v1_document_free(out);
    cetta_op_lang_v1_document_init(out);
    out->root = root;
    memcpy(out->authority_sha256, authority_sha256, sizeof(authority_sha256));
    return true;
}

CettaLanguageDefTermV1 *language_def_term_resource_from_value(
    Atom *value, char *error, size_t error_size) {
    CettaLanguageDefTermV1 *resource = calloc(1u, sizeof(*resource));
    if (!resource) { langdef_set_error(error, error_size, "LanguageDef allocation failed"); return NULL; }
    cetta_op_lang_v1_init(&resource->wire);
    cetta_language_def_core_v1_init(&resource->language);
    cetta_ld_cr_v1_program_init(&resource->contextual_program);
    CettaLdCoreV1Status status = CETTA_LD_CORE_V1_BAD_ARGUMENT;
    if (!authored_parser_structured_value_decode_language(&resource->wire, value, error, error_size) ||
        !cetta_language_def_core_v1_decode(&resource->language, &resource->wire, 200000u, &status, error, error_size)) {
        language_def_term_resource_free(resource); return NULL;
    }
    resource->contextual_status = CETTA_LD_CR_V1_OK;
    resource->contextual_ready = cetta_ld_cr_v1_compile(&resource->contextual_program, &resource->language,
        &resource->contextual_status, resource->contextual_error, sizeof(resource->contextual_error));
    return resource;
}

/* Convert physical grammar data without evaluating it or assigning new
 * authority. The explicit stack supports large declaration lists. */
Atom *authored_parser_store_source(Arena *arena, const CettaOpLangV1SExpr *root) {
    typedef struct { const CettaOpLangV1SExpr *node; Atom **fields; uint32_t next; } Frame;
    Frame *frames = NULL;
    size_t depth = 0u, capacity = 0u;
    const CettaOpLangV1SExpr *node = root;
    Atom *value = NULL;
    for (;;) {
        if (!node) goto failed;
        if (node->kind == CETTA_OP_LANG_V1_SEXPR_APPLICATION) {
            uint32_t length = node->as.application.argument_len;
            if (length == UINT32_MAX) goto failed;
            Atom **fields = arena_alloc(arena, ((size_t)length + 1u) * sizeof(*fields));
            if (!fields) goto failed;
            fields[0] = atom_symbol(arena, node->as.application.head);
            if (length) {
                if (depth == capacity) {
                    size_t next = capacity ? capacity * 2u : 32u;
                    if (next <= capacity || next > SIZE_MAX / sizeof(*frames)) goto failed;
                    Frame *grown = realloc(frames, next * sizeof(*frames));
                    if (!grown) goto failed;
                    frames = grown; capacity = next;
                }
                frames[depth++] = (Frame){node, fields, 0u};
                node = node->as.application.arguments[0];
                continue;
            }
            value = atom_expr(arena, fields, 1u);
        } else if (node->kind == CETTA_OP_LANG_V1_SEXPR_SYMBOL)
            value = atom_symbol(arena, node->as.symbol);
        else if (node->kind == CETTA_OP_LANG_V1_SEXPR_STRING)
            value = atom_string_n(arena, (const char *)node->as.string.bytes, node->as.string.len);
        else if (node->kind == CETTA_OP_LANG_V1_SEXPR_NATURAL)
            value = atom_bigint(arena, node->as.natural);
        else goto failed;
        if (!value) goto failed;
        while (depth) {
            Frame *frame = &frames[depth - 1u];
            frame->fields[++frame->next] = value;
            if (frame->next < frame->node->as.application.argument_len) {
                node = frame->node->as.application.arguments[frame->next];
                break;
            }
            value = atom_expr(arena, frame->fields, frame->next + 1u);
            if (!value) goto failed;
            --depth;
        }
        if (!depth) { free(frames); return value; }
    }
failed:
    free(frames);
    return NULL;
}

/* The digest slot is excluded from its own content identity. Trusted loading
 * consumes the stored identity; only freeze and checked load hash the bytes. */
bool authored_parser_artifact_digest(const uint8_t *bytes, size_t length, char out[65]) {
    static const uint8_t zero_digest[64] =
        "0000000000000000000000000000000000000000000000000000000000000000";
    static const uint8_t domain[] = "cetta-general-parser-artifact-v1";
    if (!bytes || length < 136u) return false;
    CettaNativeSha256 sha;
    cetta_native_sha256_init(&sha);
    cetta_native_sha256_update(&sha, domain, sizeof(domain) - 1u);
    cetta_native_sha256_update(&sha, bytes, 72u);
    cetta_native_sha256_update(&sha, zero_digest, sizeof(zero_digest));
    cetta_native_sha256_update(&sha, bytes + 136u, length - 136u);
    cetta_native_sha256_finish_hex(&sha, out);
    return true;
}

bool authored_parser_freeze_bytes(const CettaAuthoredParserV1 *resource,
    CettaParserStrategyV1 strategy,
    uint8_t **bytes, size_t *length, char digest[65], char *error, size_t error_size) {
    PPTableSnapshotV1 snapshot;
    Arena arena;
    Atom *lexer = NULL;
    uint8_t *output = NULL;
    size_t metadata_len = 0u, size = 0u, written = 0u;
    bool ok = false;
    pp_table_snapshot_v1_init(&snapshot);
    arena_init(&arena);
    if (!resource || !bytes || !length || !resource->preparation_ready) goto done;
    if (resource->compiled.tokenized) {
        if (!cetta_parser_token_runtime_v1_export_program(&resource->token_runtime,
                &snapshot, &arena, &lexer, error, error_size)) goto done;
    } else {
        PPNativeV1PreparedView view;
        if (!ppnative_v1_prepared_immutable_view(&resource->prepared, &view) ||
            !cetta_lp_native_gll_prepared_export_program(view.gll, &snapshot.gll, error, error_size) ||
            !cetta_lp_native_glr_prepared_export_program(view.glr, &snapshot.slr, error, error_size)) goto done;
        snapshot.kernel = PP_TABLE_SNAPSHOT_V1_KERNEL_GENERAL;
        strcpy(snapshot.profile, "parserpack-general");
        memcpy(snapshot.syntax_digest, resource->compiled.pack.source_digest, 65u);
        snapshot.scalar_terminals.terminals = calloc(view.terminal_plan->len ? view.terminal_plan->len : 1u,
            sizeof(*snapshot.scalar_terminals.terminals));
        snapshot.scalar_terminals.owned_ranges = calloc(view.terminal_plan->len ? view.terminal_plan->len : 1u,
            sizeof(*snapshot.scalar_terminals.owned_ranges));
        if (!snapshot.scalar_terminals.terminals || !snapshot.scalar_terminals.owned_ranges) goto done;
        snapshot.scalar_terminals.len = view.terminal_plan->len;
        for (uint32_t i = 0u; i < view.terminal_plan->len; ++i) {
            const CettaLpNativeUtf8Terminal *source = &view.terminal_plan->terminals[i];
            snapshot.scalar_terminals.terminals[i] = *source;
            if (!source->range_len) {
                snapshot.scalar_terminals.terminals[i].ranges = NULL;
                continue;
            }
            CettaLpNativeUnicodeRange *ranges = malloc((size_t)source->range_len * sizeof(*ranges));
            if (!ranges) goto done;
            memcpy(ranges, source->ranges, (size_t)source->range_len * sizeof(*ranges));
            snapshot.scalar_terminals.terminals[i].ranges = ranges;
            snapshot.scalar_terminals.owned_ranges[i] = ranges;
        }
        lexer = atom_symbol(&arena, "ParserNoTokenProgramV1");
    }
    memset(snapshot.artifact_digest, '0', 64u); snapshot.artifact_digest[64] = '\0';
    Atom *args[] = {atom_int(&arena, 2u), authored_parser_store_source(&arena, resource->wire.root),
        authored_parser_store_source(&arena, resource->profile_document.root),
        cetta_ld_parser_pack_v1_export_storage(&arena, &resource->compiled, error, error_size), lexer,
        resource->syntax_value ? atom_deep_copy(&arena, resource->syntax_value)
                               : atom_symbol(&arena, "ParserNoSyntaxEnvelopeV1"),
        atom_string(&arena, resource->syntax_key),
        resource->predictive_ready ? cetta_lp_native_predictive_export_storage(&arena, &resource->predictive)
                                   : atom_symbol(&arena, "ParserNoPredictiveProgramV1"),
        atom_int(&arena, strategy)};
    for (uint32_t i = 0u; i < 9u; ++i) if (!args[i]) goto done;
    Atom *metadata = langdef_expr(&arena, "ParserArtifactStoredV1", args, 9u);
    if (!metadata || !fh_ground_term_v1_render(metadata, &snapshot.general_metadata,
            &metadata_len, error, error_size) || metadata_len > UINT32_MAX) goto done;
    snapshot.general_metadata_len = (uint32_t)metadata_len;
    if (!pp_table_snapshot_v1_size(&snapshot, &size, error, error_size)) goto done;
    output = malloc(size);
    if (!output || !pp_table_snapshot_v1_write(&snapshot, output, size, &written, error, error_size) ||
        written != size || !authored_parser_artifact_digest(output, size, digest)) goto done;
    memcpy(output + 72u, digest, 64u);
    *bytes = output; *length = size; output = NULL;
    ok = true;
done:
    free(output);
    arena_free(&arena);
    pp_table_snapshot_v1_free(&snapshot);
    if (!ok && error && error_size && !error[0])
        langdef_set_error(error, error_size, "parser artifact export failed");
    return ok;
}

bool authored_parser_stored_grammar_matches(
    const CettaLdParserPackV1 *compiled, const CettaLpNativeGllProgram *grammar,
    char *error, size_t error_size) {
    const PPABIV1Pack *pack = &compiled->pack;
    const PPNativeV1ForestExtension *extension = compiled->tokenized ? &compiled->token_bindings.extension : NULL;
    uint64_t total = (uint64_t)pack->production_len + (extension ? extension->production_len : 0u);
    if (total != grammar->production_len || !grammar->productions) goto failed;
    int32_t start = ppnative_v1_state_find_extended(pack, extension, compiled->start_state);
    if (start < 0 || (uint32_t)start != grammar->start_nonterminal) goto failed;
    for (uint32_t p = 0u; p < grammar->production_len; ++p) {
        uint32_t lhs, length;
        const PPABIV1Item *items;
        if (p < pack->production_len) {
            const PPABIV1Production *production = &pack->productions[p];
            lhs = production->lhs_state_id; length = production->item_len; items = production->items;
        } else {
            const PPNativeV1ProductionExtension *production = &extension->productions[p - pack->production_len];
            lhs = production->lhs_state_id; length = production->item_len; items = production->items;
        }
        const CettaLpNativeProduction *stored = &grammar->productions[p];
        if (stored->lhs != lhs || stored->rhs_len != length || (length && !stored->rhs)) goto failed;
        for (uint32_t j = 0u; j < length; ++j) {
            CettaLpNativeSymbolKind kind = items[j].kind == PPABI_V1_ITEM_TERMINAL
                ? CETTA_LP_NATIVE_SYMBOL_TM : CETTA_LP_NATIVE_SYMBOL_HL;
            if (stored->rhs[j].kind != kind || stored->rhs[j].name != items[j].dense_id || stored->rhs[j].scope)
                goto failed;
        }
    }
    return true;
failed:
    langdef_set_error(error, error_size, "stored recognizer occurrence grammar differs from its ParserPack");
    return false;
}

bool authored_parser_publish_artifact(const char *path, const uint8_t *bytes,
    size_t length, char *error, size_t error_size) {
    return cetta_prepared_artifact_v1_publish(path, bytes, length, error, error_size);
}

#endif
