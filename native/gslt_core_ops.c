#define _XOPEN_SOURCE 700

/*
 * GSLT core: host-neutral operations and pull-based multi-outcome cursors
 * (parse, admit, alpha-equality, free names, composition, contextual rewrite
 * steps, and tcalc rendering).  Operates purely on terms, arenas, and
 * structured refusals; never includes eval.h, library.h or space.h.
 */

#include "native/gslt_core_internal.h"

#ifdef CETTA_LANGDEF_ARTIFACT_ONLY
typedef int gslt_core_ops_artifact_only_tu_;
#else

struct GsltCoreCursor {
    CettaLdCrV1Results results;
    char **rule_names;
    uint32_t rule_name_len;
    uint32_t index;
    bool closed;
};

static bool core_text_equal(const CettaLdTextV1 *left,
                            const CettaLdTextV1 *right) {
    if (!left || !right || left->len != right->len)
        return false;
    if (left->len == 0u)
        return true;
    return left->bytes && right->bytes &&
        memcmp(left->bytes, right->bytes, left->len) == 0;
}

static bool core_optional_text_equal(const CettaLdOptionalTextV1 *left,
                                     const CettaLdOptionalTextV1 *right) {
    if (!left || !right || left->present != right->present)
        return false;
    return !left->present || core_text_equal(&left->value, &right->value);
}

static char *core_dup_ld_text(const CettaLdTextV1 *text) {
    char *copy;
    if (!text)
        return NULL;
    copy = malloc((size_t)text->len + 1u);
    if (!copy)
        return NULL;
    if (text->len > 0u && text->bytes)
        memcpy(copy, text->bytes, text->len);
    copy[text->len] = '\0';
    return copy;
}

static GsltCoreRefusalCode core_refusal_for_pattern_atom_status(
    CettaLdPatternAtomV1Status status) {
    switch (status) {
    case CETTA_LD_PATTERN_ATOM_V1_RESOURCE_LIMIT:
    case CETTA_LD_PATTERN_ATOM_V1_ALLOCATION_FAILURE:
        return GSLT_CORE_REFUSAL_RESOURCE;
    case CETTA_LD_PATTERN_ATOM_V1_BAD_ARGUMENT:
    case CETTA_LD_PATTERN_ATOM_V1_MALFORMED:
    case CETTA_LD_PATTERN_ATOM_V1_UNSUPPORTED_PROFILE:
    case CETTA_LD_PATTERN_ATOM_V1_OK:
        return GSLT_CORE_REFUSAL_REQUEST;
    }
    return GSLT_CORE_REFUSAL_FAILED;
}

static GsltCoreRefusalCode core_refusal_for_cr_status(
    CettaLdCrV1Status status) {
    switch (status) {
    case CETTA_LD_CR_V1_WORK_LIMIT:
    case CETTA_LD_CR_V1_ALLOCATION_FAILURE:
        return GSLT_CORE_REFUSAL_RESOURCE;
    case CETTA_LD_CR_V1_BAD_ARGUMENT:
    case CETTA_LD_CR_V1_UNSUPPORTED_PROFILE:
        return GSLT_CORE_REFUSAL_REQUEST;
    case CETTA_LD_CR_V1_PROVIDER_FAILURE:
    case CETTA_LD_CR_V1_INTERNAL_FAILURE:
    case CETTA_LD_CR_V1_OK:
        return GSLT_CORE_REFUSAL_FAILED;
    }
    return GSLT_CORE_REFUSAL_FAILED;
}

/* ---- parse --------------------------------------------------------------- */

Atom *gslt_core_parse(const struct CettaAuthoredParserV1 *parser,
                      const uint8_t *bytes, size_t len,
                      Arena *arena, GsltCoreRefusal *refusal) {
    gslt_core_refusal_clear(refusal);
    if (!parser || !arena || (!bytes && len > 0u))
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            "gslt_core_parse expects a live authored parser and source bytes");
    return authored_parser_parse_bytes(
        parser, bytes, len, false, 0u, arena, refusal);
}

/* ---- admit --------------------------------------------------------------- */

Atom *gslt_core_admit_pattern(const CettaLanguageDefCoreV1 *language,
                              const char *category, Atom *pattern_wire,
                              Arena *arena, GsltCoreRefusal *refusal) {
    CettaLdPatternV1 pattern;
    CettaLdPatternAtomV1Status wire_status = CETTA_LD_PATTERN_ATOM_V1_BAD_ARGUMENT;
    CettaLdPatternAdmissionV1Status admission_status = CETTA_LD_PA_V1_BAD_ARGUMENT;
    char detail[256] = {0};

    gslt_core_refusal_clear(refusal);
    if (!language || !category || !pattern_wire || !arena)
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            "gslt_core_admit_pattern expects a language, category, and Pattern wire");
    cetta_ld_pattern_v1_init(&pattern);
    if (!cetta_ld_pattern_atom_v1_decode(
            &pattern, pattern_wire, LANGDEF_DEFAULT_REPLAY_DEPTH,
            LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS, &wire_status,
            detail, sizeof(detail))) {
        cetta_ld_pattern_v1_free(&pattern);
        return gslt_core_refuse(
            refusal, core_refusal_for_pattern_atom_status(wire_status),
            detail[0] ? detail : "Pattern wire decode failed");
    }
    bool admitted = cetta_language_def_pattern_v1_admit(
        language, category, &pattern, LANGDEF_DEFAULT_REPLAY_DEPTH,
        LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS, &admission_status,
        detail, sizeof(detail));
    cetta_ld_pattern_v1_free(&pattern);
    if (admitted)
        return langdef_expr(arena, "Gslt:Admitted", NULL, 0u);
    if (admission_status == CETTA_LD_PA_V1_RESOURCE_LIMIT)
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_RESOURCE,
            detail[0] ? detail : "Pattern admission hit resource limit");
    {
        Atom *fields[2] = {
            atom_symbol(arena, cetta_ld_pattern_admission_v1_status_name(admission_status)),
            atom_string(arena, detail[0] ? detail : "Pattern rejected"),
        };
        return langdef_expr(arena, "Gslt:Rejected", fields, 2u);
    }
}

Atom *gslt_core_admit_term(const CettaLanguageDefCoreV1 *language,
                           const char *category, Atom *term,
                           Arena *arena, GsltCoreRefusal *refusal) {
    CettaLdGroundTermV1Status status = CETTA_LD_GROUND_TERM_V1_BAD_ARGUMENT;
    char detail[256] = {0};

    gslt_core_refusal_clear(refusal);
    if (!language || !category || !term || !arena)
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            "gslt_core_admit_term expects a language, category, and term");
    if (cetta_language_def_ground_term_v1_admit(
            language, category, term, UINT32_MAX,
            LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS, &status,
            detail, sizeof(detail)))
        return langdef_expr(arena, "Gslt:Admitted", NULL, 0u);
    if (status == CETTA_LD_GROUND_TERM_V1_RESOURCE_LIMIT)
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_RESOURCE,
            detail[0] ? detail : "term admission hit resource limit");
    {
        Atom *fields[2] = {
            atom_symbol(arena, cetta_ld_ground_term_v1_status_name(status)),
            atom_string(arena, detail[0] ? detail : "ground term rejected"),
        };
        return langdef_expr(arena, "Gslt:Rejected", fields, 2u);
    }
}

/* ---- alpha-equality ------------------------------------------------------ */

bool gslt_core_pattern_alpha_equal(const CettaLdPatternV1 *left,
                                   const CettaLdPatternV1 *right) {
    uint32_t index;
    if (left == right)
        return true;
    if (!left || !right || left->kind != right->kind)
        return false;
    switch (left->kind) {
    case CETTA_LD_PATTERN_BVAR_V1:
        return left->as.bvar_decimal && right->as.bvar_decimal &&
            strcmp(left->as.bvar_decimal, right->as.bvar_decimal) == 0;
    case CETTA_LD_PATTERN_FVAR_V1:
        return core_text_equal(&left->as.fvar, &right->as.fvar);
    case CETTA_LD_PATTERN_APPLY_V1:
        if (!core_text_equal(&left->as.apply.head, &right->as.apply.head) ||
            left->as.apply.arguments.len != right->as.apply.arguments.len)
            return false;
        for (index = 0u; index < left->as.apply.arguments.len; index++) {
            if (!gslt_core_pattern_alpha_equal(
                    &left->as.apply.arguments.items[index],
                    &right->as.apply.arguments.items[index]))
                return false;
        }
        return true;
    case CETTA_LD_PATTERN_LAMBDA_V1:
        /* Locally nameless: binder display hint is not part of alpha identity. */
        return gslt_core_pattern_alpha_equal(
            left->as.lambda.body, right->as.lambda.body);
    case CETTA_LD_PATTERN_MULTI_LAMBDA_V1:
        /* Locally nameless: arity is significant, binder display names are not. */
        return left->as.multi_lambda.arity_decimal &&
            right->as.multi_lambda.arity_decimal &&
            strcmp(left->as.multi_lambda.arity_decimal,
                   right->as.multi_lambda.arity_decimal) == 0 &&
            gslt_core_pattern_alpha_equal(
                left->as.multi_lambda.body, right->as.multi_lambda.body);
    case CETTA_LD_PATTERN_SUBST_V1:
        return gslt_core_pattern_alpha_equal(
                left->as.subst.body, right->as.subst.body) &&
            gslt_core_pattern_alpha_equal(
                left->as.subst.replacement, right->as.subst.replacement);
    case CETTA_LD_PATTERN_COLLECTION_V1:
        if (left->as.collection.collection_type !=
                right->as.collection.collection_type ||
            left->as.collection.elements.len !=
                right->as.collection.elements.len ||
            !core_optional_text_equal(&left->as.collection.rest,
                                      &right->as.collection.rest))
            return false;
        for (index = 0u; index < left->as.collection.elements.len; index++) {
            if (!gslt_core_pattern_alpha_equal(
                    &left->as.collection.elements.items[index],
                    &right->as.collection.elements.items[index]))
                return false;
        }
        return true;
    }
    return false;
}

Atom *gslt_core_alpha_equal(Atom *left_wire, Atom *right_wire,
                            Arena *arena, GsltCoreRefusal *refusal) {
    CettaLdPatternV1 left;
    CettaLdPatternV1 right;
    CettaLdPatternAtomV1Status status = CETTA_LD_PATTERN_ATOM_V1_BAD_ARGUMENT;
    char detail[256] = {0};

    gslt_core_refusal_clear(refusal);
    if (!left_wire || !right_wire || !arena)
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            "gslt_core_alpha_equal expects two Pattern wire values");
    cetta_ld_pattern_v1_init(&left);
    cetta_ld_pattern_v1_init(&right);
    if (!cetta_ld_pattern_atom_v1_decode(
            &left, left_wire, LANGDEF_DEFAULT_REPLAY_DEPTH,
            LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS, &status,
            detail, sizeof(detail))) {
        cetta_ld_pattern_v1_free(&left);
        return gslt_core_refuse(
            refusal, core_refusal_for_pattern_atom_status(status),
            detail[0] ? detail : "left Pattern wire decode failed");
    }
    if (!cetta_ld_pattern_atom_v1_decode(
            &right, right_wire, LANGDEF_DEFAULT_REPLAY_DEPTH,
            LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS, &status,
            detail, sizeof(detail))) {
        cetta_ld_pattern_v1_free(&left);
        cetta_ld_pattern_v1_free(&right);
        return gslt_core_refuse(
            refusal, core_refusal_for_pattern_atom_status(status),
            detail[0] ? detail : "right Pattern wire decode failed");
    }
    bool equal = gslt_core_pattern_alpha_equal(&left, &right);
    cetta_ld_pattern_v1_free(&left);
    cetta_ld_pattern_v1_free(&right);
    return atom_bool(arena, equal);
}

/* ---- free names ---------------------------------------------------------- */

typedef struct {
    const CettaLdTextV1 **items;
    size_t len;
    size_t cap;
} CoreFreeNameSet;

static bool core_free_names_add(CoreFreeNameSet *set,
                                const CettaLdTextV1 *name) {
    for (size_t i = 0u; i < set->len; i++) {
        if (core_text_equal(set->items[i], name))
            return true;
    }
    if (set->len == set->cap) {
        size_t next_cap = set->cap ? set->cap * 2u : 16u;
        const CettaLdTextV1 **next =
            realloc(set->items, next_cap * sizeof(*next));
        if (!next)
            return false;
        set->items = next;
        set->cap = next_cap;
    }
    set->items[set->len++] = name;
    return true;
}

static bool core_collect_free_names(const CettaLdPatternV1 *pattern,
                                    CoreFreeNameSet *set,
                                    uint32_t depth_limit) {
    uint32_t index;
    if (!pattern)
        return true;
    if (depth_limit == 0u)
        return false;
    switch (pattern->kind) {
    case CETTA_LD_PATTERN_BVAR_V1:
        return true;
    case CETTA_LD_PATTERN_FVAR_V1:
        return core_free_names_add(set, &pattern->as.fvar);
    case CETTA_LD_PATTERN_APPLY_V1:
        for (index = 0u; index < pattern->as.apply.arguments.len; index++) {
            if (!core_collect_free_names(
                    &pattern->as.apply.arguments.items[index],
                    set, depth_limit - 1u))
                return false;
        }
        return true;
    case CETTA_LD_PATTERN_LAMBDA_V1:
        return core_collect_free_names(
            pattern->as.lambda.body, set, depth_limit - 1u);
    case CETTA_LD_PATTERN_MULTI_LAMBDA_V1:
        return core_collect_free_names(
            pattern->as.multi_lambda.body, set, depth_limit - 1u);
    case CETTA_LD_PATTERN_SUBST_V1:
        return core_collect_free_names(
                pattern->as.subst.body, set, depth_limit - 1u) &&
            core_collect_free_names(
                pattern->as.subst.replacement, set, depth_limit - 1u);
    case CETTA_LD_PATTERN_COLLECTION_V1:
        for (index = 0u; index < pattern->as.collection.elements.len; index++) {
            if (!core_collect_free_names(
                    &pattern->as.collection.elements.items[index],
                    set, depth_limit - 1u))
                return false;
        }
        return true;
    }
    return false;
}

Atom *gslt_core_free_names(Atom *pattern_wire,
                           Arena *arena, GsltCoreRefusal *refusal) {
    CettaLdPatternV1 pattern;
    CettaLdPatternAtomV1Status status = CETTA_LD_PATTERN_ATOM_V1_BAD_ARGUMENT;
    CoreFreeNameSet names = {0};
    char detail[256] = {0};

    gslt_core_refusal_clear(refusal);
    if (!pattern_wire || !arena)
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            "gslt_core_free_names expects a Pattern wire value");
    cetta_ld_pattern_v1_init(&pattern);
    if (!cetta_ld_pattern_atom_v1_decode(
            &pattern, pattern_wire, LANGDEF_DEFAULT_REPLAY_DEPTH,
            LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS, &status,
            detail, sizeof(detail))) {
        cetta_ld_pattern_v1_free(&pattern);
        return gslt_core_refuse(
            refusal, core_refusal_for_pattern_atom_status(status),
            detail[0] ? detail : "Pattern wire decode failed");
    }
    if (!core_collect_free_names(&pattern, &names, LANGDEF_DEFAULT_REPLAY_DEPTH)) {
        free(names.items);
        cetta_ld_pattern_v1_free(&pattern);
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_RESOURCE,
            "free-names traversal exceeded depth or allocation limit");
    }
    Atom *result;
    if (names.len == 0u) {
        result = atom_expr(arena, NULL, 0u);
    } else {
        Atom **elems = arena_alloc(arena, sizeof(*elems) * names.len);
        if (!elems) {
            free(names.items);
            cetta_ld_pattern_v1_free(&pattern);
            return gslt_core_refuse(
                refusal, GSLT_CORE_REFUSAL_RESOURCE,
                "free-names result allocation failed");
        }
        for (size_t i = 0u; i < names.len; i++) {
            elems[i] = atom_string_n(
                arena,
                names.items[i]->bytes ? (const char *)names.items[i]->bytes : "",
                names.items[i]->len);
        }
        result = atom_expr(arena, elems, (CettaExprLen)names.len);
    }
    free(names.items);
    cetta_ld_pattern_v1_free(&pattern);
    return result;
}

/* ---- composition --------------------------------------------------------- */

Atom *gslt_core_compose(Atom *const *presentations, size_t presentation_count,
                        Arena *arena, GsltCoreRefusal *refusal) {
    CettaGsltCompositionV1 composition = {0};
    char digest[65] = {0};
    char detail[512] = {0};

    gslt_core_refusal_clear(refusal);
    if (!arena || (!presentations && presentation_count > 0u) ||
        presentation_count == 0u)
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            "gslt_core_compose expects at least one GSLT presentation");
    if (!cetta_gslt_composition_build_v1(
            presentations, presentation_count, &composition,
            detail, sizeof(detail)))
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            detail[0] ? detail : "GSLT composition failed");
    if (!cetta_gslt_composition_digest_v1(
            presentations, presentation_count, digest,
            detail, sizeof(detail))) {
        cetta_gslt_composition_free_v1(&composition);
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_FAILED,
            detail[0] ? detail : "GSLT composition digest failed");
    }
    Atom *fields[5] = {
        atom_string(arena, digest),
        atom_int(arena, (int64_t)composition.presentation_count),
        atom_int(arena, (int64_t)composition.operator_count),
        atom_int(arena, (int64_t)composition.equation_count),
        atom_int(arena, (int64_t)composition.rewrite_count),
    };
    cetta_gslt_composition_free_v1(&composition);
    return langdef_expr(arena, "Gslt:Composition", fields, 5u);
}

/* ---- contextual rewrite steps cursor ------------------------------------- */

GsltCoreCursor *gslt_core_rewrite_steps(
    const struct CettaLanguageDefTermV1 *language_term,
    uint32_t context_fuel, uint64_t work_limit,
    Atom *relation_rows, Atom *source_pattern_wire,
    GsltCoreRefusal *refusal) {
    CettaLanguageDefRelationEnvV1 relation_env = {0};
    CettaLdCrV1RelationProvider provider;
    CettaLdPatternV1 source_pattern;
    CettaLdPatternAtomV1Status pattern_status =
        CETTA_LD_PATTERN_ATOM_V1_BAD_ARGUMENT;
    CettaLdCrV1Status runner_status = CETTA_LD_CR_V1_BAD_ARGUMENT;
    char detail[512] = {0};
    GsltCoreCursor *cursor = NULL;

    gslt_core_refusal_clear(refusal);
    if (!language_term || work_limit == 0u || !relation_rows ||
        !source_pattern_wire) {
        (void)gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            "gslt_core_rewrite_steps expects a live LanguageDef, positive work limit, relation rows, and Pattern wire");
        return NULL;
    }
    if (!language_term->contextual_ready) {
        (void)gslt_core_refuse(
            refusal,
            core_refusal_for_cr_status(language_term->contextual_status),
            language_term->contextual_error[0]
                ? language_term->contextual_error
                : "LanguageDef is outside the contextual runner profile");
        return NULL;
    }
    if (!langdef_context_relation_env_decode(
            relation_rows, &relation_env, detail, sizeof(detail))) {
        (void)gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            detail[0] ? detail : "contextual relation provider decode failed");
        return NULL;
    }
    cetta_ld_pattern_v1_init(&source_pattern);
    if (!cetta_ld_pattern_atom_v1_decode(
            &source_pattern, source_pattern_wire, LANGDEF_DEFAULT_REPLAY_DEPTH,
            work_limit, &pattern_status, detail, sizeof(detail))) {
        language_def_relation_env_free(&relation_env);
        cetta_ld_pattern_v1_free(&source_pattern);
        (void)gslt_core_refuse(
            refusal, core_refusal_for_pattern_atom_status(pattern_status),
            detail[0] ? detail : "Pattern wire decode failed");
        return NULL;
    }
    cursor = calloc(1u, sizeof(*cursor));
    if (!cursor) {
        language_def_relation_env_free(&relation_env);
        cetta_ld_pattern_v1_free(&source_pattern);
        (void)gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_RESOURCE,
            "rewrite cursor allocation failed");
        return NULL;
    }
    cetta_ld_cr_v1_results_init(&cursor->results);
    provider.context = &relation_env;
    provider.query = langdef_context_relation_query;
    if (!cetta_ld_cr_v1_reducts(
            &language_term->contextual_program, &provider,
            context_fuel, work_limit, &source_pattern,
            &cursor->results, &runner_status, detail, sizeof(detail))) {
        cetta_ld_pattern_v1_free(&source_pattern);
        language_def_relation_env_free(&relation_env);
        gslt_core_cursor_close(cursor);
        (void)gslt_core_refuse(
            refusal, core_refusal_for_cr_status(runner_status),
            detail[0] ? detail : "contextual execution failed");
        return NULL;
    }
    cetta_ld_pattern_v1_free(&source_pattern);
    language_def_relation_env_free(&relation_env);
    if (cursor->results.len > 0u) {
        cursor->rule_names = calloc(cursor->results.len, sizeof(*cursor->rule_names));
        if (!cursor->rule_names) {
            gslt_core_cursor_close(cursor);
            (void)gslt_core_refuse(
                refusal, GSLT_CORE_REFUSAL_RESOURCE,
                "rewrite cursor rule-name table allocation failed");
            return NULL;
        }
        cursor->rule_name_len = cursor->results.len;
        for (uint32_t i = 0u; i < cursor->results.len; i++) {
            const CettaLdCrV1Trace *trace = cursor->results.items[i].trace;
            if (trace && trace->rule_index < language_term->language.rewrite_len) {
                cursor->rule_names[i] = core_dup_ld_text(
                    &language_term->language.rewrites[trace->rule_index].name);
            } else {
                cursor->rule_names[i] = calloc(1u, 1u);
            }
            if (!cursor->rule_names[i]) {
                gslt_core_cursor_close(cursor);
                (void)gslt_core_refuse(
                    refusal, GSLT_CORE_REFUSAL_RESOURCE,
                    "rewrite cursor rule-name allocation failed");
                return NULL;
            }
        }
    }
    return cursor;
}

GsltCoreCursorStatus gslt_core_cursor_next(GsltCoreCursor *cursor, Arena *arena,
                                           Atom **item_out,
                                           GsltCoreRefusal *refusal) {
    CettaLdPatternAtomV1Status status = CETTA_LD_PATTERN_ATOM_V1_BAD_ARGUMENT;
    char detail[256] = {0};

    gslt_core_refusal_clear(refusal);
    if (item_out)
        *item_out = NULL;
    if (!cursor || !arena || !item_out) {
        (void)gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            "gslt_core_cursor_next expects a live cursor and arena");
        return GSLT_CORE_CURSOR_REFUSED;
    }
    if (cursor->closed || cursor->index >= cursor->results.len)
        return GSLT_CORE_CURSOR_DONE;
    uint32_t i = cursor->index;
    Atom *term = cetta_ld_pattern_atom_v1_encode(
        arena, &cursor->results.items[i].term, LANGDEF_DEFAULT_REPLAY_DEPTH,
        LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS, &status, detail, sizeof(detail));
    if (!term) {
        (void)gslt_core_refuse(
            refusal, core_refusal_for_pattern_atom_status(status),
            detail[0] ? detail : "rewrite outcome Pattern encoding failed");
        return GSLT_CORE_CURSOR_REFUSED;
    }
    const char *rule_name = (i < cursor->rule_name_len && cursor->rule_names[i])
        ? cursor->rule_names[i] : "";
    Atom *fields[2] = {term, atom_string(arena, rule_name)};
    *item_out = langdef_expr(arena, "Gslt:RewriteOutcome", fields, 2u);
    cursor->index++;
    return GSLT_CORE_CURSOR_ITEM;
}

bool gslt_core_cursor_fuel_exhausted(const GsltCoreCursor *cursor) {
    return cursor && !cursor->closed && cursor->results.context_fuel_exhausted;
}

void gslt_core_cursor_close(GsltCoreCursor *cursor) {
    if (!cursor)
        return;
    if (!cursor->closed) {
        cetta_ld_cr_v1_results_free(&cursor->results);
        if (cursor->rule_names) {
            for (uint32_t i = 0u; i < cursor->rule_name_len; i++)
                free(cursor->rule_names[i]);
            free(cursor->rule_names);
        }
        cursor->rule_names = NULL;
        cursor->rule_name_len = 0u;
        cursor->closed = true;
    }
    free(cursor);
}

/* ---- gslt -> tcalc ------------------------------------------------------- */

Atom *gslt_core_render_tcalc(Atom *const *presentations,
                             size_t presentation_count,
                             const char *const *entry_modes,
                             size_t entry_mode_count,
                             Arena *arena, GsltCoreRefusal *refusal) {
    uint8_t *program = NULL;
    size_t program_len = 0u;
    size_t rule_count = 0u;
    char source_digest[65] = {0};
    char detail[512] = {0};

    gslt_core_refusal_clear(refusal);
    if (!arena || (!presentations && presentation_count > 0u) ||
        presentation_count == 0u ||
        (!entry_modes && entry_mode_count > 0u) ||
        entry_mode_count == 0u)
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            "gslt_core_render_tcalc expects at least one presentation and one closed entry mode");
    if (!cetta_gslt_petta_direct_closed_v1(
            presentations, presentation_count,
            CETTA_GSLT_DIRECT_TARGET_TCALC_V1,
            entry_modes, entry_mode_count,
            &program, &program_len, &rule_count, source_digest,
            detail, sizeof(detail)))
        return gslt_core_refuse(
            refusal, GSLT_CORE_REFUSAL_REQUEST,
            detail[0] ? detail : "gslt->tcalc compilation failed");
    Atom *fields[3] = {
        atom_string(arena, source_digest),
        atom_int(arena, (int64_t)rule_count),
        atom_string_n(arena, program ? (const char *)program : "", program_len),
    };
    free(program);
    return langdef_expr(arena, "Gslt:TcalcProgram", fields, 3u);
}

#endif
