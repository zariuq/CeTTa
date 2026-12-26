#include "parser_token_runtime_v1.h"

#include "deterministic_equation_plan_v1.h"
#include "finite_horn_ground_term_v1.h"
#include "regular_span_nfa_v1.h"
#include "native_sha256.h"
#include "regular_token_compiler_v1.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "bnfc_layout_v1.h"

extern const uint8_t cetta_regular_token_compiler_v1_source[];
extern const size_t cetta_regular_token_compiler_v1_source_len;

typedef enum {
    TOKEN_RULE_REGULAR, TOKEN_RULE_KEYWORD, TOKEN_RULE_TRIVIA,
    TOKEN_RULE_LINE_COMMENT, TOKEN_RULE_BLOCK_COMMENT
} TokenRuleKind;

typedef struct {
    Atom *tag;
    Atom *regex;
    Atom *value_kind;
    TokenRuleKind kind;
    uint32_t terminal_id;
    uint32_t priority;
    uint32_t *comment_suffix;
    uint32_t comment_suffix_len;
    bool soft; /* a keyword that is a name where the grammar cannot take it */
} TokenRule;

typedef struct {
    Arena arena;
    const CettaLdParserPackV1 *compiled;
    const CettaParserTokenProfileV1 *profile;
    char binding[65];
    char authority_binding[65];
    CettaBnfcLexicalPolicyV1 policy_kind;
    TokenRule *rules;
    uint32_t rule_len;
    uint32_t rule_capacity;
    uint32_t *tag_rules;
    RSNFAV1Plan nfa;
    RSDFAV1Program program;
    CettaLpNativeGrammar grammar;
    PPNativeV1PreparedStartFamily prepared;
    const CettaLpNativeGllPrepared *gll;
    const CettaLpNativeGlrPrepared *glr;
    uint32_t start_state_id;
    uint32_t trivia_terminal;
    uint32_t eof_terminal;
    /* BNFC layout, from the profile's layout declarations: resolved on the
       text before the scan (native/bnfc_layout_v1.h) */
    bool has_layout;
    bool has_soft;
    bool layout_toplevel;
    int32_t layout_open, layout_sep, layout_close;
    uint8_t *layout_kind; /* per terminal id: 1 opens a block, 2 closes one */
    uint32_t layout_kind_len;
} TokenRuntime;

static bool token_error(char *error, size_t size, const char *format, ...) {
    if (error && size) {
        va_list args;
        va_start(args, format);
        (void)vsnprintf(error, size, format, args);
        va_end(args);
    }
    return false;
}

static bool form(const Atom *a, const char *name, uint32_t arity) {
    return a && a->kind == ATOM_EXPR && a->expr.len == arity + 1u &&
        atom_is_symbol(a->expr.elems[0], name);
}

static Atom *unary(Arena *a, const char *name, Atom *arg) {
    return atom_expr2(a, atom_symbol(a, name), arg);
}

static Atom *regex_char(Arena *arena, uint32_t scalar) {
    return unary(arena, "rx-char", unary(arena, "cp", atom_int(arena, scalar)));
}

static Atom *regex_sequence(Arena *arena, const uint32_t *scalars, uint32_t len) {
    Atom *result = atom_symbol(arena, "rx-eps");
    for (uint32_t i = len; i > 0u; --i)
        result = atom_expr3(arena, atom_symbol(arena, "rx-seq"),
            regex_char(arena, scalars[i - 1u]), result);
    return result;
}

static Atom *literal_regex(TokenRuntime *runtime, const uint32_t *scalars, uint32_t len) {
    if (runtime->policy_kind != CETTA_BNFC_C_FLEX_2_9_6_3_V1)
        return regex_sequence(&runtime->arena, scalars, len);
    if (len > UINT32_MAX / 4u) return NULL;
    uint32_t *bytes = arena_alloc(&runtime->arena, ((size_t)len * 4u + 1u) * sizeof(*bytes));
    if (!bytes) return NULL;
    uint32_t n = 0u;
    for (uint32_t i = 0u; i < len; ++i) {
        uint32_t cp = scalars[i];
        if (cp < 0x80u) bytes[n++] = cp;
        else if (cp < 0x800u) { bytes[n++] = 0xc0u | (cp >> 6u); bytes[n++] = 0x80u | (cp & 63u); }
        else if (cp < 0x10000u) {
            bytes[n++] = 0xe0u | (cp >> 12u); bytes[n++] = 0x80u | ((cp >> 6u) & 63u);
            bytes[n++] = 0x80u | (cp & 63u);
        } else {
            bytes[n++] = 0xf0u | (cp >> 18u); bytes[n++] = 0x80u | ((cp >> 12u) & 63u);
            bytes[n++] = 0x80u | ((cp >> 6u) & 63u); bytes[n++] = 0x80u | (cp & 63u);
        }
    }
    return regex_sequence(&runtime->arena, bytes, n);
}

static bool scalar_text(Arena *arena, const Atom *text,
                         uint32_t **out, uint32_t *length) {
    const Atom *cursor = text;
    uint32_t len = 0u;
    if (text && text->kind == ATOM_GROUNDED && text->ground.gkind == GV_STRING) {
        CettaLpNativeUtf8ScalarBuffer buffer;
        cetta_lp_native_utf8_scalar_buffer_init(&buffer);
        if (!cetta_lp_native_utf8_scalar_buffer_decode(&buffer,
                (const uint8_t *)text->ground.sval, strlen(text->ground.sval), NULL, 0u))
            return false;
        len = buffer.view.scalar_len;
        *out = arena_alloc(arena, ((size_t)len + 1u) * sizeof(**out));
        if (*out && len) memcpy(*out, buffer.view.codepoints, (size_t)len * sizeof(**out));
        *length = len;
        cetta_lp_native_utf8_scalar_buffer_free(&buffer);
        return *out != NULL;
    }
    while (form(cursor, "bnf-v1:text-cons", 2u)) {
        Atom *cp = cursor->expr.elems[1];
        if (!cp || cp->kind != ATOM_GROUNDED || cp->ground.gkind != GV_INT ||
            cp->ground.ival < 0 || cp->ground.ival > 0x10ffff ||
            (cp->ground.ival >= 0xd800 && cp->ground.ival <= 0xdfff) || len == UINT32_MAX)
            return false;
        ++len;
        cursor = cursor->expr.elems[2];
    }
    if (!form(cursor, "bnf-v1:text-nil", 0u)) return false;
    *out = arena_alloc(arena, ((size_t)len + 1u) * sizeof(**out));
    if (!*out) return false;
    cursor = text;
    for (uint32_t i = 0u; i < len; ++i, cursor = cursor->expr.elems[2])
        (*out)[i] = (uint32_t)cursor->expr.elems[1]->ground.ival;
    *length = len;
    return true;
}

static Atom *text_value(Arena *arena, const uint32_t *scalars, uint32_t len) {
    Atom *nil[] = {atom_symbol(arena, "bnf-v1:text-nil")};
    Atom *result = atom_expr(arena, nil, 1u);
    for (uint32_t i = len; i > 0u; --i)
        result = atom_expr3(arena, atom_symbol(arena, "bnf-v1:text-cons"),
            atom_int(arena, scalars[i - 1u]), result);
    return result;
}

static bool terminal_for(TokenRuntime *runtime, const Atom *tag, uint32_t *out) {
    const PPNativeV1ForestExtension *extension = &runtime->compiled->token_bindings.extension;
    for (uint32_t i = 0u; i < extension->terminal_len; ++i) {
        Atom *identity = extension->terminals[i].identity;
        if (form(identity, "pp-span-terminal", 1u) && atom_eq(identity->expr.elems[1], (Atom *)tag)) {
            *out = extension->terminals[i].terminal_id;
            return true;
        }
    }
    return false;
}

/* The terminal of the grammar's literal WORD (a string), when it has one. */
static bool keyword_terminal(TokenRuntime *runtime, const Atom *word, uint32_t *out) {
    const PPNativeV1ForestExtension *extension = &runtime->compiled->token_bindings.extension;
    uint32_t *want, want_len;
    if (!scalar_text(&runtime->arena, word, &want, &want_len) || !want_len) return false;
    for (uint32_t i = 0u; i < extension->terminal_len; ++i) {
        Atom *identity = extension->terminals[i].identity;
        Atom *tag = form(identity, "pp-span-terminal", 1u) ? identity->expr.elems[1] : NULL;
        uint32_t *have, have_len;
        if (!form(tag, "pp-keyword", 1u) ||
            !scalar_text(&runtime->arena, tag->expr.elems[1], &have, &have_len))
            continue;
        if (have_len == want_len && !memcmp(have, want, (size_t)want_len * sizeof(*want))) {
            *out = extension->terminals[i].terminal_id;
            return true;
        }
    }
    return false;
}

static bool layout_mark(TokenRuntime *runtime, uint32_t terminal, uint8_t kind) {
    if (terminal >= runtime->layout_kind_len) {
        uint32_t len = terminal + 1u;
        uint8_t *k = realloc(runtime->layout_kind, len);
        if (!k) return false;
        memset(k + runtime->layout_kind_len, 0, len - runtime->layout_kind_len);
        runtime->layout_kind = k;
        runtime->layout_kind_len = len;
    }
    runtime->layout_kind[terminal] = kind;
    return true;
}

static bool add_rule(TokenRuntime *runtime, Atom *tag, Atom *regex,
                      Atom *kind, TokenRuleKind rule_kind, uint32_t terminal,
                      uint32_t priority, char *error, size_t error_size) {
    if (runtime->rule_len == runtime->rule_capacity) {
        uint32_t cap = runtime->rule_capacity ? runtime->rule_capacity * 2u : 16u;
        if (cap < runtime->rule_capacity || cap > UINT32_MAX / sizeof(TokenRule))
            return token_error(error, error_size, "token rule capacity exceeded");
        TokenRule *rules = realloc(runtime->rules, (size_t)cap * sizeof(*rules));
        if (!rules) return token_error(error, error_size, "token rule allocation failed");
        runtime->rules = rules;
        runtime->rule_capacity = cap;
    }
    for (uint32_t i = 0u; i < runtime->rule_len; ++i)
        if (atom_eq(runtime->rules[i].tag, tag))
            return token_error(error, error_size, "duplicate lexical rule identity");
    runtime->rules[runtime->rule_len++] = (TokenRule){
        .tag = tag, .regex = regex, .value_kind = kind, .kind = rule_kind,
        .terminal_id = terminal, .priority = priority,
    };
    return true;
}

static uint32_t builtin_rank(Atom *kind) {
    if (form(kind, "TokenPositionV1", 1u)) kind = kind->expr.elems[1];
    if (atom_is_symbol(kind, "TokenStringV1")) return 0u;
    if (atom_is_symbol(kind, "TokenCharV1")) return 1u;
    if (atom_is_symbol(kind, "TokenDoubleV1")) return 2u;
    if (atom_is_symbol(kind, "TokenIntegerV1")) return 3u;
    if (atom_is_symbol(kind, "TokenIdentV1")) return 4u;
    return UINT32_MAX;
}

static bool token_text_is(const Atom *text, const char *expected) {
    return text && text->kind == ATOM_GROUNDED && text->ground.gkind == GV_STRING &&
        !strcmp(text->ground.sval, expected);
}

/* What the profile says of single words of the grammar: which ones begin and
 * end a layout block, and which may be names. */
static bool runtime_words(TokenRuntime *runtime, char *error, size_t error_size) {
    Arena *arena = &runtime->arena;
    for (Atom *p = runtime->profile->comments; form(p, "LCons", 2u); p = p->expr.elems[2]) {
        Atom *row = p->expr.elems[1];
        if (form(row, "ParserLayoutToplevelV1", 2u)) {
            runtime->has_layout = true;
            runtime->layout_toplevel = true;
            continue;
        }
        if (form(row, "ParserSoftKeywordV1", 4u)) {
            /* one keyword or all of them; the recognizer decides
               (CettaLpNativeUtf8Lattice) */
            bool all = token_text_is(row->expr.elems[2], "all");
            uint32_t terminal = 0u;
            if (!all && !token_text_is(row->expr.elems[2], "parser"))
                /* this soft keyword is decided over a whole logical line */
                return token_error(error, error_size,
                    "the run-time token route does not decide soft keywords by their line; "
                    "a presentation compiled at build time does");
            if (!all && !keyword_terminal(runtime, row->expr.elems[1], &terminal))
                return token_error(error, error_size, "a soft keyword is no terminal of the grammar");
            for (uint32_t i = 0u; i < runtime->rule_len; ++i)
                if (runtime->rules[i].kind == TOKEN_RULE_KEYWORD && (all || runtime->rules[i].terminal_id == terminal))
                    runtime->rules[i].soft = true;
            runtime->has_soft = true;
            continue;
        }
        if (form(row, "ParserInterpolationV1", 7u) || form(row, "ParserInterpolationOptionV1", 3u))
            /* interpolated strings need a lexer with a stack of regions */
            return token_error(error, error_size,
                "the run-time token route does not read interpolated strings; "
                "a presentation compiled at build time reads them");
        if (form(row, "ParserLayoutIndentV1", 4u) || form(row, "ParserLayoutBracketV1", 3u) ||
            form(row, "ParserLayoutContinueV1", 2u))
            /* this route resolves layout by rewriting the text, and the
               offside rule's tokens have no text */
            return token_error(error, error_size,
                "the run-time token route does not resolve the offside rule (layout indent); "
                "a presentation compiled at build time reads it");
        if (form(row, "ParserLayoutV1", 2u) || form(row, "ParserLayoutStopV1", 2u)) {
            /* each word is a literal terminal of the grammar */
            uint8_t kind = form(row, "ParserLayoutV1", 2u) ? 1u : 2u;
            runtime->has_layout = true;
            for (Atom *w = row->expr.elems[1]; form(w, "LCons", 2u); w = w->expr.elems[2]) {
                uint32_t terminal;
                if (!keyword_terminal(runtime, w->expr.elems[1], &terminal))
                    return token_error(error, error_size, "a layout word is no terminal of the grammar");
                if (!layout_mark(runtime, terminal, kind))
                    return token_error(error, error_size, "layout table allocation failed");
            }
            continue;
        }
    }
    if (runtime->has_layout) {
        /* BNFC's block terminals */
        uint32_t t;
        runtime->layout_open = runtime->layout_sep = runtime->layout_close = -1;
        if (keyword_terminal(runtime, atom_string(arena, "{"), &t)) runtime->layout_open = (int32_t)t;
        if (keyword_terminal(runtime, atom_string(arena, ";"), &t)) runtime->layout_sep = (int32_t)t;
        if (keyword_terminal(runtime, atom_string(arena, "}"), &t)) runtime->layout_close = (int32_t)t;
        if (runtime->layout_open < 0 || runtime->layout_close < 0 ||
            (runtime->layout_toplevel && runtime->layout_sep < 0))
            return token_error(error, error_size,
                "a grammar with layout declarations needs the terminals \"{\" and \"}\" (and \";\" for layout toplevel)");
        if (!layout_mark(runtime, (uint32_t)runtime->layout_open, 0u) ||
            !layout_mark(runtime, (uint32_t)runtime->layout_close, 0u) ||
            (runtime->layout_sep >= 0 && !layout_mark(runtime, (uint32_t)runtime->layout_sep, 0u)))
            return token_error(error, error_size, "layout table allocation failed");
    }
    return true;
}

static bool runtime_rules(TokenRuntime *runtime, char *error, size_t error_size) {
    Arena *arena = &runtime->arena;
    const CettaParserTokenProfileV1 *profile = runtime->profile;
    const PPNativeV1ForestExtension *extension = &runtime->compiled->token_bindings.extension;
    if (!terminal_for(runtime, atom_symbol(arena, "pp-trivia"), &runtime->trivia_terminal))
        return token_error(error, error_size, "token grammar has no trivia binding");
    runtime->eof_terminal = UINT32_MAX;
    for (uint32_t i = 0u; i < runtime->compiled->pack.terminal_len; ++i) {
        if (runtime->compiled->pack.terminals[i].kind == PPABI_V1_TERMINAL_EOF)
            runtime->eof_terminal = i;
    }
    if (runtime->eof_terminal == UINT32_MAX)
        return token_error(error, error_size, "token grammar has no source EOF boundary");
    for (uint32_t i = 0u; i < extension->terminal_len; ++i) {
        Atom *identity = extension->terminals[i].identity;
        Atom *tag = form(identity, "pp-span-terminal", 1u) ? identity->expr.elems[1] : NULL;
        if (form(tag, "pp-keyword", 1u)) {
            uint32_t *points, len;
            if (!scalar_text(arena, tag->expr.elems[1], &points, &len) || !len ||
                !add_rule(runtime, atom_deep_copy(arena, tag), literal_regex(runtime, points, len),
                    atom_symbol(arena, "TokenTextV1"), TOKEN_RULE_KEYWORD,
                    extension->terminals[i].terminal_id,
                    runtime->policy_kind == CETTA_BNFC_DOCUMENTED_V1 ? 0x40000000u : 0u,
                    error, error_size)) return false;
        }
    }
    uint32_t declaration_index = 0u;
    for (Atom *p = profile->declarations; form(p, "LCons", 2u);
         p = p->expr.elems[2], ++declaration_index) {
        Atom *row = p->expr.elems[1];
        bool trivia = form(row, "RegularTriviaDeclV1", 3u);
        Atom *tag = row->expr.elems[trivia ? 1u : 2u];
        Atom *kind = trivia ? atom_symbol(arena, "TokenTextV1") : row->expr.elems[4];
        Atom *regex = row->expr.elems[trivia ? 2u : 3u];
        uint32_t terminal = runtime->trivia_terminal, rank = builtin_rank(kind);
        if (!trivia && !terminal_for(runtime, tag, &terminal))
            return token_error(error, error_size, "declared token has no grammar binding");
        uint32_t priority = trivia ?
            (runtime->policy_kind == CETTA_BNFC_DOCUMENTED_V1 ? 0x30000000u : 0xe0000000u) + declaration_index
            : rank == UINT32_MAX ? 0x60000000u + declaration_index : 0xc0000000u + rank;
        if (profile->policy_kind == CETTA_BNFC_C_FLEX_2_9_6_3_V1 && rank <= 1u)
            regex = regex_char(arena, rank == 0u ? '"' : '\'');
        if (!add_rule(runtime, atom_deep_copy(arena, tag), atom_deep_copy(arena, regex),
                atom_deep_copy(arena, kind), trivia ? TOKEN_RULE_TRIVIA : TOKEN_RULE_REGULAR,
                terminal, priority, error, error_size)) return false;
    }
    uint32_t comment_index = 0u;
    for (Atom *p = profile->comments; form(p, "LCons", 2u); p = p->expr.elems[2], ++comment_index) {
        Atom *row = p->expr.elems[1];
        bool block = form(row, "ParserBlockCommentV1", 3u);
        if (!block && !form(row, "ParserLineCommentV1", 2u)) continue; /* see runtime_words */
        uint32_t *points, len;
        if (!scalar_text(arena, row->expr.elems[1], &points, &len) || !len)
            return token_error(error, error_size, "invalid comment opener");
        Atom *tag = atom_expr3(arena, atom_symbol(arena, "parser-comment"),
            atom_int(arena, comment_index), atom_deep_copy(arena, row->expr.elems[block ? 3u : 2u]));
        if (!add_rule(runtime, tag, literal_regex(runtime, points, len),
                atom_symbol(arena, "TokenTextV1"), block ? TOKEN_RULE_BLOCK_COMMENT : TOKEN_RULE_LINE_COMMENT,
                runtime->trivia_terminal,
                (runtime->policy_kind == CETTA_BNFC_DOCUMENTED_V1 ? 0u : 0x20000000u) +
                    (block ? 0x10000000u : 0u) + comment_index,
                error, error_size)) return false;
        if (block && (!scalar_text(arena, row->expr.elems[2],
                &runtime->rules[runtime->rule_len - 1u].comment_suffix,
                &runtime->rules[runtime->rule_len - 1u].comment_suffix_len) ||
                !runtime->rules[runtime->rule_len - 1u].comment_suffix_len))
            return token_error(error, error_size, "invalid comment closer");
    }
    if (!runtime_words(runtime, error, error_size)) return false;
    if (!runtime->rule_len && !add_rule(runtime, atom_symbol(arena, "pp-trivia"),
            atom_symbol(arena, "rx-empty"), atom_symbol(arena, "TokenTextV1"),
            TOKEN_RULE_TRIVIA, runtime->trivia_terminal, UINT32_MAX, error, error_size)) return false;
    return true;
}

static bool runtime_automaton(TokenRuntime *runtime, uint32_t work_limit,
                               char *error, size_t error_size) {
    CettaRegularTokenCompilerV1 *compiler = NULL;
    Atom **answers = NULL;
    size_t answer_len = 0u, capacity = 0u;
    RSDFAV1Plan dfa;
    RSDFAV1BuildOutcome build;
    bool ok = false;
    rsdfa_v1_plan_init(&dfa);
    if (!cetta_regular_token_compiler_v1_load(&runtime->compiled->pack, work_limit,
            &compiler, error, error_size)) goto done;
    for (uint32_t i = 0u; i < runtime->rule_len; ++i) {
        Atom *result = NULL;
        if (!cetta_regular_token_compiler_v1_answers(compiler, &runtime->arena,
                runtime->rules[i].tag, runtime->rules[i].regex, &result, error, error_size)) goto done;
        Atom *cursor = result;
        while (form(cursor, "LCons", 2u)) {
            if (answer_len == capacity) {
                size_t cap = capacity ? capacity * 2u : 128u;
                if (cap > work_limit || cap > SIZE_MAX / sizeof(*answers)) cap = work_limit;
                if (cap <= capacity) { token_error(error, error_size, "lexical compilation work limit"); goto done; }
                Atom **items = realloc(answers, cap * sizeof(*answers));
                if (!items) { token_error(error, error_size, "lexical answer allocation failed"); goto done; }
                answers = items;
                capacity = cap;
            }
            answers[answer_len++] = cursor->expr.elems[1];
            cursor = cursor->expr.elems[2];
        }
        if (!atom_is_symbol(cursor, "LNil")) { token_error(error, error_size, "malformed authored lexical output"); goto done; }
    }
    if (!rsnfa_v1_plan_load(&runtime->compiled->pack, answers, answer_len,
            &runtime->nfa, error, error_size) ||
        !rsdfa_v1_plan_build(&runtime->nfa.nfa, work_limit, work_limit,
            &dfa, &build, error, error_size) || build != RSDFA_V1_BUILD_COMPLETED ||
        !rsdfa_v1_plan_export_program(&dfa, &runtime->program, error, error_size)) goto done;
    runtime->tag_rules = calloc(runtime->program.tag_len, sizeof(*runtime->tag_rules));
    if (!runtime->tag_rules) { token_error(error, error_size, "lexical tag map allocation failed"); goto done; }
    for (uint32_t t = 0u; t < runtime->program.tag_len; ++t) {
        RSDFAV1TagLanguage language;
        rsdfa_v1_tag_language_init(&language);
        bool valid = rsdfa_v1_plan_tag_language(&dfa, t, &language, error, error_size);
        bool nullable = language.accepts_empty || language.accepts_eof_empty;
        rsdfa_v1_tag_language_free(&language);
        if (!valid || nullable) { token_error(error, error_size, "a lexer rule accepts empty input"); goto done; }
        uint32_t found = UINT32_MAX;
        for (uint32_t i = 0u; i < runtime->rule_len; ++i)
            if (atom_eq(runtime->nfa.tags[t], runtime->rules[i].tag)) found = i;
        if (found == UINT32_MAX) { token_error(error, error_size, "lexical tag authority is incomplete"); goto done; }
        runtime->tag_rules[t] = found;
    }
    ok = true;
done:
    cetta_regular_token_compiler_v1_free(compiler);
    rsdfa_v1_plan_free(&dfa);
    free(answers);
    return ok;
}

void cetta_parser_token_runtime_v1_init(CettaParserTokenRuntimeV1 *runtime) {
    if (runtime) runtime->implementation = NULL;
}

void cetta_parser_token_runtime_v1_free(CettaParserTokenRuntimeV1 *runtime) {
    TokenRuntime *owned = runtime ? runtime->implementation : NULL;
    if (!owned) return;
    ppnative_v1_prepared_start_family_free(&owned->prepared);
    cetta_lp_native_grammar_free(&owned->grammar);
    rsdfa_v1_program_free(&owned->program);
    rsnfa_v1_plan_free(&owned->nfa);
    free(owned->rules);
    free(owned->tag_rules);
    free(owned->layout_kind);
    arena_free(&owned->arena);
    free(owned);
    runtime->implementation = NULL;
}

bool cetta_parser_token_runtime_v1_prepare(
    CettaParserTokenRuntimeV1 *out, const CettaLdParserPackV1 *compiled,
    const CettaParserTokenProfileV1 *profile, uint32_t work_limit,
    char *error, size_t error_size) {
    CettaParserTokenRuntimeV1 candidate = {0};
    if (!out || !compiled || !compiled->tokenized || !profile || !work_limit)
        return token_error(error, error_size, "invalid token runtime authorities");
    TokenRuntime *runtime = calloc(1u, sizeof(*runtime));
    if (!runtime) return token_error(error, error_size, "token runtime allocation failed");
    candidate.implementation = runtime;
    arena_init(&runtime->arena);
    runtime->arena.hashcons = NULL;
    rsnfa_v1_plan_init(&runtime->nfa);
    rsdfa_v1_program_init(&runtime->program);
    cetta_lp_native_grammar_init(&runtime->grammar);
    ppnative_v1_prepared_start_family_init(&runtime->prepared);
    runtime->compiled = compiled;
    runtime->profile = profile;
    runtime->policy_kind = profile->policy_kind;
    memcpy(runtime->authority_binding, compiled->binding_sha256, sizeof(runtime->authority_binding));
    CettaNativeSha256 sha;
    cetta_native_sha256_init(&sha);
    cetta_native_sha256_update(&sha, (const uint8_t *)"ParserTokenRuntimeV1", 20u);
    cetta_native_sha256_update(&sha, (const uint8_t *)compiled->binding_sha256, 64u);
    cetta_native_sha256_update(&sha, cetta_regular_token_compiler_v1_source,
        cetta_regular_token_compiler_v1_source_len);
    cetta_native_sha256_finish_hex(&sha, runtime->binding);
    int32_t start = ppnative_v1_state_find_extended(&compiled->pack,
        &compiled->token_bindings.extension, compiled->start_state);
    if (start < 0 || !runtime_rules(runtime, error, error_size) ||
        !runtime_automaton(runtime, work_limit, error, error_size) ||
        !ppnative_v1_grammar_build(&compiled->pack, &runtime->grammar) ||
        !ppnative_v1_grammar_extend(&compiled->pack, &compiled->token_bindings.extension,
            &runtime->grammar, error, error_size)) goto fail;
    runtime->start_state_id = (uint32_t)start;
    if (!ppnative_v1_prepared_start_family_prepare(&runtime->prepared,
            &runtime->grammar, runtime->binding, &runtime->start_state_id, 1u,
            error, error_size)) goto fail;
    if (!ppnative_v1_prepared_start_family_lookup(&runtime->prepared,
            runtime->binding, runtime->start_state_id, &runtime->gll,
            &runtime->glr, error, error_size)) goto fail;
    cetta_parser_token_runtime_v1_free(out);
    *out = candidate;
    return true;
fail:
    cetta_parser_token_runtime_v1_free(&candidate);
    return false;
}

static Atom *stored_form(Arena *arena, const char *name, Atom **fields, uint32_t len) {
    Atom **items = arena_alloc(arena, ((size_t)len + 1u) * sizeof(*items));
    if (!items) return NULL;
    items[0] = atom_symbol(arena, name);
    if (len) memcpy(items + 1u, fields, (size_t)len * sizeof(*items));
    return atom_expr(arena, items, (size_t)len + 1u);
}

static bool stored_uint(Atom *value, uint32_t *out) {
    if (!value || value->kind != ATOM_GROUNDED || value->ground.gkind != GV_INT ||
        value->ground.ival < 0 || (uint64_t)value->ground.ival > UINT32_MAX) return false;
    *out = (uint32_t)value->ground.ival;
    return true;
}

static bool stored_digest(Atom *value, char out[65]) {
    if (!value || value->kind != ATOM_GROUNDED || value->ground.gkind != GV_STRING ||
        strlen(value->ground.sval) != 64u) return false;
    for (uint32_t i = 0u; i < 64u; ++i) {
        char c = value->ground.sval[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) return false;
    }
    memcpy(out, value->ground.sval, 65u);
    return true;
}

static bool stored_vector(Atom *value, const char *name, uint32_t *len) {
    if (!value || value->kind != ATOM_EXPR || !value->expr.len ||
        value->expr.len - 1u > UINT32_MAX || !atom_is_symbol(value->expr.elems[0], name)) return false;
    *len = (uint32_t)(value->expr.len - 1u);
    return true;
}

bool cetta_parser_token_runtime_v1_export_program(
    const CettaParserTokenRuntimeV1 *runtime_value, PPTableSnapshotV1 *out,
    Arena *arena, Atom **metadata, char *error, size_t error_size) {
    const TokenRuntime *runtime = runtime_value ? runtime_value->implementation : NULL;
    PPTableSnapshotV1 candidate;
    pp_table_snapshot_v1_init(&candidate);
    if (metadata) *metadata = NULL;
    if (!runtime || !out || !arena || !metadata) {
        token_error(error, error_size, "missing immutable token program");
        goto failed;
    }
    candidate.kernel = PP_TABLE_SNAPSHOT_V1_KERNEL_GENERAL;
    strcpy(candidate.profile, "parserpack-token");
    memcpy(candidate.syntax_digest, runtime->compiled->pack.source_digest, 65u);
    memcpy(candidate.artifact_digest, runtime->compiled->pack.pack_digest, 65u);
    if (!rsdfa_v1_program_copy(&candidate.dfa, &runtime->program, error, error_size) ||
        !cetta_lp_native_gll_prepared_export_program(runtime->gll, &candidate.gll, error, error_size) ||
        !cetta_lp_native_glr_prepared_export_program(runtime->glr, &candidate.slr, error, error_size))
        goto failed;
    Atom **rows = arena_alloc(arena, ((size_t)runtime->rule_len + 1u) * sizeof(*rows));
    if (!rows) goto failed;
    for (uint32_t i = 0u; i < runtime->rule_len; ++i) {
        const TokenRule *rule = &runtime->rules[i];
        Atom **points = arena_alloc(arena, ((size_t)rule->comment_suffix_len + 1u) * sizeof(*points));
        if (!points) goto failed;
        for (uint32_t j = 0u; j < rule->comment_suffix_len; ++j)
            points[j] = atom_int(arena, rule->comment_suffix[j]);
        Atom *suffix = stored_form(arena, "ParserLexerSuffixV1", points, rule->comment_suffix_len);
        Atom *fields[] = {rule->tag, atom_int(arena, rule->kind), rule->value_kind,
            atom_int(arena, rule->terminal_id), atom_int(arena, rule->priority), suffix};
        rows[i] = stored_form(arena, "ParserLexerRuleV1", fields, 6u);
    }
    Atom *rules = stored_form(arena, "ParserLexerRulesV1", rows, runtime->rule_len);
    Atom **tags = arena_alloc(arena, ((size_t)runtime->program.tag_len + 1u) * sizeof(*tags));
    if (!tags) goto failed;
    for (uint32_t i = 0u; i < runtime->program.tag_len; ++i)
        tags[i] = atom_int(arena, runtime->tag_rules[i]);
    Atom *fields[] = {atom_int(arena, runtime->policy_kind), atom_int(arena, runtime->start_state_id),
        atom_int(arena, runtime->trivia_terminal), atom_int(arena, runtime->eof_terminal),
        atom_string(arena, runtime->binding), atom_string(arena, runtime->authority_binding),
        rules, stored_form(arena, "ParserLexerTagsV1", tags, runtime->program.tag_len)};
    Atom *stored = stored_form(arena, "ParserLexerStoredV1", fields, 8u);
    if (!stored || !(*metadata = atom_deep_copy(arena, stored))) goto failed;
    pp_table_snapshot_v1_free(out);
    *out = candidate;
    return true;
failed:
    pp_table_snapshot_v1_free(&candidate);
    if (error && error_size && !error[0]) token_error(error, error_size, "token program export allocation failed");
    return false;
}

bool cetta_parser_token_runtime_v1_import_program(
    CettaParserTokenRuntimeV1 *out, const CettaLdParserPackV1 *compiled,
    const CettaParserTokenProfileV1 *profile, const PPTableSnapshotV1 *snapshot,
    Atom *metadata, char *error, size_t error_size) {
    CettaParserTokenRuntimeV1 candidate = {0};
    if (!out || !compiled || !compiled->tokenized || !profile || !snapshot ||
        snapshot->kernel != PP_TABLE_SNAPSHOT_V1_KERNEL_GENERAL ||
        !form(metadata, "ParserLexerStoredV1", 8u))
        return token_error(error, error_size, "missing stored token program");
    TokenRuntime *runtime = calloc(1u, sizeof(*runtime));
    if (!runtime) return token_error(error, error_size, "token program import allocation failed");
    candidate.implementation = runtime;
    arena_init(&runtime->arena);
    runtime->arena.hashcons = NULL;
    runtime->compiled = compiled;
    runtime->profile = profile;
    metadata = atom_deep_copy(&runtime->arena, metadata);
    uint32_t policy, rules_len, tags_len;
    Atom *rules = metadata ? metadata->expr.elems[7] : NULL;
    Atom *tags = metadata ? metadata->expr.elems[8] : NULL;
    if (!metadata || !stored_uint(metadata->expr.elems[1], &policy) ||
        policy > CETTA_BNFC_C_FLEX_2_9_6_3_V1 || policy != (uint32_t)profile->policy_kind ||
        !stored_uint(metadata->expr.elems[2], &runtime->start_state_id) ||
        runtime->start_state_id != snapshot->gll.start_nonterminal ||
        !stored_uint(metadata->expr.elems[3], &runtime->trivia_terminal) ||
        !stored_uint(metadata->expr.elems[4], &runtime->eof_terminal) ||
        !stored_digest(metadata->expr.elems[5], runtime->binding) ||
        !stored_digest(metadata->expr.elems[6], runtime->authority_binding) ||
        !stored_vector(rules, "ParserLexerRulesV1", &rules_len) || !rules_len ||
        !stored_vector(tags, "ParserLexerTagsV1", &tags_len) || tags_len != snapshot->dfa.tag_len)
        goto failed;
    uint64_t terminal_count = (uint64_t)compiled->pack.terminal_len + compiled->token_bindings.extension.terminal_len;
    if (runtime->eof_terminal >= compiled->pack.terminal_len ||
        runtime->trivia_terminal >= terminal_count) goto failed;
    runtime->policy_kind = (CettaBnfcLexicalPolicyV1)policy;
    runtime->rules = calloc(rules_len, sizeof(*runtime->rules));
    runtime->tag_rules = calloc(tags_len ? tags_len : 1u, sizeof(*runtime->tag_rules));
    if (!runtime->rules || !runtime->tag_rules) goto failed;
    runtime->rule_len = runtime->rule_capacity = rules_len;
    for (uint32_t i = 0u; i < rules_len; ++i) {
        Atom *row = rules->expr.elems[i + 1u];
        uint32_t kind, len;
        TokenRule *rule = &runtime->rules[i];
        if (!form(row, "ParserLexerRuleV1", 6u) ||
            !stored_uint(row->expr.elems[2], &kind) || kind > TOKEN_RULE_BLOCK_COMMENT ||
            !stored_uint(row->expr.elems[4], &rule->terminal_id) || rule->terminal_id >= terminal_count ||
            !stored_uint(row->expr.elems[5], &rule->priority) ||
            !stored_vector(row->expr.elems[6], "ParserLexerSuffixV1", &len)) goto failed;
        rule->tag = row->expr.elems[1];
        rule->kind = (TokenRuleKind)kind;
        rule->value_kind = row->expr.elems[3];
        rule->comment_suffix = arena_alloc(&runtime->arena, ((size_t)len + 1u) * sizeof(uint32_t));
        if (!rule->comment_suffix) goto failed;
        rule->comment_suffix_len = len;
        for (uint32_t j = 0u; j < len; ++j)
            if (!stored_uint(row->expr.elems[6]->expr.elems[j + 1u], &rule->comment_suffix[j])) goto failed;
    }
    for (uint32_t i = 0u; i < tags_len; ++i)
        if (!stored_uint(tags->expr.elems[i + 1u], &runtime->tag_rules[i]) ||
            runtime->tag_rules[i] >= rules_len) goto failed;
    if (!runtime_words(runtime, error, error_size)) goto failed;
    if (!rsdfa_v1_program_copy(&runtime->program, &snapshot->dfa, error, error_size) ||
        !ppnative_v1_prepared_start_family_import_programs(&runtime->prepared, runtime->binding,
            &snapshot->gll, &snapshot->slr, error, error_size) ||
        !ppnative_v1_prepared_start_family_lookup(&runtime->prepared, runtime->binding,
            runtime->start_state_id, &runtime->gll, &runtime->glr, error, error_size)) goto failed;
    cetta_parser_token_runtime_v1_free(out);
    *out = candidate;
    return true;
failed:
    cetta_parser_token_runtime_v1_free(&candidate);
    if (error && error_size && !error[0]) token_error(error, error_size, "malformed stored token program");
    return false;
}

void cetta_parser_token_scan_v1_init(CettaParserTokenScanV1 *scan) {
    if (!scan) return;
    memset(scan, 0, sizeof(*scan));
    arena_init(&scan->arena);
    scan->arena.hashcons = NULL;
    cetta_lp_native_utf8_scalar_buffer_init(&scan->source);
}

bool cetta_parser_token_runtime_v1_check_metadata(
    const CettaParserTokenRuntimeV1 *value, char *error, size_t error_size) {
    const TokenRuntime *runtime = value ? value->implementation : NULL;
    TokenRuntime expected = {0};
    bool ok = false;
    if (!runtime || !runtime->compiled || !runtime->profile ||
        memcmp(runtime->authority_binding, runtime->compiled->binding_sha256, 65u) ||
        runtime->policy_kind != runtime->profile->policy_kind)
        return token_error(error, error_size, "stored lexer authority differs from its profile");
    arena_init(&expected.arena);
    expected.arena.hashcons = NULL;
    expected.compiled = runtime->compiled;
    expected.profile = runtime->profile;
    expected.policy_kind = runtime->policy_kind;
    if (!runtime_rules(&expected, error, error_size)) goto done;
    if (runtime->rule_len != expected.rule_len ||
        runtime->trivia_terminal != expected.trivia_terminal ||
        runtime->eof_terminal != expected.eof_terminal) goto inconsistent;
    for (uint32_t i = 0u; i < runtime->rule_len; ++i) {
        const TokenRule *left = &runtime->rules[i], *right = &expected.rules[i];
        if (left->kind != right->kind || left->terminal_id != right->terminal_id ||
            left->priority != right->priority || left->soft != right->soft || !atom_eq(left->tag, right->tag) ||
            !atom_eq(left->value_kind, right->value_kind) ||
            left->comment_suffix_len != right->comment_suffix_len ||
            (left->comment_suffix_len && memcmp(left->comment_suffix, right->comment_suffix,
                (size_t)left->comment_suffix_len * sizeof(*left->comment_suffix)))) goto inconsistent;
    }
    ok = true;
    goto done;
inconsistent:
    token_error(error, error_size, "stored lexer metadata differs from its profile");
done:
    free(expected.rules);
    free(expected.layout_kind);
    arena_free(&expected.arena);
    return ok;
}

void cetta_parser_token_scan_v1_free(CettaParserTokenScanV1 *scan) {
    if (!scan) return;
    cetta_lp_native_utf8_scalar_buffer_free(&scan->source);
    free(scan->edges);
    free(scan->start_offsets);
    free(scan->terminal_ids);
    free(scan->witness_values);
    free(scan->otherwise);
    free(scan->decided);
    free(scan->layout_inserted);
    arena_free(&scan->arena);
    memset(scan, 0, sizeof(*scan));
}

void cetta_parser_token_scan_v1_source_position(const CettaParserTokenScanV1 *scan,
                                                uint32_t *scalar, uint32_t *byte) {
    if (!scan || !byte || !scan->layout_inserted_len) return;
    uint32_t shift = 0u, at = *byte;
    for (uint32_t i = 0u; i < scan->layout_inserted_len; ++i) {
        uint32_t starts = scan->layout_inserted[i] + shift; /* in the scanned text */
        if (at < starts) break;
        if (at < starts + 3u) { at = starts; break; }
        shift += 3u;
    }
    uint32_t taken = (*byte >= at ? *byte - at : 0u) + shift;
    if (scalar) *scalar = *scalar >= taken ? *scalar - taken : 0u;
    *byte = *byte >= taken ? *byte - taken : 0u;
}

static uint32_t scalar_boundary(const CettaLpNativeUtf8ScalarView *view, uint32_t byte) {
    uint32_t low = 0u, high = view->scalar_len + 1u;
    while (low < high) {
        uint32_t mid = low + (high - low) / 2u;
        if (cetta_lp_native_utf8_scalar_view_byte_offset(view, mid) < byte) low = mid + 1u;
        else high = mid;
    }
    return low <= view->scalar_len && cetta_lp_native_utf8_scalar_view_byte_offset(view, low) == byte
        ? low : UINT32_MAX;
}

static uint32_t comment_end(const TokenRule *rule,
                             const CettaLpNativeUtf8ScalarView *view,
                             uint32_t from, bool *closed) {
    *closed = rule->kind != TOKEN_RULE_BLOCK_COMMENT;
    if (rule->kind == TOKEN_RULE_LINE_COMMENT) {
        while (from < view->scalar_len &&
               cetta_lp_native_utf8_scalar_view_scalar_at(view, from) != '\n') ++from;
        return from;
    }
    for (; from <= view->scalar_len; ++from) {
        if (rule->comment_suffix_len > view->scalar_len - from) break;
        uint32_t n = 0u;
        while (n < rule->comment_suffix_len &&
            cetta_lp_native_utf8_scalar_view_scalar_at(view, from + n) == rule->comment_suffix[n]) ++n;
        if (n == rule->comment_suffix_len) { *closed = true; return from + n; }
    }
    return view->scalar_len;
}

static uint32_t escape_scalar(uint32_t cp) {
    switch (cp) {
    case 'n': return '\n'; case 'r': return '\r';
    case 't': return '\t'; case 'f': return '\f'; default: return cp;
    }
}

/* A place in the text with its line and column, which are counted on from the
   place that was asked for before, and from the start only for an earlier one. */
typedef struct { uint32_t scalar, line, column; } TextPlace;
static const TextPlace text_start = {0u, 1u, 1u};

static void move_to(TextPlace *place, const CettaLpNativeUtf8ScalarView *view,
                    uint32_t scalar, bool c_flex) {
    if (scalar < place->scalar) *place = text_start;
    for (; place->scalar < scalar; ++place->scalar) {
        uint32_t i = place->scalar, cp = cetta_lp_native_utf8_scalar_view_scalar_at(view, i);
        if (cp == '\n') { ++place->line; place->column = c_flex ? 0u : 1u; }
        else if (!c_flex && cp == '\t') place->column += 8u - ((place->column - 1u) % 8u);
        else place->column += c_flex
            ? cetta_lp_native_utf8_scalar_view_byte_offset(view, i + 1u) -
              cetta_lp_native_utf8_scalar_view_byte_offset(view, i) : 1u;
    }
}

static Atom *token_value(CettaParserTokenScanV1 *scan, const TokenRule *rule,
                          uint32_t left, uint32_t right, TextPlace *place, bool c_flex,
                          bool forced_character, uint32_t character_scalar,
                          uint32_t *consumed, char *error, size_t error_size) {
    const CettaLpNativeUtf8ScalarView *view = &scan->source.view;
    Atom *kind = rule->value_kind;
    bool positioned = form(kind, "TokenPositionV1", 1u);
    if (positioned) kind = kind->expr.elems[1];
    uint32_t n = right - left;
    uint32_t *decoded = arena_alloc(&scan->arena, ((size_t)n + 1u) * sizeof(*decoded));
    if (!decoded) return NULL;
    uint32_t payload_len = 0u;
    bool quoted = atom_is_symbol(kind, "TokenStringV1") || atom_is_symbol(kind, "TokenCharV1");
    bool character = atom_is_symbol(kind, "TokenCharV1");
    uint32_t begin = left + (quoted ? 1u : 0u), end = right - (quoted && !(c_flex && character) ? 1u : 0u);
    if (forced_character) decoded[payload_len++] = character_scalar;
    for (uint32_t i = begin; !forced_character && i < end; ++i) {
        uint32_t cp = cetta_lp_native_utf8_scalar_view_scalar_at(view, i);
        if (c_flex && !character && quoted && cp == '\n') continue;
        if (quoted && cp == '\\' && i + 1u < end) {
            if (c_flex && !character)
                while (i + 1u < end && cetta_lp_native_utf8_scalar_view_scalar_at(view, i + 1u) == '\n') ++i;
            if (i + 1u < end) cp = escape_scalar(cetta_lp_native_utf8_scalar_view_scalar_at(view, ++i));
        }
        decoded[payload_len++] = cp;
    }
    if (atom_is_symbol(kind, "TokenCharV1") && payload_len != 1u) {
        token_error(error, error_size, "character token does not contain one scalar");
        return NULL;
    }
    *consumed = right;
    Atom *payload = text_value(&scan->arena, decoded, payload_len);
    Atom *lexeme = payload; /* the text as it is written, the same if nothing was decoded */
    if (quoted || forced_character) {
        for (uint32_t i = 0u; i < n; ++i) decoded[i] = cetta_lp_native_utf8_scalar_view_scalar_at(view, left + i);
        lexeme = text_value(&scan->arena, decoded, n);
    }
    Atom *args[] = {
        atom_symbol(&scan->arena, "ParserTokenV1"), atom_deep_copy(&scan->arena, kind),
        lexeme, payload, atom_int(&scan->arena, left), atom_int(&scan->arena, right),
        atom_int(&scan->arena, cetta_lp_native_utf8_scalar_view_byte_offset(view, left)),
        atom_int(&scan->arena, cetta_lp_native_utf8_scalar_view_byte_offset(view, right)),
    };
    Atom *value = atom_expr(&scan->arena, args, sizeof(args) / sizeof(*args));
    if (positioned) {
        move_to(place, view, left, c_flex);
        Atom *position[] = {atom_symbol(&scan->arena, "ParserPositionTokenV1"),
            atom_int(&scan->arena, place->line), atom_int(&scan->arena, place->column), value};
        value = atom_expr(&scan->arena, position, 4u);
    }
    return value;
}

static bool c_quoted_end(const CettaLpNativeUtf8ScalarView *view,
                          const TokenRule *rule, uint32_t left,
                          uint32_t *right, uint32_t *trailing) {
    Atom *kind = rule->value_kind;
    if (form(kind, "TokenPositionV1", 1u)) kind = kind->expr.elems[1];
    if (!atom_is_symbol(kind, "TokenStringV1")) return true;
    uint32_t p = left + 1u;
    bool escaped = false;
    for (; p < view->scalar_len; ++p) {
        uint32_t cp = cetta_lp_native_utf8_scalar_view_scalar_at(view, p);
        if (!escaped && cp == '"') { *right = p + 1u; *trailing = *right; return true; }
        if (cp == '\n') continue;
        if (!escaped && cp == '\\') escaped = true;
        else escaped = false;
    }
    return false;
}

/* Flex's CHAR/CHARESC emit the first payload byte. CHAREND consumes until
 * the next quote; its default rule has no AST effect. EOF before a payload
 * is the scanner's ordinary EOF, unlike STRING's explicit error action. */
static bool c_character_end(const uint8_t *bytes, uint32_t length, uint32_t left,
                              uint32_t *right, uint32_t *trailing,
                              uint32_t *value, bool *has_token) {
    uint32_t p = left + 1u;
    bool escaped = false;
    *has_token = false;
    while (p < length) {
        uint32_t cp = bytes[p++];
        if (!escaped && cp == '\'') continue;
        if (!escaped && cp == '\\') { escaped = true; continue; }
        if (escaped && cp == '\n') continue;
        *has_token = true;
        *value = escaped ? escape_scalar(cp) : cp;
        *right = p;
        while (p < length && bytes[p++] != '\'') {}
        *trailing = p;
        return true;
    }
    *right = *trailing = length;
    return true;
}

static bool token_runtime_scan_plain(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const uint8_t *bytes, size_t length, uint64_t work_limit,
    bool audit, CettaParserTokenScanV1 *out, char *error, size_t error_size);

/* A grammar with layout reads the text with BNFC's layout made explicit:
   the text is scanned, the layout resolution decides where blocks open,
   separate and close, those braces and separators are written into the
   text between its tokens, and that text is scanned for the parser.  The
   positions the parser reports are positions in that text; the scan keeps
   where each insertion stands, so a rejection is reported at its position
   in the source (cetta_parser_token_scan_v1_source_position). */
static bool token_runtime_scan(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const uint8_t *bytes, size_t length, uint64_t work_limit,
    bool audit, CettaParserTokenScanV1 *out, char *error, size_t error_size) {
    const TokenRuntime *runtime = runtime_value ? runtime_value->implementation : NULL;
    if (!runtime || !runtime->has_layout)
        return token_runtime_scan_plain(runtime_value, bytes, length, work_limit, audit, out, error, error_size);
    CettaParserTokenScanV1 first;
    cetta_parser_token_scan_v1_init(&first);
    if (!token_runtime_scan_plain(runtime_value, bytes, length, work_limit, audit, &first, error, error_size)) {
        cetta_parser_token_scan_v1_free(&first);
        return false;
    }
    if (first.outcome != CETTA_PARSER_TOKEN_SCAN_V1_COMPLETED) {
        cetta_parser_token_scan_v1_free(out);
        *out = first;
        return true;
    }
    CettaBnfcLayoutTokensV1 toks = {0}, resolved = {0};
    uint8_t *text = NULL;
    bool ok = false;
    for (uint32_t e = 0u; e < first.lattice.edge_len; ++e) {
        const CettaLpNativeUtf8LatticeEdge *edge = &first.lattice.edges[e];
        if (edge->terminal_id == runtime->trivia_terminal || edge->terminal_id == runtime->eof_terminal ||
            (first.otherwise && first.otherwise[e])) continue;
        CettaBnfcLayoutTokenV1 t;
        memset(&t, 0, sizeof t);
        t.start = edge->byte_left;
        t.end = edge->byte_right;
        t.term = (int32_t)edge->terminal_id;
        t.extra = -1;
        if (!cetta_bnfc_layout_v1_push(&toks, t)) { token_error(error, error_size, "layout allocation failed"); goto done; }
    }
    cetta_bnfc_layout_v1_positions(bytes, length, toks.v, toks.n);
    {
        CettaBnfcLayoutRulesV1 rules = {runtime->layout_open, runtime->layout_sep, runtime->layout_close,
                                        runtime->layout_toplevel, runtime->layout_kind, runtime->layout_kind_len};
        char lerr[256] = "";
        if (!cetta_bnfc_layout_v1_resolve(&rules, toks.v, toks.n, &resolved, lerr, sizeof lerr)) {
            token_error(error, error_size, "layout: %s", lerr);
            goto done;
        }
    }
    {
        /* the text with every inserted brace and separator written out */
        size_t inserted = 0u;
        for (size_t i = 0u; i < resolved.n; ++i) if (resolved.v[i].virt) inserted++;
        text = malloc(length + 3u * inserted + 1u);
        if (!text) { token_error(error, error_size, "layout allocation failed"); goto done; }
        size_t at = 0u, w = 0u;
        for (size_t i = 0u; i < resolved.n; ++i) {
            if (!resolved.v[i].virt) continue;
            size_t p = resolved.v[i].start;
            if (p > length) p = length;
            if (p > at) { memcpy(text + w, bytes + at, p - at); w += p - at; at = p; }
            const char *lit = resolved.v[i].term == runtime->layout_open ? "{"
                            : resolved.v[i].term == runtime->layout_close ? "}" : ";";
            text[w++] = ' ';
            text[w++] = (uint8_t)lit[0];
            text[w++] = ' ';
        }
        if (length > at) { memcpy(text + w, bytes + at, length - at); w += length - at; }
        text[w] = '\0';
        cetta_parser_token_scan_v1_free(&first);
        cetta_parser_token_scan_v1_init(&first);
        ok = token_runtime_scan_plain(runtime_value, text, w, work_limit, audit, out, error, error_size);
        if (ok && inserted) {
            /* where each insertion stands in the source, for positions the
               parser reports (cetta_parser_token_scan_v1_source_position) */
            uint32_t *where = malloc(inserted * sizeof *where);
            if (!where) { ok = false; token_error(error, error_size, "layout allocation failed"); goto done; }
            uint32_t k = 0u, last = 0u;
            for (size_t i = 0u; i < resolved.n; ++i) {
                if (!resolved.v[i].virt) continue;
                uint32_t p = resolved.v[i].start > length ? (uint32_t)length : (uint32_t)resolved.v[i].start;
                if (p < last) p = last;
                where[k++] = last = p;
            }
            free(out->layout_inserted);
            out->layout_inserted = where;
            out->layout_inserted_len = k;
        }
    }
done:
    cetta_parser_token_scan_v1_free(&first);
    free(toks.v);
    free(resolved.v);
    free(text);
    return ok;
}

static bool token_runtime_scan_plain(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const uint8_t *bytes, size_t length, uint64_t work_limit,
    bool audit, CettaParserTokenScanV1 *out, char *error, size_t error_size) {
    const TokenRuntime *runtime = runtime_value ? runtime_value->implementation : NULL;
    CettaParserTokenScanV1 scan;
    RSDFAV1Token *matches = NULL;
    RSDFAV1ByteToken *byte_matches = NULL;
    bool ok = false;
    cetta_parser_token_scan_v1_init(&scan);
    if (!runtime || !out || (!bytes && length) || length > UINT32_MAX ||
        !work_limit || (audit &&
        (memcmp(runtime->authority_binding, runtime->compiled->binding_sha256, 65u) ||
         runtime->policy_kind != runtime->profile->policy_kind))) {
        token_error(error, error_size, "unbound or changed token runtime"); goto done;
    }
    if (!cetta_lp_native_utf8_scalar_buffer_decode(&scan.source, bytes, length, error, error_size)) goto done;
    const CettaLpNativeUtf8ScalarView *view = &scan.source.view;
    uint32_t capacity = view->scalar_len + 2u;
    if (capacity < view->scalar_len || (size_t)capacity > SIZE_MAX / 2u / sizeof(*scan.edges)) goto done;
    size_t readings = (size_t)capacity * (runtime->has_soft ? 2u : 1u);
    scan.edges = calloc(readings, sizeof(*scan.edges));
    scan.witness_values = calloc(readings, sizeof(*scan.witness_values));
    scan.start_offsets = calloc(capacity, sizeof(*scan.start_offsets));
    if (runtime->has_soft) {
        scan.otherwise = calloc(readings, sizeof(*scan.otherwise));
        scan.decided = calloc(capacity, sizeof(*scan.decided));
        if (!scan.otherwise || !scan.decided) { token_error(error, error_size, "token scan allocation failed"); goto done; }
    }
    uint32_t terminal_len = runtime->compiled->pack.terminal_len + runtime->compiled->token_bindings.extension.terminal_len;
    scan.terminal_ids = calloc(terminal_len, sizeof(*scan.terminal_ids));
    matches = calloc(runtime->program.tag_len, sizeof(*matches));
    byte_matches = calloc(runtime->program.tag_len, sizeof(*byte_matches));
    if (!scan.edges || !scan.witness_values || !scan.start_offsets ||
        !scan.terminal_ids || !matches || !byte_matches) { token_error(error, error_size, "token scan allocation failed"); goto done; }
    for (uint32_t i = 0u; i < terminal_len; ++i) scan.terminal_ids[i] = i;
    bool c_flex = runtime->policy_kind == CETTA_BNFC_C_FLEX_2_9_6_3_V1;
    uint32_t cursor = 0u, edge_len = 0u;
    TextPlace place = text_start;
    while (cursor < view->scalar_len) {
        uint32_t accept_len, best = UINT32_MAX, right = cursor, best_priority = UINT32_MAX;
        uint32_t best_byte = view->byte_offsets[cursor];
        uint32_t name = UINT32_MAX, name_priority = UINT32_MAX;
        uint64_t used;
        if (c_flex) {
            RSDFAV1ByteCursorScanResult result;
            if (!rsdfa_v1_program_scan_byte_cursor_longest_prevalidated(&runtime->program,
                    bytes, (uint32_t)length, view->byte_offsets[cursor], work_limit - scan.work_used,
                    byte_matches, runtime->program.tag_len, &result, error, error_size)) goto done;
            accept_len = result.accept_len; used = result.work_item_len;
            if (result.outcome != RSDFA_V1_CURSOR_SCAN_COMPLETED) { scan.outcome = CETTA_PARSER_TOKEN_SCAN_V1_WORK_LIMIT; break; }
        } else {
            RSDFAV1CursorScanResult result;
            if (!rsdfa_v1_program_scan_cursor_longest_prevalidated(&runtime->program, view,
                    cursor, work_limit - scan.work_used, matches, runtime->program.tag_len,
                    &result, error, error_size)) goto done;
            accept_len = result.accept_len; used = result.work_item_len;
            if (result.outcome != RSDFA_V1_CURSOR_SCAN_COMPLETED) { scan.outcome = CETTA_PARSER_TOKEN_SCAN_V1_WORK_LIMIT; break; }
        }
        scan.work_used += used;
        for (uint32_t i = 0u; i < accept_len; ++i) {
            uint32_t tag = c_flex ? byte_matches[i].tag : matches[i].tag;
            const TokenRule *rule = &runtime->rules[runtime->tag_rules[tag]];
            uint32_t end_byte = c_flex ? byte_matches[i].end_byte : matches[i].end_byte;
            uint32_t end = c_flex ? scalar_boundary(view, end_byte) : matches[i].end_scalar;
            if (rule->kind == TOKEN_RULE_LINE_COMMENT || (!c_flex && rule->kind == TOKEN_RULE_BLOCK_COMMENT)) {
                bool closed;
                if (end == UINT32_MAX) continue;
                end = comment_end(rule, view, end, &closed);
                if (!closed) continue;
                end_byte = view->byte_offsets[end];
            }
            if (end_byte > best_byte || (end_byte == best_byte && rule->priority < best_priority)) {
                best = runtime->tag_rules[tag]; right = end; best_priority = rule->priority; best_byte = end_byte;
            }
        }
        if (scan.outcome != CETTA_PARSER_TOKEN_SCAN_V1_COMPLETED) break;
        if (best != UINT32_MAX && right == UINT32_MAX) {
            scan.outcome = CETTA_PARSER_TOKEN_SCAN_V1_BYTE_SPLIT;
            scan.failure_byte = best_byte;
            (void)snprintf(scan.detail, sizeof(scan.detail), "C/Flex token boundary is inside a Unicode scalar");
            break;
        }
        if (best == UINT32_MAX || right <= cursor) {
            scan.outcome = CETTA_PARSER_TOKEN_SCAN_V1_REJECTED;
            (void)snprintf(scan.detail, sizeof(scan.detail), "no lexical rule accepts the next source span");
            break;
        }
        const TokenRule *rule = &runtime->rules[best];
        for (uint32_t i = 0u; rule->soft && i < accept_len; ++i) {
            /* the token this word would be if it were no keyword */
            uint32_t other = runtime->tag_rules[c_flex ? byte_matches[i].tag : matches[i].tag];
            if (runtime->rules[other].kind == TOKEN_RULE_REGULAR && runtime->rules[other].priority < name_priority &&
                (c_flex ? byte_matches[i].end_byte : matches[i].end_byte) == best_byte) {
                name = other; name_priority = runtime->rules[other].priority;
            }
        }
        uint32_t trailing = right;
        bool forced_character = false, character_has_token = true;
        uint32_t character_scalar = 0u;
        if (c_flex && rule->kind == TOKEN_RULE_REGULAR && builtin_rank(rule->value_kind) == 1u) {
            uint32_t right_byte, trailing_byte;
            c_character_end(bytes, (uint32_t)length, view->byte_offsets[cursor],
                &right_byte, &trailing_byte, &character_scalar, &character_has_token);
            right = scalar_boundary(view, right_byte);
            trailing = scalar_boundary(view, trailing_byte);
            if (right == UINT32_MAX || trailing == UINT32_MAX) {
                scan.outcome = CETTA_PARSER_TOKEN_SCAN_V1_BYTE_SPLIT;
                scan.failure_byte = right_byte;
                (void)snprintf(scan.detail, sizeof(scan.detail), "C/Flex character payload ends inside a Unicode scalar");
                break;
            }
            forced_character = character_has_token;
        }
        if (c_flex && rule->kind == TOKEN_RULE_BLOCK_COMMENT) {
            bool closed;
            right = comment_end(rule, view, right, &closed); trailing = right;
        }
        if (c_flex && !forced_character && character_has_token &&
            !c_quoted_end(view, rule, cursor, &right, &trailing)) {
            scan.outcome = CETTA_PARSER_TOKEN_SCAN_V1_REJECTED;
            (void)snprintf(scan.detail, sizeof(scan.detail), "unterminated C/Flex quoted literal");
            break;
        }
        Atom *value = !character_has_token || rule->kind == TOKEN_RULE_TRIVIA || rule->kind == TOKEN_RULE_LINE_COMMENT ||
            rule->kind == TOKEN_RULE_BLOCK_COMMENT
            ? atom_symbol(&scan.arena, "TokenLayoutV1")
            : token_value(&scan, rule, cursor, right, &place, c_flex, forced_character,
                character_scalar, &right, error, error_size);
        if (!value) goto done;
        scan.witness_values[scan.witness_len] = value;
        scan.edges[edge_len++] = (CettaLpNativeUtf8LatticeEdge){
            .terminal_id = character_has_token ? rule->terminal_id : runtime->trivia_terminal,
            .scalar_left = cursor, .scalar_right = right,
            .byte_left = view->byte_offsets[cursor], .byte_right = view->byte_offsets[right],
            .value_kind = CETTA_LP_NATIVE_UTF8_TERMINAL_VALUE_WITNESS, .value = scan.witness_len++,
        };
        if (name != UINT32_MAX) {
            uint32_t same = right;
            CettaLpNativeUtf8LatticeEdge word = scan.edges[edge_len - 1u], *last = &scan.edges[edge_len - 1u];
            word.terminal_id = runtime->rules[name].terminal_id;
            word.value = scan.witness_len;
            value = token_value(&scan, &runtime->rules[name], cursor, right, &place, c_flex, false, 0u, &same, error, error_size);
            if (!value) goto done;
            scan.witness_values[scan.witness_len++] = value;
            /* the edges at one position are ordered by their terminals */
            bool before = word.terminal_id < last->terminal_id;
            last[1] = before ? *last : word;
            if (before) *last = word;
            scan.otherwise[before ? edge_len - 1u : edge_len] = true;
            ++edge_len;
        }
        if (trailing > right) {
            scan.witness_values[scan.witness_len] = atom_symbol(&scan.arena, "TokenLayoutV1");
            scan.edges[edge_len++] = (CettaLpNativeUtf8LatticeEdge){
                .terminal_id = runtime->trivia_terminal, .scalar_left = right, .scalar_right = trailing,
                .byte_left = view->byte_offsets[right], .byte_right = view->byte_offsets[trailing],
                .value_kind = CETTA_LP_NATIVE_UTF8_TERMINAL_VALUE_WITNESS, .value = scan.witness_len++,
            };
        }
        cursor = trailing;
        if (scan.work_used >= work_limit && cursor < view->scalar_len) {
            scan.outcome = CETTA_PARSER_TOKEN_SCAN_V1_WORK_LIMIT; break;
        }
    }
    if (scan.outcome == CETTA_PARSER_TOKEN_SCAN_V1_COMPLETED)
        scan.edges[edge_len++] = (CettaLpNativeUtf8LatticeEdge){
            .terminal_id = runtime->eof_terminal, .scalar_left = cursor, .scalar_right = cursor,
            .byte_left = view->byte_offsets[cursor], .byte_right = view->byte_offsets[cursor],
            .value_kind = CETTA_LP_NATIVE_UTF8_TERMINAL_VALUE_EOF,
        };
    else {
        scan.failure_scalar = cursor;
        if (scan.outcome != CETTA_PARSER_TOKEN_SCAN_V1_BYTE_SPLIT) scan.failure_byte = view->byte_offsets[cursor];
    }
    uint32_t edge = 0u;
    for (uint32_t p = 0u; p <= view->scalar_len; ++p) {
        scan.start_offsets[p] = edge;
        while (edge < edge_len && scan.edges[edge].scalar_left == p) ++edge;
    }
    scan.start_offsets[view->scalar_len + 1u] = edge_len;
    scan.lattice = (CettaLpNativeUtf8Lattice){
        .terminal_ids = scan.terminal_ids, .terminal_len = terminal_len,
        .edges = scan.edges, .edge_len = edge_len, .start_offsets = scan.start_offsets,
        .start_offset_len = capacity, .codepoints = view->codepoints, .byte_offsets = view->byte_offsets,
        .scalar_len = view->scalar_len, .input_byte_len = view->input_byte_len,
        .decoded_byte_len = view->decoded_byte_len, .source_pass_count = view->source_pass_count,
        .otherwise = scan.otherwise, .decided = scan.decided,
    };
    if (audit) {
        memcpy(scan.binding_sha256, runtime->binding, sizeof(scan.binding_sha256));
        if (!cetta_lp_native_utf8_lattice_validate(&scan.lattice, error, error_size)) goto done;
    }
    cetta_parser_token_scan_v1_free(out);
    *out = scan;
    memset(&scan, 0, sizeof(scan));
    ok = true;
done:
    free(matches); free(byte_matches);
    cetta_parser_token_scan_v1_free(&scan);
    return ok;
}

bool cetta_parser_token_runtime_v1_scan(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const uint8_t *bytes, size_t length, uint64_t work_limit,
    CettaParserTokenScanV1 *out, char *error, size_t error_size) {
    return token_runtime_scan(runtime_value, bytes, length, work_limit,
                              true, out, error, error_size);
}

bool cetta_parser_token_runtime_v1_scan_values(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const uint8_t *bytes, size_t length, uint64_t work_limit,
    CettaParserTokenScanV1 *out, char *error, size_t error_size) {
    return token_runtime_scan(runtime_value, bytes, length, work_limit,
                              false, out, error, error_size);
}

/* The parts of a forest that its trees share. A node has the derivations of its
 * choices one after the other, or one if it has no choices, a token or nothing.
 * A choice has those of its prefix times those of its child, where a part
 * counts as one. A count stops at UINT64_MAX. */
#define NO_NODE CETTA_LP_NATIVE_UTF8_FOREST_NONE
typedef CettaLpNativeUtf8ForestNode ForestNode;
typedef CettaLpNativeUtf8ForestChoice ForestChoice;

typedef struct {
    uint64_t *counts;
    uint32_t *numbers; /* of the nodes that are parts, from 1 on, else 0 */
    uint32_t *nodes;   /* the parts by their numbers; what stands in one comes after it */
    uint32_t len;
} ForestParts;

static uint64_t derivations_of(const ForestParts *parts, uint32_t node) {
    return node == NO_NODE || parts->numbers[node] ? 1u : parts->counts[node];
}

static uint64_t derivations_of_choice(const ForestParts *parts, const ForestChoice *choice) {
    uint64_t before = derivations_of(parts, choice->prefix_node);
    uint64_t below = derivations_of(parts, choice->child_node);
    return below && before > UINT64_MAX / below ? UINT64_MAX : before * below;
}

/* The category of a node, or NULL if it has none that can be shared: a list is
 * made as a whole. */
static const char *shared_category(const PPABIV1Pack *pack, const ForestNode *node,
                                   const CettaParserSharingV1 *sharing) {
    if (node->kind != CETTA_LP_NATIVE_UTF8_FOREST_SYMBOL || node->symbol_id >= pack->state_len) return NULL;
    const Atom *state = pack->states[node->symbol_id].identity;
    if (state->kind != ATOM_EXPR || state->expr.len != 2u || !atom_is_symbol(state->expr.elems[0], "pp-def") ||
        state->expr.elems[1]->kind != ATOM_GROUNDED || state->expr.elems[1]->ground.gkind != GV_STRING) return NULL;
    const char *category = state->expr.elems[1]->ground.sval;
    for (uint32_t i = 0u; category[0] != '[' && i < sharing->name_len; ++i)
        if (!strncmp(category, sharing->names[i], strlen(sharing->names[i]))) return category;
    return NULL;
}

/* Count the derivations of every node from the roots on and find the parts,
 * which stand below them: what is a part, or has one in it, is one wherever
 * its category allows it. ENDLESS tells that a node is part of itself. False
 * if there is no room. */
static bool find_parts(const CettaLpNativeUtf8Forest *forest, const PPABIV1Pack *pack,
                       const CettaParserSharingV1 *sharing, ForestParts *parts, bool *endless) {
    enum { UNSEEN, OPEN, ONE, SEVERAL }; /* the last two are done */
    size_t room = (size_t)forest->node_len + 1u;
    uint8_t *state = calloc(room, sizeof(*state));
    uint64_t *next = calloc(room, sizeof(*next));
    uint32_t *stack = malloc(room * sizeof(*stack));
    parts->counts = calloc(room, sizeof(*parts->counts));
    parts->numbers = calloc(room, sizeof(*parts->numbers));
    parts->nodes = malloc(room * sizeof(*parts->nodes));
    bool ok = state && next && stack && parts->counts && parts->numbers && parts->nodes;
    *endless = false;
    for (uint32_t root = 0u; ok && !*endless && root < forest->root_len; ++root) {
        uint32_t depth = 0u;
        if (state[forest->roots[root]] == UNSEEN) {
            state[forest->roots[root]] = OPEN;
            stack[depth++] = forest->roots[root];
        }
        while (depth && !*endless) {
            uint32_t at = stack[depth - 1u];
            const ForestNode *node = &forest->nodes[at];
            const ForestChoice *choices = &forest->choices[node->choice_begin];
            if (next[at] < 2u * (uint64_t)node->choice_len) {
                const ForestChoice *choice = &choices[next[at] / 2u];
                uint32_t below = next[at]++ % 2u ? choice->child_node : choice->prefix_node;
                if (below == NO_NODE || state[below] >= ONE) continue;
                *endless = state[below] == OPEN;
                state[below] = OPEN;
                if (!*endless) stack[depth++] = below;
                continue;
            }
            uint64_t count = node->choice_len ? 0u : 1u;
            state[at] = ONE;
            for (uint32_t i = 0u; i < node->choice_len; ++i) {
                uint32_t before = choices[i].prefix_node, below = choices[i].child_node;
                uint64_t more = derivations_of_choice(parts, &choices[i]);
                count = count > UINT64_MAX - more ? UINT64_MAX : count + more;
                if ((before != NO_NODE && state[before] == SEVERAL) || (below != NO_NODE && state[below] == SEVERAL))
                    state[at] = SEVERAL;
            }
            parts->counts[at] = count;
            if (count > 1u) state[at] = SEVERAL;
            if (state[at] == SEVERAL && depth > 1u && shared_category(pack, node, sharing)) {
                parts->numbers[at] = 1u;
                parts->nodes[parts->len++] = at;
            }
            --depth;
        }
    }
    /* A node was done after all that stands in it. */
    for (uint32_t i = 0u; ok && i < parts->len / 2u; ++i) {
        uint32_t other = parts->nodes[parts->len - 1u - i];
        parts->nodes[parts->len - 1u - i] = parts->nodes[i];
        parts->nodes[i] = other;
    }
    for (uint32_t i = 0u; ok && i < parts->len; ++i) parts->numbers[parts->nodes[i]] = i + 1u;
    free(state); free(next); free(stack);
    return ok;
}

/* A derivation to be written out: the NUMBERth of NODE, which becomes the
 * prefix or the child of a choice. TOP tells that it is one of a part itself. */
typedef struct {
    uint64_t number;
    uint32_t node, choice;
    bool prefix, top;
} DerivationTask;

/* Derivations written out, each under a root of its own. */
typedef struct {
    ForestNode *nodes;
    ForestChoice *choices;
    uint32_t *roots, *once; /* what has one derivation is there once */
    DerivationTask *tasks;
    uint32_t node_len, node_cap, choice_len, choice_cap, root_len, root_cap, task_len, task_cap;
    bool room;
} WrittenForest;

/* The array with room for one more, or as it was if there is none. */
static void *with_room(void *data, size_t size, uint32_t len, uint32_t *capacity, bool *ok) {
    if (!*ok || len < *capacity) return data;
    uint32_t wanted = *capacity ? *capacity * 2u : 64u;
    void *bigger = wanted > *capacity && (size_t)wanted <= SIZE_MAX / size
        ? realloc(data, (size_t)wanted * size) : NULL;
    if (bigger) *capacity = wanted;
    else *ok = false;
    return bigger ? bigger : data;
}

/* Room for one more of each kind. */
static bool make_room(WrittenForest *to) {
    to->nodes = with_room(to->nodes, sizeof(*to->nodes), to->node_len, &to->node_cap, &to->room);
    to->choices = with_room(to->choices, sizeof(*to->choices), to->choice_len, &to->choice_cap, &to->room);
    to->roots = with_room(to->roots, sizeof(*to->roots), to->root_len, &to->root_cap, &to->room);
    to->tasks = with_room(to->tasks, sizeof(*to->tasks), to->task_len, &to->task_cap, &to->room);
    return to->room;
}

static void push_task(WrittenForest *to, DerivationTask task) {
    if (make_room(to)) to->tasks[to->task_len++] = task;
}

/* Write out the NUMBERth derivation of a part or of a root of FOREST. Its new
 * root ends with the text and stands for it by the production PLAIN. A part
 * below is a token, the one after the WITNESSES of the text for the first. */
static void write_derivation(const CettaLpNativeUtf8Forest *forest, const ForestParts *parts,
                             uint32_t plain, uint32_t witnesses, WrittenForest *to, uint32_t top, uint64_t number) {
    if (!make_room(to)) return;
    uint32_t root = to->node_len++;
    to->roots[to->root_len++] = root;
    to->nodes[root] = forest->nodes[top];
    to->nodes[root].scalar_right = forest->scalar_len;
    to->nodes[root].byte_right = forest->input_byte_len;
    to->nodes[root].choice_begin = to->choice_len;
    to->nodes[root].choice_len = 1u;
    to->choices[to->choice_len] = (ForestChoice){.parent_node = root, .prefix_node = NO_NODE,
        .child_node = NO_NODE, .production_index = plain};
    push_task(to, (DerivationTask){number, top, to->choice_len++, false, true});
    while (to->task_len && make_room(to)) {
        DerivationTask task = to->tasks[--to->task_len];
        uint32_t at = task.top ? NO_NODE : to->once[task.node];
        if (at == NO_NODE) {
            const ForestNode *old = &forest->nodes[task.node];
            const ForestChoice *choice = &forest->choices[old->choice_begin];
            at = to->node_len++;
            to->nodes[at] = *old;
            to->nodes[at].choice_begin = to->choice_len;
            if (!task.top && derivations_of(parts, task.node) == 1u) to->once[task.node] = at;
            if (!task.top && parts->numbers[task.node]) {
                to->nodes[at].kind = CETTA_LP_NATIVE_UTF8_FOREST_TERM;
                to->nodes[at].choice_len = 0u;
                to->nodes[at].terminal_is_eof = false;
                to->nodes[at].terminal_value_kind = CETTA_LP_NATIVE_UTF8_TERMINAL_VALUE_WITNESS;
                to->nodes[at].terminal_witness_id = witnesses + parts->numbers[task.node] - 1u;
            } else if (old->choice_len) {
                uint64_t here;
                while (task.number >= (here = derivations_of_choice(parts, choice))) { task.number -= here; ++choice; }
                uint64_t below = derivations_of(parts, choice->child_node);
                uint32_t next = to->choice_len++;
                to->nodes[at].choice_len = 1u;
                to->choices[next] = *choice;
                to->choices[next].parent_node = at;
                if (choice->prefix_node != NO_NODE)
                    push_task(to, (DerivationTask){task.number / below, choice->prefix_node, next, true, false});
                if (choice->child_node != NO_NODE)
                    push_task(to, (DerivationTask){task.number % below, choice->child_node, next, false, false});
            }
        }
        if (task.prefix) to->choices[task.choice].prefix_node = at;
        else to->choices[task.choice].child_node = at;
    }
}

/* Leave the derivations of the text and of its parts in FOREST, at most
 * sharing->most of each, and give EXTENSION what they need. A forest with one
 * derivation stays as it is, and so does one whose derivations have no end:
 * its replay reports it. */
static bool share_parts(const PPABIV1Pack *pack, CettaLpNativeUtf8Forest *forest,
                        PPNativeV1ForestExtension *extension, CettaParserSharingV1 *sharing, Arena *arena) {
    ForestParts parts = {0};
    WrittenForest to = {.room = true};
    bool endless = false, ok = find_parts(forest, pack, sharing, &parts, &endless);
    bool several = parts.len || forest->root_len > 1u;
    if (ok && !endless && forest->root_len == 1u) several = several || parts.counts[forest->roots[0]] > 1u;
    if (!ok || endless || !several) goto done;
    ok = false;
    uint32_t production_len = extension->production_len, witness_len = extension->witness_len;
    PPNativeV1ProductionExtension *productions = arena_alloc(arena, ((size_t)production_len + 1u) * sizeof(*productions));
    Atom **witnesses = arena_alloc(arena, ((size_t)witness_len + parts.len + 1u) * sizeof(*witnesses));
    sharing->parts = calloc((size_t)parts.len + 1u, sizeof(*sharing->parts));
    to.once = malloc(((size_t)forest->node_len + 1u) * sizeof(*to.once));
    if (!productions || !witnesses || !sharing->parts || !to.once) goto done;
    for (uint32_t i = 0u; i < forest->node_len; ++i) to.once[i] = NO_NODE;
    if (production_len) memcpy(productions, extension->productions, production_len * sizeof(*productions));
    if (witness_len) memcpy(witnesses, extension->witness_values, witness_len * sizeof(*witnesses));
    uint32_t plain = production_len ? productions[production_len - 1u].production_id + 1u : pack->production_len;
    productions[production_len] = (PPNativeV1ProductionExtension){.production_id = plain, .item_len = 1u,
        .action = atom_expr2(arena, atom_symbol(arena, "pa-slot"), atom_symbol(arena, "q-zero"))};
    for (uint32_t i = 0u; i < parts.len; ++i) {
        const ForestNode *node = &forest->nodes[parts.nodes[i]];
        Atom *number = atom_int(arena, i + 1u);
        Atom *token[] = {atom_symbol(arena, "ParserTokenV1"), atom_symbol(arena, "ParserPartV1"), number, number,
            atom_int(arena, node->scalar_left), atom_int(arena, node->scalar_right),
            atom_int(arena, node->byte_left), atom_int(arena, node->byte_right)};
        witnesses[witness_len + i] = atom_expr(arena, token, 8u);
    }
    for (uint32_t part = 0u; part <= parts.len; ++part) {
        uint32_t left = sharing->most;
        for (uint32_t i = 0u; i < (part ? 1u : forest->root_len); ++i) {
            uint32_t top = part ? parts.nodes[part - 1u] : forest->roots[i];
            uint32_t made = parts.counts[top] < left ? (uint32_t)parts.counts[top] : left;
            if (parts.counts[top] > left) sharing->more = true;
            for (uint32_t number = 0u; to.room && number < made; ++number)
                write_derivation(forest, &parts, plain, witness_len, &to, top, number);
            left -= made;
        }
        sharing->parts[part].end = to.root_len;
        sharing->parts[part].category = part ? shared_category(pack, &forest->nodes[parts.nodes[part - 1u]], sharing) : NULL;
    }
    if (!to.room) goto done;
    sharing->part_len = parts.len + 1u;
    extension->productions = productions;
    extension->production_len = production_len + 1u;
    extension->witness_values = witnesses;
    extension->witness_len = witness_len + parts.len;
    free(forest->nodes); forest->nodes = to.nodes; forest->node_len = to.node_len; to.nodes = NULL;
    free(forest->choices); forest->choices = to.choices; forest->choice_len = to.choice_len; to.choices = NULL;
    free(forest->roots); forest->roots = to.roots; forest->root_len = to.root_len; to.roots = NULL;
    ok = true;
done:
    free(parts.counts); free(parts.numbers); free(parts.nodes);
    free(to.nodes); free(to.choices); free(to.roots); free(to.once); free(to.tasks);
    return ok;
}

void cetta_parser_sharing_v1_free(CettaParserSharingV1 *sharing) {
    free(sharing->parts);
    sharing->parts = NULL;
    sharing->part_len = 0u;
}

static bool token_runtime_parse_into(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const CettaParserTokenScanV1 *scan, bool use_glr,
    uint32_t work_limit, uint32_t replay_depth, uint32_t result_limit,
    bool values, const PPNativeV1FamilySelection *selection, CettaParserSharingV1 *sharing,
    PPNativeV1Result *out, char *error, size_t error_size) {
    const TokenRuntime *runtime = runtime_value ? runtime_value->implementation : NULL;
    const CettaLpNativeGllPrepared *gll;
    const CettaLpNativeGlrPrepared *glr;
    if (!runtime || !scan || !out || !work_limit)
        return token_error(error, error_size, "unbound token parser");
    gll = runtime->gll;
    glr = runtime->glr;
    if (!values &&
        (memcmp(runtime->authority_binding, runtime->compiled->binding_sha256, 65u) ||
        memcmp(runtime->binding, scan->binding_sha256, 65u) ||
        !ppnative_v1_prepared_start_family_lookup(&runtime->prepared, runtime->binding,
            runtime->start_state_id, &gll, &glr, error, error_size)))
        return token_error(error, error_size, "unbound or changed token parser");
    /* The recognizers first decide completions and reductions by the next
     * non-layout terminal.  That keeps long lists linear and leaves an
     * accepted forest unchanged.  A rejection is recomputed without it, so
     * its farthest position and expected terminals are the complete
     * search's. */
    CettaLpNativeUtf8Lattice lattice = scan->lattice;
    lattice.layout_lookahead = true;
    lattice.layout_terminal_id = runtime->trivia_terminal;
    if (use_glr && lattice.decided) {
        /* The general recognizer decides the words that may be names; the
         * reductions of the other one do not see the whole left context. */
        CettaLpNativeUtf8Forest words;
        cetta_lp_native_utf8_forest_init(&words);
        memset(lattice.decided, 0, (size_t)lattice.scalar_len + 1u);
        bool decided = cetta_lp_native_gll_prepared_parse_owned_utf8_lattice_forest_from_complete(gll,
            &lattice, 0u, work_limit, &words, error, error_size);
        cetta_lp_native_utf8_forest_free(&words);
        if (!decided) return false;
    }
    for (;;) {
        if (!use_glr && lattice.decided) memset(lattice.decided, 0, (size_t)lattice.scalar_len + 1u);
        if (!(use_glr ? (values
                ? cetta_lp_native_glr_prepared_parse_owned_utf8_lattice_forest_from
                : cetta_lp_native_glr_prepared_parse_utf8_lattice_forest_from)(glr,
                &lattice, 0u, work_limit, &out->forest, error, error_size)
            : (values
                ? cetta_lp_native_gll_prepared_parse_owned_utf8_lattice_forest_from_complete
                : cetta_lp_native_gll_prepared_parse_utf8_lattice_forest_from_complete)(gll,
                &lattice, 0u, work_limit, &out->forest, error, error_size))) return false;
        if (!lattice.layout_lookahead || out->forest.root_len != 0u ||
            out->forest.outcome != CETTA_LP_NATIVE_UTF8_FOREST_COMPLETED) break;
        cetta_lp_native_utf8_forest_free(&out->forest);
        cetta_lp_native_utf8_forest_init(&out->forest);
        lattice.layout_lookahead = false;
    }
    /* An exhausted recognizer has no roots, which is not a rejection. */
    if (out->forest.outcome == CETTA_LP_NATIVE_UTF8_FOREST_RESOURCE_LIMIT) {
        out->outcome = PPNATIVE_V1_RECOGNIZER_LIMIT;
        out->accepted = false;
        (void)snprintf(out->detail, sizeof(out->detail), "%s work limit %u",
                       use_glr ? "GLR" : "GLL", work_limit);
        return true;
    }
    bool accepted = out->forest.root_len != 0u;
    PPNativeV1ForestExtension extension = runtime->compiled->token_bindings.extension;
    extension.witness_values = scan->witness_values;
    extension.witness_len = scan->witness_len;
    if (sharing) {
        if (!share_parts(&runtime->compiled->pack, &out->forest, &extension, sharing, &out->arena))
            return token_error(error, error_size, "no room for the trees of a text");
        result_limit = UINT32_MAX; /* sharing->most bounds them */
    }
    if (!(values ? ppnative_v1_finish_values_selected(out, &runtime->compiled->pack,
            &extension, replay_depth, result_limit, selection, error, error_size)
        : ppnative_v1_finish_extended(out, &runtime->compiled->pack,
            runtime->compiled->start_state, &extension, replay_depth, result_limit, error, error_size))) return false;
    out->accepted = accepted;
    return true;
}

static bool token_runtime_parse(
    const CettaParserTokenRuntimeV1 *runtime,
    const CettaParserTokenScanV1 *scan, bool use_glr,
    uint32_t work_limit, uint32_t replay_depth, uint32_t result_limit,
    bool values, const PPNativeV1FamilySelection *selection, CettaParserSharingV1 *sharing,
    PPNativeV1Result *out, char *error, size_t error_size) {
    PPNativeV1Result result;
    if (!out) return token_error(error, error_size, "missing parser result destination");
    ppnative_v1_result_init(&result);
    result.without_identity = out->without_identity;
    bool ok = token_runtime_parse_into(runtime, scan, use_glr, work_limit,
        replay_depth, result_limit, values, selection, sharing, &result, error, error_size);
    if (ok) {
        ppnative_v1_result_free(out);
        *out = result;
        memset(&result, 0, sizeof(result));
    }
    ppnative_v1_result_free(&result);
    return ok;
}

bool cetta_parser_token_runtime_v1_parse(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const CettaParserTokenScanV1 *scan, bool use_glr,
    uint32_t work_limit, uint32_t replay_depth, uint32_t result_limit,
    PPNativeV1Result *out, char *error, size_t error_size) {
    return token_runtime_parse(runtime_value, scan, use_glr, work_limit,
        replay_depth, result_limit, false, NULL, NULL, out, error, error_size);
}

bool cetta_parser_token_runtime_v1_parse_values(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const CettaParserTokenScanV1 *scan, bool use_glr,
    uint32_t work_limit, uint32_t replay_depth, uint32_t result_limit,
    PPNativeV1Result *out, char *error, size_t error_size) {
    return cetta_parser_token_runtime_v1_parse_values_selected(runtime_value,
        scan, use_glr, work_limit, replay_depth, result_limit, NULL,
        out, error, error_size);
}

bool cetta_parser_token_runtime_v1_parse_values_selected(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const CettaParserTokenScanV1 *scan, bool use_glr,
    uint32_t work_limit, uint32_t replay_depth, uint32_t result_limit,
    const PPNativeV1FamilySelection *selection,
    PPNativeV1Result *out, char *error, size_t error_size) {
    return token_runtime_parse(runtime_value, scan, use_glr, work_limit,
        replay_depth, result_limit, true, selection, NULL, out, error, error_size);
}

bool cetta_parser_token_runtime_v1_parse_values_shared(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const CettaParserTokenScanV1 *scan,
    uint32_t work_limit, uint32_t replay_depth, uint32_t result_limit,
    CettaParserSharingV1 *sharing,
    PPNativeV1Result *out, char *error, size_t error_size) {
    return token_runtime_parse(runtime_value, scan, false, work_limit,
        replay_depth, result_limit, true, NULL, sharing, out, error, error_size);
}

bool cetta_parser_token_runtime_v1_build_predictive(
    const CettaParserTokenRuntimeV1 *value,
    CettaLpNativePredictiveProgram *out, char *error, size_t error_size) {
    const TokenRuntime *runtime = value ? value->implementation : NULL;
    if (!runtime) return token_error(error, error_size, "missing token runtime for specialization");
    return cetta_lp_native_predictive_build(runtime->gll, NULL, 0u, true,
        runtime->eof_terminal, runtime->trivia_terminal, out, error, error_size);
}

bool cetta_parser_token_runtime_v1_check_predictive(
    const CettaParserTokenRuntimeV1 *value, const CettaLpNativePredictiveProgram *program,
    char *error, size_t error_size) {
    const TokenRuntime *runtime = value ? value->implementation : NULL;
    return runtime && program && program->token_chain && program->eof_terminal_id == runtime->eof_terminal &&
        cetta_lp_native_predictive_check(runtime->gll, program, NULL, 0u, error, error_size);
}

bool cetta_parser_token_runtime_v1_parse_predictive_values(
    const CettaParserTokenRuntimeV1 *value, const CettaLpNativePredictiveProgram *program,
    const CettaParserTokenScanV1 *scan, uint32_t work_limit, uint32_t replay_depth,
    uint32_t result_limit, PPNativeV1Result *out, char *error, size_t error_size) {
    return cetta_parser_token_runtime_v1_parse_predictive_values_selected(value,
        program, scan, work_limit, replay_depth, result_limit, NULL,
        out, error, error_size);
}

bool cetta_parser_token_runtime_v1_parse_predictive_values_selected(
    const CettaParserTokenRuntimeV1 *value, const CettaLpNativePredictiveProgram *program,
    const CettaParserTokenScanV1 *scan, uint32_t work_limit, uint32_t replay_depth,
    uint32_t result_limit, const PPNativeV1FamilySelection *selection,
    PPNativeV1Result *out, char *error, size_t error_size) {
    const TokenRuntime *runtime = value ? value->implementation : NULL;
    PPNativeV1Result result;
    ppnative_v1_result_init(&result);
    if (!runtime || !scan || !out)
        return token_error(error, error_size, "missing predictive token input binding");
    if (scan->decided) memset(scan->decided, 0, (size_t)scan->lattice.scalar_len + 1u);
    bool ok = cetta_lp_native_predictive_parse_owned_lattice_forest(runtime->gll, program,
        &scan->lattice, work_limit, &result.forest, error, error_size);
    if (ok && result.forest.outcome == CETTA_LP_NATIVE_UTF8_FOREST_RESOURCE_LIMIT) {
        result.outcome = PPNATIVE_V1_RECOGNIZER_LIMIT;
        (void)snprintf(result.detail, sizeof(result.detail), "predictive work limit %u", work_limit);
    } else if (ok && !result.forest.root_len) {
        /* The table knows what may follow somewhere, not what may follow here:
         * the general recognizer reports a rejection with all that could come. */
        ppnative_v1_result_free(&result);
        return token_runtime_parse(value, scan, false, work_limit, replay_depth,
            result_limit, true, selection, NULL, out, error, error_size);
    } else if (ok) {
        result.accepted = true;
        PPNativeV1ForestExtension extension = runtime->compiled->token_bindings.extension;
        extension.witness_values = scan->witness_values; extension.witness_len = scan->witness_len;
        ok = ppnative_v1_finish_values_selected(&result, &runtime->compiled->pack, &extension,
            replay_depth, result_limit, selection, error, error_size);
    }
    if (ok) {
        ppnative_v1_result_free(out); *out = result; memset(&result, 0, sizeof(result));
    }
    ppnative_v1_result_free(&result);
    return ok;
}

bool cetta_parser_token_runtime_v1_materialize(
    const CettaParserTokenRuntimeV1 *runtime_value,
    const CettaParserTokenScanV1 *scan, PPNativeV1Result *result,
    uint32_t item_limit, char *error, size_t error_size) {
    const TokenRuntime *runtime = runtime_value ? runtime_value->implementation : NULL;
    if (!runtime || !scan || !result || memcmp(runtime->binding, scan->binding_sha256, 65u))
        return token_error(error, error_size, "unbound token forest");
    PPNativeV1ForestExtension extension = runtime->compiled->token_bindings.extension;
    extension.witness_values = scan->witness_values;
    extension.witness_len = scan->witness_len;
    return ppnative_v1_materialize_canonical_forest_extended(result, &runtime->compiled->pack,
        runtime->compiled->start_state, &extension, item_limit, error, error_size);
}
