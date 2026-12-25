#define _GNU_SOURCE
#include "parser.h"
#include "atom_walk.h"
#include "string_literal.h"
#include "utf8.h"
#include "raw_source_region.h"
#include "name_key.h"
#include "symbol_index.h"
#include "petta_numeric.h"
#include "unicode_category15.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <errno.h>
#include <math.h>

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#ifndef M_E
#define M_E 2.71828182845904523536
#endif

#ifndef CETTA_PARSE_DEPTH_LIMIT
#define CETTA_PARSE_DEPTH_LIMIT (-1)
#endif

size_t parser_supported_expression_depth(void) {
    return CETTA_PARSE_DEPTH_LIMIT > 0 ? (size_t)CETTA_PARSE_DEPTH_LIMIT : 0u;
}

/* Negative allowances are unbounded. An exhausted explicit allowance never
 * becomes unbounded when a caller asks for its child's allowance. */
static int parser_child_depth(int depth) {
    return depth > 0 ? depth - 1 : depth;
}

typedef bool (*ParserSyntaxNodeObserver)(const Atom *node, void *context);

/* A bounded observation is path-dependent and visits every occurrence.
 * Without that allowance, shared subgraphs need only one observation. */
static AtomWalkStep parser_walk_syntax(Atom *root, int depth,
    ParserSyntaxNodeObserver observe, void *context) {
    AtomWalk *walk = atom_walk_new(root, depth < 0);
    if (!walk)
        return ATOM_WALK_RESOURCE;
    AtomWalkStep step;
    for (;;) {
        AtomWalkEvent event;
        step = atom_walk_next(walk, &event);
        if (step != ATOM_WALK_ENTER && step != ATOM_WALK_LEAVE &&
            step != ATOM_WALK_SHARED)
            break;
        if (step == ATOM_WALK_ENTER &&
            ((depth >= 0 && event.depth >= (size_t)depth) ||
             (observe && !observe(event.node, context)))) {
            step = ATOM_WALK_RESOURCE;
            break;
        }
    }
    atom_walk_free(walk);
    return step;
}

#ifndef CETTA_UNIVERSAL_NAME_MUTATION
#define CETTA_UNIVERSAL_NAME_MUTATION 0
#endif

#ifndef CETTA_SYNTAX_NOTATION_MUTATION
#define CETTA_SYNTAX_NOTATION_MUTATION 0
#endif

#ifndef CETTA_BARE_DOLLAR_DEFAULT_MODE
#define CETTA_BARE_DOLLAR_DEFAULT_MODE PARSER_BARE_DOLLAR_FRESH_VARIABLE
#endif

static __thread bool g_rational_literals_enabled = true;
/* PARSER_HE_NUMBERS: number tokens follow HE's grammar, Rust HE's
 * tokenizer: an integer is [+-]?\d+ and a float [+-]?\d+\.\d+ or
 * [+-]?\d+(\.\d+)?[eE][+-]?\d+, where \d is a decimal digit of any script;
 * any other word is a symbol. PARSER_HE_FIXED_NUMBERS: such a number reads
 * as HE-fixed reads it, its digits of any script by their value and an
 * integer of any size exactly; without it, as upstream HE, another
 * script's digits, or an integer outside 64 bits, fail the read. */
#define PARSER_HE_NUMBERS 1u
#define PARSER_HE_FIXED_NUMBERS 2u
/* PARSER_HE_EXPONENTS: in HE, a float may be written with an exponent and
 * no fraction (1e300), as Hyperon writes it. */
#define PARSER_HE_EXPONENTS 4u
static __thread uint8_t g_he_numbers = 0u;
static __thread bool g_runtime_data_symbols = false;
static __thread bool g_universal_name_syntax_enabled = false;
static __thread bool g_list_syntax_enabled = false;
static __thread const CettaRawSourceReader *g_raw_source_reader = NULL;
static __thread bool g_namespace_sugar_enabled = true;
static _Thread_local bool g_petta_scalar_policy;
#pragma weak cetta_petta_number_parse_atom
#pragma weak cetta_petta_number_parse_id

bool parser_set_petta_scalar_policy(bool enabled) {
    bool previous = g_petta_scalar_policy;
    g_petta_scalar_policy = enabled;
    return previous;
}
static __thread ParserBareDollarMode g_bare_dollar_mode =
    CETTA_BARE_DOLLAR_DEFAULT_MODE;
static _Thread_local ParserDocumentIdsBackend g_document_ids_backend;
static __thread bool g_document_ids_backend_active = false;

/* SYMBOL_ID_NONE when the table cannot take the spelling. */
static SymbolId parser_intern_token(const char *text) {
    return g_runtime_data_symbols
        ? symbol_intern_data_cstr(g_symbols, text)
        : symbol_try_intern_cstr(g_symbols, text);
}

static Atom *parser_symbol_token(Arena *arena, const char *text) {
    if (g_runtime_data_symbols) return atom_symbol_data(arena, text);
    SymbolId id = parser_intern_token(text);
    return id == SYMBOL_ID_NONE ? NULL : atom_symbol_id(arena, id);
}

static const ParserSyntaxFormSpec g_syntax_forms[] = {
    {PARSER_SYNTAX_QUOTE,
     CETTA_SYNTAX_NOTATION_MUTATION == 1 ? "^" : "@", "quote"},
    {PARSER_SYNTAX_UNQUOTE,
     CETTA_SYNTAX_NOTATION_MUTATION == 2 ? "^" : "*", "unquote"},
    {PARSER_SYNTAX_VAR, "$",
     CETTA_SYNTAX_NOTATION_MUTATION == 3 ? "syn:bad-var" : "syn:var"},
    {PARSER_SYNTAX_REF, "&",
     CETTA_SYNTAX_NOTATION_MUTATION == 4 ? "syn:bad-ref" : "syn:ref"},
    {PARSER_SYNTAX_EXEC, "!",
     CETTA_SYNTAX_NOTATION_MUTATION == 5 ? "syn:bad-exec" : "syn:exec"},
};

const ParserSyntaxFormSpec *parser_syntax_form_specs(size_t *count_out) {
    if (count_out)
        *count_out = sizeof(g_syntax_forms) / sizeof(g_syntax_forms[0]);
    return g_syntax_forms;
}

static const ParserSyntaxFormSpec *parser_syntax_form(
    ParserSyntaxFormKind kind) {
    for (size_t i = 0; i < sizeof(g_syntax_forms) / sizeof(g_syntax_forms[0]);
         i++) {
        if (g_syntax_forms[i].kind == kind)
            return &g_syntax_forms[i];
    }
    return NULL;
}

static char parser_syntax_compact_char(ParserSyntaxFormKind kind) {
    const ParserSyntaxFormSpec *spec = parser_syntax_form(kind);
    return spec && spec->compact ? spec->compact[0] : '\0';
}

static SymbolId parser_syntax_expanded_id(ParserSyntaxFormKind kind) {
    const ParserSyntaxFormSpec *spec = parser_syntax_form(kind);
    return spec && spec->expanded
        ? symbol_intern_cstr(g_symbols, spec->expanded)
        : SYMBOL_ID_NONE;
}

static bool parser_symbol_is_syntax_form(SymbolId symbol,
                                         ParserSyntaxFormKind kind) {
    const ParserSyntaxFormSpec *spec = parser_syntax_form(kind);
    return spec && spec->expanded &&
           symbol_eq_cstr(g_symbols, symbol, spec->expanded);
}

bool parser_set_rational_literals_enabled(bool enabled) {
    bool old = g_rational_literals_enabled;
    g_rational_literals_enabled = enabled;
    return old;
}

bool parser_rational_literals_enabled(void) {
    return g_rational_literals_enabled;
}

static bool parser_set_he_numbers_bit(uint8_t bit, bool enabled) {
    bool old = (g_he_numbers & bit) != 0u;
    g_he_numbers = enabled ? (uint8_t)(g_he_numbers | bit)
                           : (uint8_t)(g_he_numbers & ~bit);
    return old;
}

bool parser_set_he_fixed_numbers(bool enabled) {
    return parser_set_he_numbers_bit(PARSER_HE_FIXED_NUMBERS, enabled);
}

bool parser_set_he_number_grammar(bool enabled) {
    return parser_set_he_numbers_bit(PARSER_HE_NUMBERS, enabled);
}

bool parser_set_he_exponent_floats(bool enabled) {
    return parser_set_he_numbers_bit(PARSER_HE_EXPONENTS, enabled);
}

bool parser_set_namespace_sugar_enabled(bool enabled) {
    bool old = g_namespace_sugar_enabled;
    g_namespace_sugar_enabled = enabled;
    return old;
}

bool parser_namespace_sugar_enabled(void) {
    return g_namespace_sugar_enabled;
}

bool parser_set_universal_name_syntax_enabled(bool enabled) {
    bool old = g_universal_name_syntax_enabled;
    g_universal_name_syntax_enabled = enabled;
    return old;
}

bool parser_universal_name_syntax_enabled(void) {
    return g_universal_name_syntax_enabled;
}

bool parser_set_list_syntax_enabled(bool enabled) {
    bool old = g_list_syntax_enabled;
    g_list_syntax_enabled = enabled;
    return old;
}

bool parser_list_syntax_enabled(void) {
    return g_list_syntax_enabled;
}

const CettaRawSourceReader *parser_set_raw_source_reader(const CettaRawSourceReader *reader) {
    const CettaRawSourceReader *old = g_raw_source_reader;
    g_raw_source_reader = reader;
    return old;
}

bool parser_raw_source_regions_enabled(void) {
    return g_raw_source_reader != NULL;
}

ParserBareDollarMode parser_set_bare_dollar_mode(
    ParserBareDollarMode mode) {
    ParserBareDollarMode old = g_bare_dollar_mode;
    g_bare_dollar_mode = mode;
    return old;
}

ParserBareDollarMode parser_bare_dollar_mode(void) {
    return g_bare_dollar_mode;
}

ParserSettings parser_settings_current(void) {
    return (ParserSettings){
        .document = g_document_ids_backend,
        .raw_source = g_raw_source_reader,
        .bare_dollar = g_bare_dollar_mode,
        .he_numbers = g_he_numbers,
        .document_active = g_document_ids_backend_active,
        .rational_literals = g_rational_literals_enabled,
        .runtime_data_symbols = g_runtime_data_symbols,
        .universal_names = g_universal_name_syntax_enabled,
        .lists = g_list_syntax_enabled,
        .namespace_sugar = g_namespace_sugar_enabled,
        .petta_scalars = g_petta_scalar_policy,
    };
}

void parser_settings_install(const ParserSettings *settings) {
    g_document_ids_backend = settings->document;
    g_raw_source_reader = settings->raw_source;
    g_bare_dollar_mode = settings->bare_dollar;
    g_he_numbers = settings->he_numbers;
    g_document_ids_backend_active = settings->document_active;
    g_rational_literals_enabled = settings->rational_literals;
    g_runtime_data_symbols = settings->runtime_data_symbols;
    g_universal_name_syntax_enabled = settings->universal_names;
    g_list_syntax_enabled = settings->lists;
    g_namespace_sugar_enabled = settings->namespace_sugar;
    g_petta_scalar_policy = settings->petta_scalars;
}

bool parser_set_document_ids_backend(
    const ParserDocumentIdsBackend *backend) {
    if (!backend || !backend->context || !backend->parse_text_ids ||
        !backend->parse_file_ids || g_document_ids_backend.context) {
        return false;
    }
    g_document_ids_backend = *backend;
    return true;
}

void parser_clear_document_ids_backend(void *context) {
    if (context && g_document_ids_backend.context == context)
        memset(&g_document_ids_backend, 0, sizeof(g_document_ids_backend));
}

/* The installed reader is not reentered: while it runs, or while a caller
 * asks for the built-in reader, the built-in reader parses. */
bool parser_set_builtin_document_reader(bool builtin) {
    bool old = g_document_ids_backend_active;
    g_document_ids_backend_active = builtin;
    return old;
}

void parser_document_backend_enter(ParserDocumentBackendScope *scope,
                                    const ParserDocumentIdsBackend *backend) {
    scope->backend = g_document_ids_backend;
    scope->active = g_document_ids_backend_active;
    g_document_ids_backend = backend ? *backend : (ParserDocumentIdsBackend){0};
    g_document_ids_backend_active = false;
}

void parser_document_backend_leave(ParserDocumentBackendScope *scope) {
    g_document_ids_backend = scope->backend;
    g_document_ids_backend_active = scope->active;
}

Atom *parser_read_document_term_n(Arena *a, const char *text, size_t text_len,
                                  bool *handled) {
    *handled = false;
    if (!a || !text || !g_document_ids_backend.parse_term_bytes_id ||
        g_document_ids_backend_active)
        return NULL;
    *handled = true;
    Arena persistent;
    arena_init(&persistent);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    AtomId id = CETTA_ATOM_ID_NONE;
    g_document_ids_backend_active = true;
    int status = g_document_ids_backend.parse_term_bytes_id(
        g_document_ids_backend.context, (const uint8_t *)text, text_len,
        &universe, &id, NULL, 0u);
    g_document_ids_backend_active = false;
    Atom *term = status == 0 && id != CETTA_ATOM_ID_NONE
        ? term_universe_copy_atom(&universe, a, id) : NULL;
    term_universe_free(&universe);
    arena_free(&persistent);
    return term;
}

/* ── Helpers ────────────────────────────────────────────────────────────── */

/* The scanners read text_len bytes of text, which may hold NUL and is
 * followed by a NUL byte; PARSER_TEXT_NUL_TERMINATED reads up to the first
 * NUL instead. */
#define PARSER_TEXT_NUL_TERMINATED SIZE_MAX

static inline bool parser_more(const char *text, size_t text_len, size_t pos) {
    return text_len == PARSER_TEXT_NUL_TERMINATED ? text[pos] != '\0'
                                                  : pos < text_len;
}

/* Whitespace as the C locale's isspace has it, without its table: space, tab,
 * newline, vertical tab, form feed and carriage return. The reader's text is
 * UTF-8, whose other bytes are never whitespace in any locale. */
static inline bool parser_space(unsigned char c) {
    return c == ' ' || (c >= '\t' && c <= '\r');
}

static inline __attribute__((always_inline)) void skip_whitespace_and_comments(
    const char *text, size_t text_len, size_t *pos) {
    for (;;) {
        while (parser_more(text, text_len, *pos) &&
               parser_space((unsigned char)text[*pos]))
            (*pos)++;
        if (parser_more(text, text_len, *pos) && text[*pos] == ';') {
            while (parser_more(text, text_len, *pos) && text[*pos] != '\n')
                (*pos)++;
        } else {
            break;
        }
    }
}

/* Brackets end a token only in list context. Index by byte so scanning
 * UTF-8 needs no locale lookup and never treats continuation bytes as space. */
static inline bool is_token_char_in(char c, bool in_list) {
    static const unsigned char delimiter[256] = {
        [0] = 2, [' '] = 2, ['\t'] = 2, ['\n'] = 2, ['\v'] = 2,
        ['\f'] = 2, ['\r'] = 2, ['('] = 2, [')'] = 2, [';'] = 2,
        ['"'] = 2, ['['] = 1, [']'] = 1,
    };
    if (g_universal_name_syntax_enabled && (c == '{' || c == '}')) return false;
    return delimiter[(unsigned char)c] < (in_list ? 1u : 2u);
}

static inline bool is_list_token_char(char c) {
    return is_token_char_in(c, true);
}

/* The bar alone, which marks a list's rest; a token may start with it. */
static bool parser_at_list_bar(const char *text, size_t text_len, size_t pos) {
    return text[pos] == '|' &&
        (!parser_more(text, text_len, pos + 1u) || !is_token_char_in(text[pos + 1u], true));
}

static bool namespace_segment_start_char(char c) {
    return isalpha((unsigned char)c) || c == '_';
}

static bool namespace_segment_char(char c) {
    return isalnum((unsigned char)c) || c == '-' || c == '_' || c == '!' || c == '?';
}

static bool namespace_token_has_file_extension(const char *tok) {
    const char *dot = strrchr(tok, '.');
    if (!dot || dot == tok || dot[1] == '\0') return false;
    const char *ext = dot + 1;
    return strcmp(ext, "metta") == 0 ||
           strcmp(ext, "mm2") == 0 ||
           strcmp(ext, "act") == 0;
}

static bool namespace_token_looks_qualified(const char *tok, char separator) {
    if (!tok || !*tok || tok[0] == separator || !strchr(tok, separator)) {
        return false;
    }

    bool at_segment_start = true;
    for (const char *p = tok; *p; p++) {
        if (*p == separator) {
            if (at_segment_start || p[1] == '\0' || p[1] == separator) {
                return false;
            }
            at_segment_start = true;
            continue;
        }
        if (at_segment_start) {
            if (!namespace_segment_start_char(*p)) {
                return false;
            }
            at_segment_start = false;
            continue;
        }
        if (!namespace_segment_char(*p)) {
            return false;
        }
    }
    return !at_segment_start;
}

static const char *parser_namespace_token(Arena *a, const char *tok) {
    if (!tok || !*tok || !strchr(tok, '.'))
        return tok;
    if (strchr(tok, '/') || tok[0] == '.' || namespace_token_has_file_extension(tok))
        return tok;
    if (!namespace_token_looks_qualified(tok, '.'))
        return tok;

    size_t len = strlen(tok);
    char *canonical = arena_alloc(a, len + 1);
    for (size_t i = 0; i < len; i++)
        canonical[i] = (tok[i] == '.') ? ':' : tok[i];
    canonical[len] = '\0';
    return canonical;
}

const char *parser_canonicalize_namespace_token(Arena *a, const char *tok) {
    return g_namespace_sugar_enabled ? parser_namespace_token(a, tok) : tok;
}

/* The shared body codec also serves str:unescape metta. Scanning the
 * enclosing quotes remains the reader's job. */
static size_t parser_decode_string_body(const char *text, size_t start,
                                        size_t end, char *buf) {
    size_t out = 0;
    while (start < end) {
        uint8_t decoded[4];
        size_t written;
        size_t consumed = cetta_string_literal_decode_unit(
            (const uint8_t *)text + start, end - start, decoded, &written);
        memcpy(buf + out, decoded, written);
        out += written;
        start += consumed;
    }
    buf[out] = '\0';
    return out;
}

bool parser_text_well_formed_n(const char *text, size_t text_len) {
    size_t depth = 0u;
    bool token_boundary = true;
    for (size_t i = 0; parser_more(text, text_len, i); i++) {
        if (g_raw_source_reader && token_boundary) {
            CettaRawSourceRegion region;
            CettaRawSourceStatus status = g_raw_source_reader->scan(
                (const uint8_t *)text, text_len, i, &region);
            if (status == CETTA_RAW_COMPLETE) { i = region.end - 1u; token_boundary = true; continue; }
            if (status != CETTA_RAW_NOT_PRESENT) return false;
        }
        if (text[i] == ';') {
            while (parser_more(text, text_len, i) && text[i] != '\n') i++;
            if (!parser_more(text, text_len, i)) break;
            token_boundary = true;
            continue;
        }
        if (text[i] == '"') {
            i++;
            while (parser_more(text, text_len, i) && text[i] != '"') {
                if (text[i] == '\\' && parser_more(text, text_len, i + 1)) i++;
                i++;
            }
            if (!parser_more(text, text_len, i)) return false;
            token_boundary = true;
            continue;
        }
        if (text[i] == '(') {
            if (depth == SIZE_MAX)
                return false;
            depth++;
            if (CETTA_PARSE_DEPTH_LIMIT >= 0 && depth > (size_t)CETTA_PARSE_DEPTH_LIMIT)
                return false;
            token_boundary = true;
            continue;
        }
        if (text[i] == ')') {
            if (!depth)
                return false;
            depth--;
        }
        token_boundary = parser_space((unsigned char)text[i]) || text[i] == '[' || text[i] == ']' || text[i] == ')';
    }
    return depth == 0;
}

bool parser_text_well_formed(const char *text) {
    return parser_text_well_formed_n(text, PARSER_TEXT_NUL_TERMINATED);
}

bool parser_rest_is_delimiters_n(const char *text, size_t text_len,
                                 size_t *pos) {
    skip_whitespace_and_comments(text, text_len, pos);
    return !parser_more(text, text_len, *pos);
}

bool parser_rest_is_delimiters(const char *text, size_t *pos) {
    return parser_rest_is_delimiters_n(text, PARSER_TEXT_NUL_TERMINATED, pos);
}

typedef struct {
    CettaSymbolIndex positions;
    SymbolId *spellings;
    VarId *ids;
    uint32_t len;
    uint32_t cap;
    NameKeyTable *name_keys;
    NameId *names;
    VarId *name_ids;
    uint32_t name_len;
    uint32_t name_cap;
} ParserVarScope;

struct ParserHostProjectionV1 {
    TermUniverse *universe;
    Arena scratch;
    ArenaMark scratch_root;
    ParserVarScope scope;
    bool form_active;
    bool namespace_sugar;
};

static void parser_var_scope_init(ParserVarScope *scope) {
    scope->positions = (CettaSymbolIndex){0};
    scope->spellings = NULL;
    scope->ids = NULL;
    scope->len = 0;
    scope->cap = 0;
    scope->name_keys = NULL;
    scope->names = NULL;
    scope->name_ids = NULL;
    scope->name_len = 0;
    scope->name_cap = 0;
}

static void parser_var_scope_free(ParserVarScope *scope) {
    int error = errno;
    cetta_symbol_index_free(&scope->positions);
    free(scope->spellings);
    free(scope->ids);
    name_key_table_delete(scope->name_keys);
    free(scope->names);
    free(scope->name_ids);
    scope->spellings = NULL;
    scope->ids = NULL;
    scope->len = 0;
    scope->cap = 0;
    scope->name_keys = NULL;
    scope->names = NULL;
    scope->name_ids = NULL;
    scope->name_len = 0;
    scope->name_cap = 0;
    errno = error;
}

static VarId parser_var_scope_id(ParserVarScope *scope, SymbolId spelling) {
    if (scope->positions.used) {
        size_t at = cetta_symbol_index_find(&scope->positions, spelling);
        if (at != SIZE_MAX)
            return scope->ids[at];
    } else {
        for (uint32_t i = 0; i < scope->len; i++) {
            if (scope->spellings[i] == spelling)
                return scope->ids[i];
        }
    }
    if (scope->len >= scope->cap) {
        uint32_t cap = scope->cap ? scope->cap * 2u : 8u;
        if (cap < scope->cap || !cetta_expr_len_mul_fits_size(cap, sizeof(*scope->spellings)) ||
            !cetta_expr_len_mul_fits_size(cap, sizeof(*scope->ids))) {
            errno = EOVERFLOW; return VAR_ID_NONE;
        }
        SymbolId *spellings = realloc(scope->spellings, sizeof(*spellings) * (size_t)cap);
        if (!spellings) return VAR_ID_NONE;
        scope->spellings = spellings;
        VarId *ids = realloc(scope->ids, sizeof(*ids) * (size_t)cap);
        if (!ids) return VAR_ID_NONE;
        scope->ids = ids;
        scope->cap = cap;
    }
    VarId id;
    if (!fresh_var_id_try(&id)) { errno = EOVERFLOW; return VAR_ID_NONE; }
    scope->spellings[scope->len] = spelling;
    scope->ids[scope->len] = id;
    scope->len++;
    /* Name allocation remains in source order. The table only accelerates
       repeated spellings and can always be dropped in favour of a scan. */
    if (scope->len == 16u + 1u || scope->positions.used) {
        int saved = errno;
        for (size_t i = scope->positions.used; i < scope->len; ++i) {
            if (!cetta_symbol_index_put(&scope->positions, scope->spellings[i], i)) {
                cetta_symbol_index_free(&scope->positions);
                errno = saved;
                break;
            }
        }
    }
    return id;
}

static bool parser_bare_dollar_is_variable(void) {
    return g_universal_name_syntax_enabled &&
           g_bare_dollar_mode != PARSER_BARE_DOLLAR_SYMBOL;
}

static VarId parser_bare_dollar_id(ParserVarScope *scope,
                                   SymbolId spelling) {
    if (g_bare_dollar_mode == PARSER_BARE_DOLLAR_SHARED_VARIABLE)
        return parser_var_scope_id(scope, spelling);
    VarId id;
    if (!fresh_var_id_try(&id)) { errno = EOVERFLOW; return VAR_ID_NONE; }
    return id;
}

static NameId parser_var_scope_name_key_id(ParserVarScope *scope,
                                           Atom *name_key) {
    if (!scope || !name_key) return NAME_ID_NONE;
    if (!scope->name_keys)
        scope->name_keys = name_key_table_new(32u);
    if (!scope->name_keys) return NAME_ID_NONE;
    return name_key_intern(scope->name_keys, name_key);
}

static VarId parser_var_scope_name_id(ParserVarScope *scope, Atom *name_key) {
    NameId name = parser_var_scope_name_key_id(scope, name_key);
    if (name == NAME_ID_NONE) return VAR_ID_NONE;
    if (CETTA_UNIVERSAL_NAME_MUTATION == 1 && scope->name_len > 0u)
        return scope->name_ids[0];
    for (uint32_t i = 0; i < scope->name_len; i++) {
#if CETTA_SYNTAX_NOTATION_MUTATION != 6
        if (scope->names[i] == name)
            return scope->name_ids[i];
#endif
    }
    if (scope->name_len >= scope->name_cap) {
        uint32_t cap = scope->name_cap ? scope->name_cap * 2u : 8u;
        if (cap < scope->name_cap || !cetta_expr_len_mul_fits_size(cap, sizeof(*scope->names)) ||
            !cetta_expr_len_mul_fits_size(cap, sizeof(*scope->name_ids))) {
            errno = EOVERFLOW; return VAR_ID_NONE;
        }
        NameId *names = realloc(scope->names, sizeof(*names) * (size_t)cap);
        if (!names) return VAR_ID_NONE;
        scope->names = names;
        VarId *ids = realloc(scope->name_ids, sizeof(*ids) * (size_t)cap);
        if (!ids) return VAR_ID_NONE;
        scope->name_ids = ids;
        scope->name_cap = cap;
    }
    VarId id;
    if (!fresh_var_id_try(&id)) { errno = EOVERFLOW; return VAR_ID_NONE; }
    scope->names[scope->name_len] = name;
    scope->name_ids[scope->name_len] = id;
    scope->name_len++;
    return id;
}

static bool parser_quote_payload(Atom *form, Atom **payload_out) {
    if (payload_out) *payload_out = NULL;
    if (!form || form->kind != ATOM_EXPR || form->expr.len != 2u ||
        !atom_is_symbol_id(form->expr.elems[0], g_builtin_syms.quote)) {
        return false;
    }
    if (payload_out) *payload_out = form->expr.elems[1];
    return true;
}

/* The long forms preserve the two existing identity tiers:
   (syn:var x) / (syn:ref x) use legacy symbol spellings, while
   (syn:var (quote e)) / (syn:ref (quote e)) use closed structural names.
   (syn:exec e) remains data for the loader, but its arity is checked here.
   syn:syntactic-equal lowers to noreduce-eq so both names have exactly one
   evaluation-control implementation. */
static Atom *parser_lower_syn_expression(Arena *a, Atom *expr,
                                         ParserVarScope *scope) {
    if (!g_universal_name_syntax_enabled || !expr ||
        expr->kind != ATOM_EXPR || expr->expr.len == 0u ||
        expr->expr.elems[0]->kind != ATOM_SYMBOL) {
        return expr;
    }

    SymbolId head = atom_symbol_current_id(expr->expr.elems[0]);
    bool is_var = parser_symbol_is_syntax_form(head, PARSER_SYNTAX_VAR);
    bool is_ref = parser_symbol_is_syntax_form(head, PARSER_SYNTAX_REF);
    bool is_exec = parser_symbol_is_syntax_form(head, PARSER_SYNTAX_EXEC);
    bool is_syntactic_equal =
        symbol_eq_cstr(g_symbols, head, "syn:syntactic-equal");
    if (!is_var && !is_ref && !is_exec && !is_syntactic_equal)
        return expr;
    if (is_exec)
        return expr->expr.len == 2u ? expr : NULL;
    if (is_syntactic_equal) {
        if (expr->expr.len != 3u)
            return NULL;
        return atom_expr3(a, atom_symbol(a, "noreduce-eq"),
                          expr->expr.elems[1], expr->expr.elems[2]);
    }
    if (expr->expr.len != 2u)
        return NULL;

    Atom *arg = expr->expr.elems[1];
    if (is_var) {
        if (arg->kind == ATOM_SYMBOL) {
            VarId id = parser_var_scope_id(scope, atom_symbol_current_id(arg));
            return var_id_is_none(id) ? NULL : atom_var_with_spelling(a, atom_symbol_current_id(arg), id);
        }
        Atom *key = NULL;
        if (parser_quote_payload(arg, &key)) {
            VarId id = parser_var_scope_name_id(scope, key);
            if (!var_id_is_none(id))
                return atom_var_with_name_key(a, key, id);
        }
        return NULL;
    }

    if (is_ref) {
        if (arg->kind == ATOM_SYMBOL) {
            const char *name = atom_name_cstr(arg);
            size_t len = strlen(name);
            char *legacy = arena_alloc(a, len + 2u);
            legacy[0] = '&';
            memcpy(legacy + 1u, name, len + 1u);
            return parser_symbol_token(a, legacy);
        }
        Atom *key = NULL;
        if (parser_quote_payload(arg, &key) &&
            parser_var_scope_name_key_id(scope, key) != NAME_ID_NONE) {
            return atom_expr2(
                a, atom_symbol(a, "resolve-name"), arg);
        }
        return NULL;
    }
    return NULL;
}

static bool parser_quote_payload_id(const TermUniverse *universe, AtomId form,
                                    AtomId *payload_out) {
    if (payload_out) *payload_out = CETTA_ATOM_ID_NONE;
    if (tu_kind(universe, form) != ATOM_EXPR ||
        tu_arity(universe, form) != 2u) {
        return false;
    }
    AtomId head = tu_child(universe, form, 0u);
    if (tu_kind(universe, head) != ATOM_SYMBOL ||
        tu_sym(universe, head) != g_builtin_syms.quote) {
        return false;
    }
    if (payload_out) *payload_out = tu_child(universe, form, 1u);
    return true;
}

typedef enum {
    PARSER_SYN_LOWER_NOT_FORM,
    PARSER_SYN_LOWER_OK,
    PARSER_SYN_LOWER_INVALID,
} ParserSynLowerStatus;

static ParserSynLowerStatus parser_lower_syn_expression_id(
    TermUniverse *universe, Arena *scratch, const AtomId *children,
    CettaExprLen arity, ParserVarScope *scope, AtomId *lowered_out) {
    if (lowered_out) *lowered_out = CETTA_ATOM_ID_NONE;
    if (!g_universal_name_syntax_enabled || arity == 0u ||
        tu_kind(universe, children[0]) != ATOM_SYMBOL) {
        return PARSER_SYN_LOWER_NOT_FORM;
    }

    SymbolId head = tu_sym(universe, children[0]);
    bool is_var = parser_symbol_is_syntax_form(head, PARSER_SYNTAX_VAR);
    bool is_ref = parser_symbol_is_syntax_form(head, PARSER_SYNTAX_REF);
    bool is_exec = parser_symbol_is_syntax_form(head, PARSER_SYNTAX_EXEC);
    bool is_syntactic_equal =
        symbol_eq_cstr(g_symbols, head, "syn:syntactic-equal");
    if (!is_var && !is_ref && !is_exec && !is_syntactic_equal)
        return PARSER_SYN_LOWER_NOT_FORM;
    if (is_exec) {
        if (arity != 2u)
            return PARSER_SYN_LOWER_INVALID;
        if (lowered_out)
            *lowered_out = tu_expr_from_ids(universe, children, arity);
        return PARSER_SYN_LOWER_OK;
    }
    if (is_syntactic_equal) {
        if (arity != 3u)
            return PARSER_SYN_LOWER_INVALID;
        AtomId syntax_children[3] = {
            tu_intern_symbol(
                universe, symbol_intern_cstr(g_symbols, "noreduce-eq")),
            children[1], children[2],
        };
        if (lowered_out)
            *lowered_out = tu_expr_from_ids(universe, syntax_children, 3u);
        return PARSER_SYN_LOWER_OK;
    }
    if (arity != 2u)
        return PARSER_SYN_LOWER_INVALID;

    AtomId arg = children[1];
    if (is_var) {
        if (tu_kind(universe, arg) == ATOM_SYMBOL) {
            SymbolId spelling = tu_sym(universe, arg);
            VarId id = parser_var_scope_id(scope, spelling);
            if (var_id_is_none(id))
                return PARSER_SYN_LOWER_INVALID;
            if (lowered_out)
                *lowered_out = tu_intern_var(universe, spelling, id);
            return PARSER_SYN_LOWER_OK;
        }
        AtomId key_id = CETTA_ATOM_ID_NONE;
        if (parser_quote_payload_id(universe, arg, &key_id)) {
            Atom *key = term_universe_copy_atom(universe, scratch, key_id);
            VarId id = key ? parser_var_scope_name_id(scope, key) : VAR_ID_NONE;
            if (!var_id_is_none(id)) {
                if (lowered_out)
                    *lowered_out = tu_intern_named_var(universe, key_id, id);
                return PARSER_SYN_LOWER_OK;
            }
        }
        return PARSER_SYN_LOWER_INVALID;
    }

    if (is_ref) {
        if (tu_kind(universe, arg) == ATOM_SYMBOL) {
            const char *name = atom_symbol_bytes(term_universe_get_atom(universe, arg));
            size_t len = strlen(name);
            char *legacy = arena_alloc(scratch, len + 2u);
            legacy[0] = '&';
            memcpy(legacy + 1u, name, len + 1u);
            if (lowered_out) {
                *lowered_out = tu_intern_symbol(
                    universe, symbol_intern_cstr(g_symbols, legacy));
            }
            return PARSER_SYN_LOWER_OK;
        }
        AtomId key_id = CETTA_ATOM_ID_NONE;
        if (parser_quote_payload_id(universe, arg, &key_id)) {
            Atom *key = term_universe_copy_atom(universe, scratch, key_id);
            if (key && parser_var_scope_name_key_id(scope, key) != NAME_ID_NONE) {
                AtomId head_id = tu_intern_symbol(
                    universe, symbol_intern_cstr(g_symbols, "resolve-name"));
                AtomId ref_children[2] = {head_id, arg};
                if (lowered_out)
                    *lowered_out = tu_expr_from_ids(universe, ref_children, 2u);
                return PARSER_SYN_LOWER_OK;
            }
        }
        return PARSER_SYN_LOWER_INVALID;
    }
    return PARSER_SYN_LOWER_INVALID;
}

typedef enum {
    PARSER_NAMED_LITERAL_NONE,
    PARSER_NAMED_LITERAL_TRUE,
    PARSER_NAMED_LITERAL_FALSE,
    PARSER_NAMED_LITERAL_PI,
    PARSER_NAMED_LITERAL_EXP,
} ParserNamedLiteral;

/* Both readers classify the same bounded token before selecting their atom
 * or universe representation. The lexer already supplies its exact length. */
static ParserNamedLiteral parser_named_literal(const char *token, size_t length) {
    switch (length) {
    case 2u:
        if (memcmp(token, "PI", 2u) == 0)
            return PARSER_NAMED_LITERAL_PI;
        break;
    case 3u:
        if (memcmp(token, "EXP", 3u) == 0)
            return PARSER_NAMED_LITERAL_EXP;
        break;
    case 4u:
        if (memcmp(token, "True", 4u) == 0)
            return PARSER_NAMED_LITERAL_TRUE;
        break;
    case 5u:
        if (memcmp(token, "False", 5u) == 0)
            return PARSER_NAMED_LITERAL_FALSE;
        break;
    }
    return PARSER_NAMED_LITERAL_NONE;
}

typedef struct {
    bool rational_literals;
    bool namespace_sugar;
    uint8_t he_numbers;
} ParserWordPolicy;

/* The value of a decimal digit of any script, or -1.  Unicode encodes each
 * set of decimal digits as ten consecutive code points from zero, so a
 * digit's value is its distance from the start of its run, modulo ten. */
static int parser_decimal_digit_value(uint32_t code) {
    if (code < 0x80u)
        return code >= '0' && code <= '9' ? (int)(code - '0') : -1;
    size_t low = 0u, high = CETTA_UNICODE_CATEGORY15_RUNS;
    while (high - low > 1u) {
        size_t middle = low + (high - low) / 2u;
        if (cetta_unicode_category15_starts[middle] <= code) low = middle;
        else high = middle;
    }
    const char *category =
        cetta_unicode_category15_names[cetta_unicode_category15_values[low]];
    if (category[0] != 'N' || category[1] != 'd')
        return -1;
    return (int)((code - cetta_unicode_category15_starts[low]) % 10u);
}

typedef enum {
    PARSER_HE_WORD_SYMBOL,
    PARSER_HE_WORD_INTEGER,
    PARSER_HE_WORD_FLOAT,
} ParserHeWordShape;

/* The end of the run of decimal digits of any script at tok[at..]. */
static size_t parser_skip_decimal_digits(const char *tok, size_t length, size_t at) {
    while (at < length) {
        uint32_t code, width;
        if (!cetta_utf8_decode_one((const uint8_t *)tok, length, at, &code, &width) ||
            parser_decimal_digit_value(code) < 0)
            break;
        at += width;
    }
    return at;
}

/* [+-]?[0-9]+[eE][+-]?[0-9]+: a float with an exponent and no fraction. */
static bool parser_ascii_exponent_float(const char *tok) {
    const char *at = tok;
    if (*at == '+' || *at == '-')
        at++;
    const char *start = at;
    while (*at >= '0' && *at <= '9')
        at++;
    if (at == start || (*at != 'e' && *at != 'E'))
        return false;
    at++;
    if (*at == '+' || *at == '-')
        at++;
    start = at;
    while (*at >= '0' && *at <= '9')
        at++;
    return at != start && *at == '\0';
}

/* What HE's grammar reads `tok` as: [+-]?\d+ an integer, [+-]?\d+\.\d+ or
 * [+-]?\d+(\.\d+)?[eE][+-]?\d+ a float, anything else a symbol. */
static ParserHeWordShape parser_he_number_shape(const char *tok, size_t length) {
    size_t at = 0u;
    if (at < length && (tok[at] == '+' || tok[at] == '-'))
        at++;
    size_t digits = parser_skip_decimal_digits(tok, length, at);
    if (digits == at)
        return PARSER_HE_WORD_SYMBOL;
    at = digits;
    if (at == length)
        return PARSER_HE_WORD_INTEGER;
    if (tok[at] == '.') {
        digits = parser_skip_decimal_digits(tok, length, at + 1u);
        if (digits == at + 1u)
            return PARSER_HE_WORD_SYMBOL;
        at = digits;
        if (at == length)
            return PARSER_HE_WORD_FLOAT;
    }
    if (tok[at] != 'e' && tok[at] != 'E')
        return PARSER_HE_WORD_SYMBOL;
    at++;
    if (at < length && (tok[at] == '+' || tok[at] == '-'))
        at++;
    digits = parser_skip_decimal_digits(tok, length, at);
    return digits != at && digits == length ? PARSER_HE_WORD_FLOAT
                                            : PARSER_HE_WORD_SYMBOL;
}

/* A token with its decimal digits spelled in ASCII; signs and every other
 * character stay as written.  The token itself when it is ASCII. */
static const char *parser_ascii_decimal_digits(Arena *a, const char *tok,
                                               size_t length) {
    size_t i = 0u;
    while (i < length && (unsigned char)tok[i] < 0x80u)
        i++;
    if (i == length)
        return tok;
    char *out = arena_alloc(a, length + 1u);
    if (!out)
        return tok;
    size_t used = 0u;
    for (i = 0u; i < length;) {
        uint32_t code, width;
        if (!cetta_utf8_decode_one((const uint8_t *)tok, length, i, &code, &width))
            return tok;
        int value = parser_decimal_digit_value(code);
        if (value >= 0 && code >= 0x80u) {
            out[used++] = (char)('0' + value);
        } else {
            memcpy(out + used, tok + i, width);
            used += width;
        }
        i += width;
    }
    out[used] = '\0';
    return out;
}

/* A NULL universe selects arena construction; otherwise the word is born
 * directly in that universe. Neither target renders or reparses a value. */
typedef union {
    Atom *atom;
    AtomId id;
} ParserWordValue;

__attribute__((always_inline))
static inline ParserWordValue parser_word_bool(Arena *a, TermUniverse *universe,
                                       bool value) {
    return universe ? (ParserWordValue){.id = tu_intern_bool(universe, value)}
                    : (ParserWordValue){.atom = atom_bool(a, value)};
}

__attribute__((always_inline))
static inline ParserWordValue parser_word_int(Arena *a, TermUniverse *universe,
                                      int64_t value) {
    return universe ? (ParserWordValue){.id = tu_intern_int(universe, value)}
                    : (ParserWordValue){.atom = atom_int(a, value)};
}

__attribute__((always_inline))
static inline ParserWordValue parser_word_float(Arena *a, TermUniverse *universe,
                                        double value) {
    return universe ? (ParserWordValue){.id = tu_intern_float(universe, value)}
                    : (ParserWordValue){.atom = atom_float(a, value)};
}

__attribute__((always_inline))
static inline ParserWordValue parser_word_exact(Arena *a, TermUniverse *universe,
                                        const char *tok, bool rational) {
    if (universe) {
        return (ParserWordValue){.id = rational
            ? tu_intern_rational(universe, tok)
            : tu_intern_bigint(universe, tok)};
    }
    return (ParserWordValue){.atom = rational ? atom_rational(a, tok)
                                            : atom_bigint(a, tok)};
}

__attribute__((always_inline))
static inline ParserWordValue parser_word_symbol(Arena *a, TermUniverse *universe,
        const char *token, bool namespace_sugar) {
    const char *canonical = namespace_sugar ? parser_namespace_token(a, token) : token;
    if (!universe)
        return (ParserWordValue){.atom = parser_symbol_token(a, canonical)};
    SymbolId spelling = symbol_try_intern_cstr(g_symbols, canonical);
    if (spelling == SYMBOL_ID_NONE)
        return universe ? (ParserWordValue){.id = CETTA_ATOM_ID_NONE}
                        : (ParserWordValue){.atom = NULL};
    return universe ? (ParserWordValue){.id = tu_intern_symbol(universe, spelling)}
                    : (ParserWordValue){.atom = atom_symbol_id(a, spelling)};
}

/* A word under HE's grammar. HE's numbers are 64-bit integers and floats,
 * read from ASCII digits (HE-fixed spells another script's digits in ASCII
 * first). A number HE cannot represent fails the read, as HE's parser
 * fails. */
static inline __attribute__((always_inline)) ParserWordValue parser_ground_he_word(
    Arena *a, TermUniverse *universe, const char *tok, size_t length,
    ParserWordPolicy policy) {
    ParserHeWordShape shape = parser_he_number_shape(tok, length);
    if (shape == PARSER_HE_WORD_SYMBOL)
        return parser_word_symbol(a, universe, tok, policy.namespace_sugar);
    const char *ascii = parser_ascii_decimal_digits(a, tok, length);
    ParserWordValue unread = universe
        ? (ParserWordValue){.id = CETTA_ATOM_ID_NONE}
        : (ParserWordValue){.atom = NULL};
    if (ascii != tok && !(policy.he_numbers & PARSER_HE_FIXED_NUMBERS))
        return unread;
    char *end;
    errno = 0;
    if (shape == PARSER_HE_WORD_INTEGER) {
        long long value = strtoll(ascii, &end, 10);
        if (*end == '\0' && errno == 0)
            return parser_word_int(a, universe, (int64_t)value);
        if (*end == '\0' && errno == ERANGE &&
            (policy.he_numbers & PARSER_HE_FIXED_NUMBERS))
            return parser_word_exact(a, universe, ascii, false);
        return unread;
    }
    /* A float out of range is infinite or zero, as HE reads it. */
    double value = strtod(ascii, &end);
    return *end == '\0' ? parser_word_float(a, universe, value) : unread;
}

/* The HE word path kept out of line, which other readers never take: one
 * copy for each target, so that a reader of atoms alone, as the
 * parser-only tools are, needs no term-universe constructor. */
static __attribute__((noinline)) ParserWordValue parser_ground_he_atom(
    Arena *a, const char *tok, size_t length, ParserWordPolicy policy) {
    return parser_ground_he_word(a, NULL, tok, length, policy);
}

static __attribute__((noinline)) ParserWordValue parser_ground_he_id(
    Arena *a, TermUniverse *universe, const char *tok, size_t length,
    ParserWordPolicy policy) {
    return parser_ground_he_word(a, universe, tok, length, policy);
}

/* The shared word-grounding decision path. Delimiters, strings, variable
 * identity and token bindings belong to the surrounding reader. Inline the
 * target dispatch so parser-only bootstrap tools retain arena construction
 * without acquiring term-universe constructor dependencies. */
__attribute__((always_inline))
static inline ParserWordValue parser_ground_word(Arena *a, TermUniverse *universe,
                                          const char *tok, size_t length,
                                          ParserWordPolicy policy) {
    if (!a || !tok || !*tok) {
        return universe ? (ParserWordValue){.id = CETTA_ATOM_ID_NONE}
                        : (ParserWordValue){.atom = NULL};
    }
    if (g_petta_scalar_policy) {
        if (length == 4u && !memcmp(tok, "True", 4u))
            return universe ? (ParserWordValue){.id = tu_intern_symbol(universe, symbol_intern_cstr(g_symbols, "true"))}
                            : (ParserWordValue){.atom = atom_symbol(a, "true")};
        if (length == 5u && !memcmp(tok, "False", 5u))
            return universe ? (ParserWordValue){.id = tu_intern_symbol(universe, symbol_intern_cstr(g_symbols, "false"))}
                            : (ParserWordValue){.atom = atom_symbol(a, "false")};
        if (universe && cetta_petta_number_parse_id) {
            AtomId number = cetta_petta_number_parse_id(universe, (const uint8_t *)tok,
                length, CETTA_PETTA_NUMBER_SOURCE_TOKEN);
            if (number != CETTA_ATOM_ID_NONE) return (ParserWordValue){.id = number};
        } else if (!universe && cetta_petta_number_parse_atom) {
            Atom *number = cetta_petta_number_parse_atom(a, (const uint8_t *)tok,
                length, CETTA_PETTA_NUMBER_SOURCE_TOKEN);
            if (number) return (ParserWordValue){.atom = number};
        }
        return parser_word_symbol(a, universe, tok, policy.namespace_sugar);
    }
    switch (parser_named_literal(tok, length)) {
    case PARSER_NAMED_LITERAL_TRUE: return parser_word_bool(a, universe, true);
    case PARSER_NAMED_LITERAL_FALSE: return parser_word_bool(a, universe, false);
    case PARSER_NAMED_LITERAL_PI: return parser_word_float(a, universe, M_PI);
    case PARSER_NAMED_LITERAL_EXP: return parser_word_float(a, universe, M_E);
    case PARSER_NAMED_LITERAL_NONE: break;
    }

    /* The named constants above are the only numbers beginning with an
     * ASCII letter. Keep identifiers out of the numeric readers. Non-ASCII
     * initial bytes may start a decimal digit in the HE grammar. */
    unsigned char initial = (unsigned char)tok[0];
    if ((initial >= 'a' && initial <= 'z') || (initial >= 'A' && initial <= 'Z'))
        return parser_word_symbol(a, universe, tok, policy.namespace_sugar);

    /* Every unsigned decimal word of at most 18 digits fits in int64_t.
     * Recognize it once for both HE readers. Mixed scripts, signs, suffixes
     * and longer words still go through the selected grammar below. */
    if (length <= 18u && initial >= '0' && initial <= '9') {
        int64_t value = initial - '0';
        size_t at = 1u;
        while (at < length && tok[at] >= '0' && tok[at] <= '9')
            value = value * 10 + (tok[at++] - '0');
        if (at == length) return parser_word_int(a, universe, value);
    }

    if (policy.he_numbers & PARSER_HE_NUMBERS)
        return universe ? parser_ground_he_id(a, universe, tok, length, policy)
                        : parser_ground_he_atom(a, tok, length, policy);

    const char *number = tok;
    char *endp;
    errno = 0;
    long long val = strtoll(number, &endp, 10);
    if (*endp == '\0' && errno == 0)
        return parser_word_int(a, universe, (int64_t)val);

    bool has_dot = strchr(number, '.') != NULL;
    if (!has_dot) {
        /* HE also reads a float written with an exponent and no fraction,
         * such as 1e300 or 2E-3; strtod alone would also take words such
         * as inf or nan, so the shape is checked first. */
        if ((policy.he_numbers & PARSER_HE_EXPONENTS) &&
            (*endp == 'e' || *endp == 'E') && parser_ascii_exponent_float(number)) {
            char *fendp;
            double fval = strtod(number, &fendp);
            if (*fendp == '\0')
                return parser_word_float(a, universe, fval);
        }
        if (policy.rational_literals && strchr(number, '/')) {
            ParserWordValue rational = parser_word_exact(a, universe, number, true);
            if (universe ? rational.id != CETTA_ATOM_ID_NONE
                         : rational.atom != NULL)
                return rational;
        }
        char *canonical = cetta_bigint_canonicalize_owned(number);
        if (canonical) {
            free(canonical);
            return parser_word_exact(a, universe, number, false);
        }
    } else {
        char *fendp;
        /* Preserve the dot requirement and accept the nearest float even
         * when strtod reports ERANGE (zero, subnormal or infinity). */
        double fval = strtod(number, &fendp);
        if (*fendp == '\0')
            return parser_word_float(a, universe, fval);
    }

    return parser_word_symbol(a, universe, tok, policy.namespace_sugar);
}

static AtomId parser_project_word_id(TermUniverse *universe, Arena *scratch,
                                     const char *tok, size_t length,
                                     bool namespace_sugar) {
    if (!universe)
        return CETTA_ATOM_ID_NONE;
    ParserWordPolicy policy = {g_rational_literals_enabled, namespace_sugar,
                               g_he_numbers};
    return parser_ground_word(scratch, universe, tok, length, policy).id;
}

ParserHostProjectionV1 *parser_host_projection_v1_new(
    TermUniverse *universe) {
    ParserHostProjectionV1 *projection;

    if (!universe || !g_symbols)
        return NULL;
    projection = calloc(1u, sizeof(*projection));
    if (!projection)
        return NULL;
    projection->universe = universe;
    projection->namespace_sugar = g_namespace_sugar_enabled;
    arena_init(&projection->scratch);
    arena_set_hashcons(&projection->scratch, NULL);
    /* The root mark holds the first block, so starting a form keeps it
     * instead of claiming a block for every form. */
    arena_reserve(&projection->scratch, 1u);
    projection->scratch_root = arena_mark(&projection->scratch);
    parser_var_scope_init(&projection->scope);
    return projection;
}

void parser_host_projection_v1_set_namespace_sugar(
    ParserHostProjectionV1 *projection, bool enabled) {
    if (projection)
        projection->namespace_sugar = enabled;
}

void parser_host_projection_v1_free(ParserHostProjectionV1 *projection) {
    if (!projection)
        return;
    parser_var_scope_free(&projection->scope);
    arena_free(&projection->scratch);
    free(projection);
}

bool parser_host_projection_v1_begin_form(
    ParserHostProjectionV1 *projection) {
    if (!projection || !projection->universe || !g_symbols)
        return false;
    parser_var_scope_free(&projection->scope);
    parser_var_scope_init(&projection->scope);
    arena_reset(&projection->scratch, projection->scratch_root);
    projection->form_active = true;
    return true;
}

static char *parser_host_projection_v1_cstr(
    ParserHostProjectionV1 *projection, const uint8_t *bytes, size_t len,
    bool require_nonempty) {
    char *text;

    if (!projection || !projection->form_active ||
        (require_nonempty && len == 0u) || (len > 0u && !bytes) ||
        (len > 0u && memchr(bytes, '\0', len))) {
        return NULL;
    }
    text = arena_alloc(&projection->scratch, len + 1u);
    if (!text) return NULL;
    if (len > 0u)
        memcpy(text, bytes, len);
    text[len] = '\0';
    return text;
}

AtomId parser_host_projection_v1_word_bytes(
    ParserHostProjectionV1 *projection, const uint8_t *bytes, size_t len) {
    char *text = parser_host_projection_v1_cstr(
        projection, bytes, len, true);
    return text ? parser_project_word_id(
                      projection->universe, &projection->scratch, text, len,
                      projection->namespace_sugar)
                : CETTA_ATOM_ID_NONE;
}

AtomId parser_host_projection_v1_variable_bytes(
    ParserHostProjectionV1 *projection, const uint8_t *bytes, size_t len) {
    char *text = parser_host_projection_v1_cstr(
        projection, bytes, len, true);
    const char *canonical;
    SymbolId spelling;

    if (!text)
        return CETTA_ATOM_ID_NONE;
    canonical = projection->namespace_sugar
        ? parser_namespace_token(&projection->scratch, text) : text;
    spelling = symbol_try_intern_cstr(g_symbols, canonical);
    if (spelling == SYMBOL_ID_NONE) return CETTA_ATOM_ID_NONE;
    VarId id = parser_var_scope_id(&projection->scope, spelling);
    return var_id_is_none(id) ? CETTA_ATOM_ID_NONE
        : tu_intern_var(projection->universe, spelling, id);
}

AtomId parser_host_projection_v1_anonymous_variable(
    ParserHostProjectionV1 *projection) {
    SymbolId spelling;
    if (!projection || !projection->form_active || !projection->universe ||
        !g_symbols) {
        return CETTA_ATOM_ID_NONE;
    }
    spelling = symbol_intern_cstr(g_symbols, "");
    VarId id;
    if (!fresh_var_id_try(&id)) { errno = EOVERFLOW; return CETTA_ATOM_ID_NONE; }
    return tu_intern_var(projection->universe, spelling, id);
}

/* A string keeps its bytes exactly, embedded NUL included; words and
 * variables are symbols and cannot hold NUL. */
AtomId parser_host_projection_v1_string_bytes(
    ParserHostProjectionV1 *projection, const uint8_t *bytes, size_t len) {
    if (!projection || !projection->form_active || (len > 0u && !bytes))
        return CETTA_ATOM_ID_NONE;
    return tu_intern_string_n(projection->universe,
                              len > 0u ? (const char *)bytes : "", len);
}

AtomId parser_host_projection_v1_expression(
    ParserHostProjectionV1 *projection, const AtomId *children,
    CettaExprLen arity) {
    AtomId result = CETTA_ATOM_ID_NONE;
    ParserSynLowerStatus lowered;

    if (!projection || !projection->form_active ||
        (arity > 0u && !children)) {
        return CETTA_ATOM_ID_NONE;
    }
    lowered = parser_lower_syn_expression_id(
        projection->universe, &projection->scratch, children, arity,
        &projection->scope, &result);
    if (lowered == PARSER_SYN_LOWER_NOT_FORM)
        return tu_expr_from_ids(projection->universe, children, arity);
    if (lowered == PARSER_SYN_LOWER_INVALID)
        return CETTA_ATOM_ID_NONE;
    return result;
}

AtomId parser_host_projection_v1_list(
    ParserHostProjectionV1 *projection, const AtomId *elems,
    CettaExprLen elem_len, AtomId rest) {
    if (!projection || !projection->form_active)
        return CETTA_ATOM_ID_NONE;
    return tu_list_from_ids(projection->universe, elems, elem_len, rest);
}

AtomId parser_host_projection_v1_braces(
    ParserHostProjectionV1 *projection, const AtomId *children,
    CettaExprLen child_len) {
    if (!projection || !projection->form_active)
        return CETTA_ATOM_ID_NONE;
    return tu_braces_from_ids(projection->universe, children, child_len);
}

static AtomId parser_project_atom_leaf(ParserHostProjectionV1 *projection, Atom *atom) {
    switch (atom->kind) {
    case ATOM_SYMBOL: {
        const char *bytes = atom_symbol_bytes(atom);
        size_t len = atom_symbol_length(atom);
        return parser_host_projection_v1_word_bytes(
            projection, (const uint8_t *)bytes, len);
    }
    case ATOM_VAR: {
        const char *bytes = atom_symbol_bytes(atom);
        size_t len = atom_symbol_length(atom);
        return len == 0u
                   ? parser_host_projection_v1_anonymous_variable(projection)
                   : parser_host_projection_v1_variable_bytes(
                         projection, (const uint8_t *)bytes, len);
    }
    case ATOM_GROUNDED:
        return term_universe_store_atom_id(
            projection->universe, &projection->scratch, atom);
    case ATOM_EXPR: break;
    }
    return CETTA_ATOM_ID_NONE;
}

typedef struct {
    Atom *source;
    AtomId *children;
    CettaExprIndex next;
    int depth;
} ParserProjectionFrame;

static AtomId parser_project_atom_id_scoped(
    ParserHostProjectionV1 *projection, Atom *atom, int depth) {
    ParserProjectionFrame inline_frames[32];
    ParserProjectionFrame *frames = inline_frames;
    size_t len = 0u, cap = sizeof inline_frames / sizeof inline_frames[0];
    AtomId result = CETTA_ATOM_ID_NONE;
    if (!projection || parser_walk_syntax(atom, depth, NULL, NULL) != ATOM_WALK_DONE)
        return result;
    for (;;) {
        if (!atom || depth == 0)
            goto fail;
        if (atom->kind != ATOM_EXPR) {
            result = parser_project_atom_leaf(projection, atom);
        } else if (!atom->expr.len) {
            result = parser_host_projection_v1_expression(projection, NULL, 0u);
        } else {
            if (len == cap) {
                if (cap > SIZE_MAX / 2u || cap * 2u > SIZE_MAX / sizeof(*frames))
                    goto fail;
                size_t next_cap = cap * 2u;
                ParserProjectionFrame *next = frames == inline_frames
                    ? malloc(sizeof(*next) * next_cap)
                    : realloc(frames, sizeof(*next) * next_cap);
                if (!next)
                    goto fail;
                if (frames == inline_frames)
                    memcpy(next, inline_frames, sizeof(*next) * len);
                frames = next;
                cap = next_cap;
            }
            if (!cetta_expr_len_mul_fits_size(atom->expr.len, sizeof(AtomId)))
                goto fail;
            AtomId *children = malloc(sizeof(*children) * (size_t)atom->expr.len);
            if (!children)
                goto fail;
            frames[len++] = (ParserProjectionFrame){atom, children, 0u, depth};
            atom = atom->expr.elems[0];
            depth = parser_child_depth(depth);
            continue;
        }
        if (result == CETTA_ATOM_ID_NONE)
            goto fail;
        while (len) {
            ParserProjectionFrame *frame = &frames[len - 1u];
            frame->children[frame->next++] = result;
            if (frame->next < frame->source->expr.len) {
                atom = frame->source->expr.elems[frame->next];
                depth = parser_child_depth(frame->depth);
                break;
            }
            result = parser_host_projection_v1_expression(
                projection, frame->children, frame->source->expr.len);
            free(frame->children);
            len--;
            if (result == CETTA_ATOM_ID_NONE)
                goto fail;
        }
        if (!len)
            break;
    }
    if (frames != inline_frames)
        free(frames);
    return result;

fail:
    while (len)
        free(frames[--len].children);
    if (frames != inline_frames)
        free(frames);
    return CETTA_ATOM_ID_NONE;
}

bool parser_project_document_ids(Atom *const *atoms, uint32_t atom_len,
                                 TermUniverse *universe, AtomId **out_ids) {
    ParserHostProjectionV1 *projection = NULL;
    AtomId *ids = NULL;

    if (!out_ids)
        return false;
    *out_ids = NULL;
    if (!universe || (atom_len > 0u && !atoms))
        return false;
    if (atom_len > 0u) {
        ids = cetta_malloc(sizeof(*ids) * (size_t)atom_len);
        if (!ids)
            return false;
    }
    projection = parser_host_projection_v1_new(universe);
    if (!projection) {
        free(ids);
        return false;
    }
    for (uint32_t index = 0u; index < atom_len; index++) {
        if (!parser_host_projection_v1_begin_form(projection)) {
            free(ids);
            parser_host_projection_v1_free(projection);
            return false;
        }
        ids[index] = parser_project_atom_id_scoped(
            projection, atoms[index], CETTA_PARSE_DEPTH_LIMIT);
        if (ids[index] == CETTA_ATOM_ID_NONE) {
            free(ids);
            parser_host_projection_v1_free(projection);
            return false;
        }
    }
    parser_host_projection_v1_free(projection);
    *out_ids = ids;
    return true;
}

/* ── Parse a single token or expression ─────────────────────────────────── */

/* Prime's reader: a bracket or brace touching the end of a term is a
 * meta-argument, T[...] or T{...}, read as the wrapper (meta T [...]) or
 * (meta T {...}); they apply left to right, and a prefix binds tighter, so
 * @(f $x)[$x := @a] wraps the code @(f $x).  The reader gives no head a
 * meaning (the core reads [k := v] on code as substitution, and {...} on a
 * scope-forming construct as its crossing set).  Inside a touching bracket
 * `:=` is a word; with layout before it, `[` opens a list, in which `:=` is
 * refused, so the one-space slip is caught.  Brackets and braces end
 * tokens. */
static bool parser_at_binding_mark(const char *text, size_t text_len,
                                   size_t pos) {
    return parser_more(text, text_len, pos) && text[pos] == ':' &&
           parser_more(text, text_len, pos + 1u) && text[pos + 1u] == '=' &&
           !(parser_more(text, text_len, pos + 2u) &&
             is_list_token_char(text[pos + 2u]));
}

static inline __attribute__((always_inline)) Atom *parser_read_word_atom(
    Arena *a, char *tok, size_t len, ParserVarScope *scope) {
    /* Prime's bare `$` is a fresh anonymous variable. Named variables keep
       their ordinary per-form co-reference. */
    if (tok[0] == '$') {
        if (len > 1) {
            const char *spelling_text =
                parser_canonicalize_namespace_token(a, tok + 1);
            SymbolId spelling = parser_intern_token(spelling_text);
            if (spelling == SYMBOL_ID_NONE) return NULL;
            VarId id = parser_var_scope_id(scope, spelling);
            return var_id_is_none(id) ? NULL : atom_var_with_spelling(a, spelling, id);
        }
        if (parser_bare_dollar_is_variable()) {
            SymbolId spelling = symbol_intern_cstr(g_symbols, "");
            VarId id = parser_bare_dollar_id(scope, spelling);
            return var_id_is_none(id) ? NULL : atom_var_with_spelling(a, spelling, id);
        }
    }

    ParserWordPolicy policy = {g_rational_literals_enabled,
                               g_namespace_sugar_enabled,
                               g_he_numbers};
    return parser_ground_word(a, NULL, tok, len, policy).atom;
}

typedef union {
    Atom *atom;
    AtomId id;
} ParserReadValue;

typedef enum {
    PARSER_READ_EXPRESSION,
    PARSER_READ_LIST,
    PARSER_READ_LIST_REST,
    PARSER_READ_BRACES,
    PARSER_READ_TOUCHING_LIST,
    PARSER_READ_META,
    PARSER_READ_REF,
    PARSER_READ_VARIABLE,
    PARSER_READ_QUOTE,
    PARSER_READ_UNQUOTE,
} ParserReadKind;

typedef struct ParserReadBackend ParserReadBackend;

typedef struct {
    ParserReadKind kind;
    const ParserReadBackend *backend;
    bool in_list;
    bool term_only;
    int depth;
    ParserReadValue base;
    void *children;
    uint32_t len;
    uint32_t cap;
} ParserReadFrame;

typedef struct {
    TermUniverse *universe;
    Arena *arena;
    ParserVarScope *scope;
} ParserReadContext;

struct ParserReadBackend {
    bool ids;
    ParserReadValue (*word)(ParserReadContext *, char *, size_t);
    ParserReadValue (*string)(ParserReadContext *, const char *, size_t);
    ParserReadValue (*container)(ParserReadContext *, const ParserReadFrame *, ParserReadValue);
    ParserReadValue (*prefix)(ParserReadContext *, ParserReadKind, Atom *);
    ParserReadValue (*meta)(ParserReadContext *, ParserReadValue, ParserReadValue);
};

typedef struct {
    ParserReadFrame inline_frames[32];
    ParserReadFrame *frames;
    size_t len;
    size_t cap;
} ParserReadStack;

static inline __attribute__((always_inline)) bool parser_read_push(
    ParserReadStack *stack, ParserReadFrame frame) {
    if (stack->len == stack->cap) {
        if (stack->cap > SIZE_MAX / 2u ||
            stack->cap * 2u > SIZE_MAX / sizeof(*stack->frames))
            return false;
        size_t cap = stack->cap * 2u;
        ParserReadFrame *next = stack->frames == stack->inline_frames
            ? malloc(cap * sizeof(*next))
            : realloc(stack->frames, cap * sizeof(*next));
        if (!next)
            return false;
        if (stack->frames == stack->inline_frames)
            memcpy(next, stack->inline_frames, stack->len * sizeof(*next));
        stack->frames = next;
        stack->cap = cap;
    }
    stack->frames[stack->len++] = frame;
    return true;
}

static inline __attribute__((always_inline)) bool parser_read_append(
    ParserReadFrame *frame, ParserReadValue value) {
    size_t width = frame->backend->ids ? sizeof(AtomId) : sizeof(Atom *);
    if (frame->len == frame->cap) {
        if (frame->cap > UINT32_MAX / 2u)
            return false;
        uint32_t cap = frame->cap ? frame->cap * 2u
            : frame->kind == PARSER_READ_EXPRESSION ? 16u : 8u;
        if (!cetta_expr_len_mul_fits_size(cap, width))
            return false;
        void *next = realloc(frame->children, cap * width);
        if (!next)
            return false;
        frame->children = next;
        frame->cap = cap;
    }
    if (frame->backend->ids)
        ((AtomId *)frame->children)[frame->len++] = value.id;
    else
        ((Atom **)frame->children)[frame->len++] = value.atom;
    return true;
}

static ParserReadValue parser_read_id_word(ParserReadContext *ctx, char *word, size_t length) {
    AtomId result;
    if (word[0] == '$' && (length > 1u || parser_bare_dollar_is_variable())) {
        const char *name = length > 1u
            ? parser_canonicalize_namespace_token(ctx->arena, word + 1u) : "";
        SymbolId spelling = length > 1u ? symbol_try_intern_cstr(g_symbols, name) : SYMBOL_ID_NONE;
        if (length > 1u && spelling == SYMBOL_ID_NONE)
            return (ParserReadValue){.id = CETTA_ATOM_ID_NONE};
        VarId id = length > 1u ? parser_var_scope_id(ctx->scope, spelling)
            : parser_bare_dollar_id(ctx->scope, spelling);
        result = var_id_is_none(id) ? CETTA_ATOM_ID_NONE
            : tu_intern_var(ctx->universe, spelling, id);
    } else {
        result = parser_project_word_id(ctx->universe, ctx->arena, word, length,
                                        g_namespace_sugar_enabled);
    }
    return (ParserReadValue){.id = result};
}

static ParserReadValue parser_read_id_string(ParserReadContext *ctx, const char *bytes, size_t length) {
    return (ParserReadValue){.id = tu_intern_string_n(ctx->universe, bytes, length)};
}

static inline __attribute__((always_inline)) ParserReadValue parser_read_atom_container(ParserReadContext *ctx,
    const ParserReadFrame *frame, ParserReadValue rest) {
    Atom *result;
    if (frame->kind == PARSER_READ_BRACES) {
        result = atom_prime_braces(ctx->arena, frame->children, frame->len);
    } else if (frame->kind != PARSER_READ_EXPRESSION) {
        result = rest.atom
            ? atom_list_with_rest(ctx->arena, frame->children, frame->len, rest.atom)
            : atom_list(ctx->arena, frame->children, frame->len);
    } else {
        result = parser_lower_syn_expression(ctx->arena,
            atom_expr(ctx->arena, frame->children, frame->len), ctx->scope);
    }
    return (ParserReadValue){.atom = result};
}

static ParserReadValue parser_read_id_container(ParserReadContext *ctx,
    const ParserReadFrame *frame, ParserReadValue rest) {
    AtomId result = CETTA_ATOM_ID_NONE;
    if (frame->kind == PARSER_READ_BRACES) {
        result = tu_braces_from_ids(ctx->universe, frame->children, frame->len);
    } else if (frame->kind != PARSER_READ_EXPRESSION) {
        result = tu_list_from_ids(ctx->universe, frame->children, frame->len, rest.id);
    } else {
        ParserSynLowerStatus lowered = parser_lower_syn_expression_id(
            ctx->universe, ctx->arena, frame->children, frame->len, ctx->scope, &result);
        if (lowered == PARSER_SYN_LOWER_NOT_FORM)
            result = tu_expr_from_ids(ctx->universe, frame->children, frame->len);
        else if (lowered == PARSER_SYN_LOWER_INVALID)
            result = CETTA_ATOM_ID_NONE;
    }
    return (ParserReadValue){.id = result};
}

static ParserReadValue parser_read_id_meta(ParserReadContext *ctx,
    ParserReadValue base, ParserReadValue argument) {
    AtomId parts[3] = {
        tu_intern_symbol(ctx->universe, symbol_intern_cstr(g_symbols, "meta")),
        base.id, argument.id,
    };
    return (ParserReadValue){.id = tu_expr_from_ids(ctx->universe, parts, 3u)};
}

static Atom *parser_read_prefix_atom(ParserReadContext *ctx, ParserReadKind kind, Atom *payload) {
    if (kind == PARSER_READ_VARIABLE) {
        VarId id = parser_var_scope_name_id(ctx->scope, payload);
        return var_id_is_none(id) ? NULL : atom_var_with_name_key(ctx->arena, payload, id);
    }
    if (kind == PARSER_READ_REF) {
        if (parser_var_scope_name_key_id(ctx->scope, payload) == NAME_ID_NONE)
            return NULL;
        payload = atom_expr2(ctx->arena, atom_symbol_id(ctx->arena, g_builtin_syms.quote), payload);
        return atom_expr2(ctx->arena, atom_symbol(ctx->arena, "resolve-name"), payload);
    }
    return atom_expr2(ctx->arena,
        kind == PARSER_READ_QUOTE ? atom_symbol_id(ctx->arena, g_builtin_syms.quote)
            : atom_symbol(ctx->arena, "unquote"), payload);
}

static ParserReadValue parser_read_id_prefix(ParserReadContext *ctx, ParserReadKind kind, Atom *payload) {
    AtomId result = CETTA_ATOM_ID_NONE;
    if (kind == PARSER_READ_VARIABLE) {
        VarId id = parser_var_scope_name_id(ctx->scope, payload);
        if (!var_id_is_none(id)) {
            AtomId key = term_universe_store_atom_id(ctx->universe, ctx->arena, payload);
            if (key != CETTA_ATOM_ID_NONE)
                result = tu_intern_named_var(ctx->universe, key, id);
        }
    } else {
        Atom *form = parser_read_prefix_atom(ctx, kind, payload);
        if (form)
            result = term_universe_store_atom_id(ctx->universe, ctx->arena, form);
    }
    return (ParserReadValue){.id = result};
}

/* Keep ID conversion callbacks at the requesting call site: an atom-only
 * generator can discard them without linking a TermUniverse. Atom construction
 * takes a direct path in the same grammar. */
static const ParserReadBackend g_parser_atom_backend = {.ids = false};

static ParserReadValue parser_read_region_word(ParserReadContext *ctx,
    const ParserReadBackend *backend, const char *prefix, const char *text, size_t length) {
    size_t lead = strlen(prefix);
    ParserReadValue none;
    if (backend->ids) none.id = CETTA_ATOM_ID_NONE;
    else none.atom = NULL;
    char *word = arena_alloc(ctx->arena, lead + length + 1u);
    if (!word) return none;
    memcpy(word, prefix, lead);
    memcpy(word + lead, text, length);
    word[lead + length] = '\0';
    return backend->ids ? backend->word(ctx, word, lead + length)
        : (ParserReadValue){.atom = parser_read_word_atom(ctx->arena, word, lead + length, ctx->scope)};
}

/* (NAME# "BODY" $x ...), as raw_source_region.h describes it. */
static ParserReadValue parser_read_named_region(ParserReadContext *ctx,
    const ParserReadBackend *backend, const char *text, const CettaRawSourceRegion *region) {
    const char *body = text + region->body_start;
    size_t length = region->body_end - region->body_start;
    ParserReadFrame frame = {.kind = PARSER_READ_EXPRESSION, .backend = backend};
    ParserReadValue result;
    if (backend->ids) result.id = CETTA_ATOM_ID_NONE;
    else result.atom = NULL;
    ParserReadValue part = parser_read_region_word(ctx, backend, "", text + region->start,
        region->name_end - region->start + region->fence_depth);
    bool made = parser_read_append(&frame, part);
    part = backend->ids ? backend->string(ctx, body, length)
        : (ParserReadValue){.atom = atom_string_n(ctx->arena, body, length)};
    made = made && parser_read_append(&frame, part);
    CettaRawSourceName *names = NULL;
    size_t count = 0u;
    made = made && g_raw_source_reader->variables((const uint8_t *)body, length, &names, &count);
    for (size_t i = 0u; made && i < count; ++i)
        made = parser_read_append(&frame, parser_read_region_word(
            ctx, backend, "$", body + names[i].at, names[i].length));
    free(names);
    for (uint32_t i = 0u; i < frame.len; ++i)
        made = made && (backend->ids ? ((AtomId *)frame.children)[i] != CETTA_ATOM_ID_NONE
                                     : ((Atom **)frame.children)[i] != NULL);
    if (made)
        result = backend->ids
            ? backend->container(ctx, &frame, (ParserReadValue){.id = CETTA_ATOM_ID_NONE})
            : (ParserReadValue){.atom = atom_expr(ctx->arena, frame.children, frame.len)};
    free(frame.children);
    return result;
}

bool atom_is_named_region(const Atom *atom, bool source_names) {
    if (!g_raw_source_reader || atom->expr.len < 2u ||
        atom->expr.elems[0]->kind != ATOM_SYMBOL ||
        atom->expr.elems[1]->kind != ATOM_GROUNDED ||
        atom->expr.elems[1]->ground.gkind != GV_STRING)
        return false;
    const char *name = atom_name_cstr(atom->expr.elems[0]);
    size_t named = strlen(name), length = atom_string_len(atom->expr.elems[1]);
    if (!named || name[named - 1u] != '#') return false;
    size_t depth = named - strcspn(name, "#"), size = named + length + depth + 2u;
    char *text = cetta_malloc(size);
    memcpy(text, name, named);
    text[named] = '"';
    memcpy(text + named + 1u, atom->expr.elems[1]->ground.sval, length);
    text[named + 1u + length] = '"';
    memcpy(text + size - depth, name + named - depth, depth);
    const uint8_t *body = (const uint8_t *)text + named + 1u;
    CettaRawSourceRegion region;
    bool same = g_raw_source_reader->scan((const uint8_t *)text, size, 0u, &region) == CETTA_RAW_COMPLETE &&
        region.end == size && region.fence_depth == depth &&
        !g_raw_source_reader->is_text((const uint8_t *)text, &region);
    CettaRawSourceName *names = NULL;
    size_t count = 0u;
    CettaExprIndex shown = 2u;
    same = same && g_raw_source_reader->variables(body, length, &names, &count);
    for (size_t i = 0u; same && i < count; ++i) {
        const uint8_t *own = body + names[i].at;
        /* a reader for which $_ is a new variable at each place lists none */
        if (names[i].length == 1u && *own == '_' && atom->expr.len - 2u < count) continue;
        Atom *variable = shown < atom->expr.len ? atom->expr.elems[shown++] : NULL;
        same = source_names && variable && variable->kind == ATOM_VAR && !variable->name_key &&
            cetta_frame_identity_is_none(var_epoch_suffix(variable->var_id)) &&
            strlen(atom_name_cstr(variable)) == names[i].length &&
            !memcmp(atom_name_cstr(variable), own, names[i].length);
    }
    free(names);
    free(text);
    return same && shown == atom->expr.len;
}

/* One grammar driver serves borrowed atoms and persistent IDs. Prefix forms
 * retain the original atom-valued name interpretation before publication to
 * the requesting backend. An optional caller depth allowance is
 * independent of native call depth, and every unfinished buffer is owned
 * by exactly one frame. */
static inline __attribute__((always_inline)) ParserReadValue parser_read_scoped(
    TermUniverse *universe, Arena *arena, const char *text, size_t text_len,
    size_t *pos, ParserVarScope *scope, int depth, const ParserReadBackend *backend) {
    if (!backend)
        backend = &g_parser_atom_backend;
    const ParserReadBackend *root_backend = backend;
    ParserReadContext context = {universe, arena, scope};
    bool in_list = false;
    /* Prefix operands consume one term; touching suffixes belong to the
     * completed prefix. Container children consume their own suffixes. */
    bool term_only = false;
    /* The term just delivered is the query marker `!` written alone.  It
     * marks the term after it and is no head, so a bracket or brace
     * touching it opens that term, as a parenthesis after it does: `![a]`
     * and `!{a}` read as `! [a]` and `! {a}`.  A longer word that starts
     * with `!` is an ordinary word. */
    bool exec_marker = false;
    ParserReadStack stack;
    stack.frames = stack.inline_frames;
    stack.len = 0u;
    stack.cap = 32u;
    ParserReadValue result;
    if (!arena || !text || !pos || (backend->ids && !universe))
        goto fail;

read_node:
    if (depth == 0)
        goto fail;
    skip_whitespace_and_comments(text, text_len, pos);

read_trimmed_node:
    if (depth == 0)
        goto fail;
    if (!parser_more(text, text_len, *pos))
        goto fail;
    {
        ParserReadFrame frame = {
            .backend = backend, .in_list = in_list,
            .term_only = term_only, .depth = depth,
        };
        bool next = parser_more(text, text_len, *pos + 1u);
        char token = text[*pos];
        char following = next ? text[*pos + 1u] : '\0';
        bool prefix = g_universal_name_syntax_enabled;
        if (prefix && next &&
            token == parser_syntax_compact_char(PARSER_SYNTAX_REF) &&
            following == parser_syntax_compact_char(PARSER_SYNTAX_QUOTE)) {
            frame.kind = PARSER_READ_REF;
            *pos += 2u;
        } else if (prefix && next &&
                   token == parser_syntax_compact_char(PARSER_SYNTAX_VAR) &&
                   following == parser_syntax_compact_char(PARSER_SYNTAX_QUOTE)) {
            frame.kind = PARSER_READ_VARIABLE;
            *pos += 2u;
        } else if (prefix && token == parser_syntax_compact_char(PARSER_SYNTAX_QUOTE)) {
            frame.kind = PARSER_READ_QUOTE;
            (*pos)++;
        } else if (prefix && token == parser_syntax_compact_char(PARSER_SYNTAX_UNQUOTE) &&
                   next && !parser_space((unsigned char)following) &&
                   following != ')' && following != ';' && following != '}' &&
                   (!in_list || following != ']')) {
            frame.kind = PARSER_READ_UNQUOTE;
            (*pos)++;
        } else {
            prefix = false;
        }
        if (prefix) {
            if (!parser_read_push(&stack, frame))
                goto fail;
            backend = &g_parser_atom_backend;
            term_only = true;
            depth = parser_child_depth(depth);
            goto read_node;
        }
        if (token == '(' || (g_list_syntax_enabled && token == '[') ||
            (g_universal_name_syntax_enabled && token == '{')) {
            frame.kind = token == '(' ? PARSER_READ_EXPRESSION
                : token == '{' ? PARSER_READ_BRACES : PARSER_READ_LIST;
            if (!parser_read_push(&stack, frame))
                goto fail;
            (*pos)++;
            goto read_container;
        }
        if (g_raw_source_reader) {
            CettaRawSourceRegion region;
            CettaRawSourceStatus status = g_raw_source_reader->scan(
                (const uint8_t *)text, text_len, *pos, &region);
            if (status != CETTA_RAW_NOT_PRESENT) {
                if (status != CETTA_RAW_COMPLETE) goto fail;
                if (g_raw_source_reader->is_text((const uint8_t *)text, &region)) {
                    size_t length = region.body_end - region.body_start;
                    const char *body = text + region.body_start;
                    result = backend->ids ? backend->string(&context, body, length)
                        : (ParserReadValue){.atom = atom_string_n(arena, body, length)};
                } else {
                    result = parser_read_named_region(&context, backend, text, &region);
                }
                *pos = region.end;
                goto term_delivered;
            }
        }
        if (token == '"') {
            (*pos)++;
            size_t start = *pos;
            while (parser_more(text, text_len, *pos) && text[*pos] != '"') {
                if (text[*pos] == '\\' && parser_more(text, text_len, *pos + 1u))
                    (*pos)++;
                (*pos)++;
            }
            if (!parser_more(text, text_len, *pos))
                goto fail;
            char *buffer = arena_alloc(arena, *pos - start + 1u);
            if (!buffer) goto fail;
            size_t length = parser_decode_string_body(text, start, *pos, buffer);
            (*pos)++;
            result = backend->ids ? backend->string(&context, buffer, length)
                : (ParserReadValue){.atom = atom_string_n(arena, buffer, length)};
            goto term_delivered;
        }
        size_t start = *pos;
        while (parser_more(text, text_len, *pos) &&
               is_token_char_in(text[*pos], in_list || g_universal_name_syntax_enabled))
            (*pos)++;
        size_t length = *pos - start;
        if (!length)
            goto fail;
        char *word = arena_alloc(arena, length + 1u);
        if (!word) goto fail;
        memcpy(word, text + start, length);
        word[length] = '\0';
        result = backend->ids ? backend->word(&context, word, length)
            : (ParserReadValue){.atom = parser_read_word_atom(arena, word, length, scope)};
        exec_marker = length == 1u &&
            word[0] == parser_syntax_compact_char(PARSER_SYNTAX_EXEC);
        goto term_delivered;
    }

read_container:
    {
        ParserReadFrame *frame = &stack.frames[stack.len - 1u];
        skip_whitespace_and_comments(text, text_len, pos);
        char close = frame->kind == PARSER_READ_EXPRESSION ? ')'
            : frame->kind == PARSER_READ_BRACES ? '}' : ']';
        if (parser_more(text, text_len, *pos) && text[*pos] == close) {
            (*pos)++;
            backend = frame->backend;
            in_list = frame->in_list;
            term_only = frame->term_only;
            depth = frame->depth;
            ParserReadValue rest;
            if (backend->ids) rest.id = CETTA_ATOM_ID_NONE;
            else rest.atom = NULL;
            result = backend->ids ? backend->container(&context, frame, rest)
                : parser_read_atom_container(&context, frame, rest);
            free(frame->children);
            stack.len--;
            goto term_delivered;
        }
        if (frame->kind == PARSER_READ_LIST && g_universal_name_syntax_enabled &&
            parser_at_binding_mark(text, text_len, *pos))
            goto fail;
        if ((frame->kind == PARSER_READ_LIST || frame->kind == PARSER_READ_TOUCHING_LIST) &&
            parser_more(text, text_len, *pos) && parser_at_list_bar(text, text_len, *pos)) {
            if (frame->kind == PARSER_READ_TOUCHING_LIST || !frame->len)
                goto fail;
            frame->kind = PARSER_READ_LIST_REST;
            (*pos)++;
            skip_whitespace_and_comments(text, text_len, pos);
            if (g_universal_name_syntax_enabled &&
                parser_at_binding_mark(text, text_len, *pos))
                goto fail;
            backend = frame->backend;
            in_list = true;
            term_only = false;
            depth = parser_child_depth(frame->depth);
            goto read_trimmed_node;
        }
        backend = frame->backend;
        in_list = frame->kind == PARSER_READ_LIST ||
                  frame->kind == PARSER_READ_TOUCHING_LIST;
        term_only = false;
        depth = parser_child_depth(frame->depth);
        goto read_trimmed_node;
    }

term_delivered:
    if (backend->ids ? result.id == CETTA_ATOM_ID_NONE : result.atom == NULL)
        goto fail;
    /* Layout ends the suffix chain. The saved term is never read again and
     * each suffix is constructed in the same requesting backend.  The query
     * marker takes no suffix. */
    if (exec_marker) {
        exec_marker = false;
    } else if (!term_only && g_universal_name_syntax_enabled &&
        parser_more(text, text_len, *pos) && (text[*pos] == '[' || text[*pos] == '{')) {
        if (parser_child_depth(depth) == 0)
            goto fail;
        ParserReadFrame meta = {
            .kind = PARSER_READ_META, .backend = backend, .in_list = in_list,
            .term_only = term_only, .depth = depth, .base = result,
        };
        ParserReadFrame argument = {
            .kind = text[*pos] == '{' ? PARSER_READ_BRACES : PARSER_READ_TOUCHING_LIST,
            .backend = backend, .in_list = in_list, .term_only = true, .depth = depth,
        };
        if (!parser_read_push(&stack, meta) || !parser_read_push(&stack, argument))
            goto fail;
        (*pos)++;
        goto read_container;
    }
    if (!stack.len) {
        if (stack.frames != stack.inline_frames)
            free(stack.frames);
        return result;
    }
    {
        ParserReadFrame *frame = &stack.frames[stack.len - 1u];
        if (frame->kind == PARSER_READ_EXPRESSION || frame->kind == PARSER_READ_LIST ||
            frame->kind == PARSER_READ_BRACES || frame->kind == PARSER_READ_TOUCHING_LIST) {
            if (!parser_read_append(frame, result))
                goto fail;
            goto read_container;
        }
        if (frame->kind == PARSER_READ_LIST_REST) {
            skip_whitespace_and_comments(text, text_len, pos);
            if (!parser_more(text, text_len, *pos) || text[*pos] != ']')
                goto fail;
            (*pos)++;
            backend = frame->backend;
            result = backend->ids ? backend->container(&context, frame, result)
                : parser_read_atom_container(&context, frame, result);
        } else if (frame->kind == PARSER_READ_META) {
            backend = frame->backend;
            result = backend->ids ? backend->meta(&context, frame->base, result)
                : (ParserReadValue){.atom = atom_expr3(arena, atom_symbol(arena, "meta"),
                                                       frame->base.atom, result.atom)};
        } else {
            Atom *payload = result.atom;
            backend = frame->backend;
            result = backend->ids ? backend->prefix(&context, frame->kind, payload)
                : (ParserReadValue){.atom = parser_read_prefix_atom(&context, frame->kind, payload)};
        }
        in_list = frame->in_list;
        term_only = frame->term_only;
        depth = frame->depth;
        free(frame->children);
        stack.len--;
        goto term_delivered;
    }

fail:
    while (stack.len)
        free(stack.frames[--stack.len].children);
    if (stack.frames != stack.inline_frames)
        free(stack.frames);
    if (root_backend->ids) result.id = CETTA_ATOM_ID_NONE;
    else result.atom = NULL;
    return result;
}

/* The driver's two instances, each with its backend fixed, so that each
 * reads its words and builds its forms by direct calls: atoms, and IDs in a
 * term universe. */
static const ParserReadBackend g_parser_id_backend = {
    true, parser_read_id_word, parser_read_id_string,
    parser_read_id_container, parser_read_id_prefix, parser_read_id_meta,
};

static __attribute__((noinline)) ParserReadValue parser_read_atoms(
    Arena *arena, const char *text, size_t text_len, size_t *pos,
    ParserVarScope *scope, int depth) {
    return parser_read_scoped(NULL, arena, text, text_len, pos, scope, depth,
                              &g_parser_atom_backend);
}

static __attribute__((noinline)) ParserReadValue parser_read_ids(
    TermUniverse *universe, Arena *arena, const char *text, size_t text_len,
    size_t *pos, ParserVarScope *scope, int depth) {
    return parser_read_scoped(universe, arena, text, text_len, pos, scope, depth,
                              &g_parser_id_backend);
}

Atom *parse_sexpr_n(Arena *arena, const char *text, size_t text_len, size_t *pos) {
    ParserVarScope scope;
    parser_var_scope_init(&scope);
    Atom *result = parser_read_atoms(arena, text, text_len, pos, &scope,
                                     CETTA_PARSE_DEPTH_LIMIT).atom;
    parser_var_scope_free(&scope);
    return result;
}

Atom *parse_data_sexpr_n(Arena *a, const char *text, size_t text_len,
                         size_t *pos) {
    bool previous = g_runtime_data_symbols;
    g_runtime_data_symbols = true;
    Atom *result = parse_sexpr_n(a, text, text_len, pos);
    g_runtime_data_symbols = previous;
    return result;
}

Atom *parse_sexpr(Arena *a, const char *text, size_t *pos) {
    return parse_sexpr_n(a, text, PARSER_TEXT_NUL_TERMINATED, pos);
}

static AtomId parse_sexpr_to_id_scoped(TermUniverse *universe, Arena *scratch,
                                       const char *text, size_t text_len,
                                       size_t *pos, ParserVarScope *scope,
                                       int depth) {
    return parser_read_ids(universe, scratch, text, text_len, pos, scope,
                           depth).id;
}

AtomId parse_sexpr_to_id(TermUniverse *universe, const char *text, size_t *pos) {
    ParserVarScope scope;
    Arena scratch;
    parser_var_scope_init(&scope);
    arena_init(&scratch);
    arena_set_hashcons(&scratch, NULL);
    AtomId result = parse_sexpr_to_id_scoped(universe, &scratch, text,
        PARSER_TEXT_NUL_TERMINATED, pos, &scope, CETTA_PARSE_DEPTH_LIMIT);
    arena_free(&scratch);
    parser_var_scope_free(&scope);
    return result;
}

bool parser_syn_exec_payload(Atom *form, Atom **payload_out) {
    if (payload_out) *payload_out = NULL;
    if (!form || form->kind != ATOM_EXPR || form->expr.len != 2u ||
        form->expr.elems[0]->kind != ATOM_SYMBOL ||
        !parser_symbol_is_syntax_form(
            atom_symbol_current_id(form->expr.elems[0]), PARSER_SYNTAX_EXEC)) {
        return false;
    }
    if (payload_out) *payload_out = form->expr.elems[1];
    return true;
}

bool parser_syn_exec_payload_id(const TermUniverse *universe, AtomId form_id,
                                AtomId *payload_out) {
    if (payload_out) *payload_out = CETTA_ATOM_ID_NONE;
    if (!universe || tu_kind(universe, form_id) != ATOM_EXPR ||
        tu_arity(universe, form_id) != 2u) {
        return false;
    }
    AtomId head = tu_child(universe, form_id, 0u);
    if (tu_kind(universe, head) != ATOM_SYMBOL ||
        !parser_symbol_is_syntax_form(
            tu_sym(universe, head), PARSER_SYNTAX_EXEC)) {
        return false;
    }
    if (payload_out) *payload_out = tu_child(universe, form_id, 1u);
    return true;
}

Atom *parser_read_source_form_n(Arena *a, const char *text, size_t text_len) {
    if (!a || !text || !parser_text_well_formed_n(text, text_len))
        return NULL;

    size_t pos = 0;
    skip_whitespace_and_comments(text, text_len, &pos);
    /* The marker alone is the query marker; in Prime's universal name
     * syntax a bracket or brace ends it, as it ends every word. */
    bool is_exec = parser_more(text, text_len, pos) &&
                   text[pos] == parser_syntax_compact_char(PARSER_SYNTAX_EXEC) &&
                   parser_more(text, text_len, pos + 1u) &&
                   !is_token_char_in(text[pos + 1u],
                                     g_universal_name_syntax_enabled);
    if (is_exec)
        pos++;

    Atom *form = parse_sexpr_n(a, text, text_len, &pos);
    if (!form || !parser_rest_is_delimiters_n(text, text_len, &pos))
        return NULL;
    return is_exec
        ? atom_expr2(
              a,
              atom_symbol_id(
                  a, parser_syntax_expanded_id(PARSER_SYNTAX_EXEC)),
              form)
        : form;
}

Atom *parser_read_source_form(Arena *a, const char *text) {
    return parser_read_source_form_n(a, text, PARSER_TEXT_NUL_TERMINATED);
}

typedef struct {
    VarId id;
    bool named;
    SymbolId spelling;
    Atom *key;
    Atom *fresh_key;
    bool collides;
} ParserRenderVar;

typedef struct {
    Arena *arena;
    ParserRenderVar *vars;
    size_t len;
    size_t cap;
    uint64_t next_fresh;
} ParserRenderContext;

static ParserRenderVar *parser_render_var_find(ParserRenderContext *ctx,
                                               VarId id) {
    for (size_t i = 0; i < ctx->len; i++)
        if (var_id_eq(ctx->vars[i].id, id))
            return &ctx->vars[i];
    return NULL;
}

static bool parser_render_record_var(ParserRenderContext *ctx, Atom *atom) {
    if (parser_render_var_find(ctx, atom->var_id))
        return true;
    if (ctx->len == ctx->cap) {
        size_t next = ctx->cap ? ctx->cap * 2u : 16u;
        if (next < ctx->cap || next > SIZE_MAX / sizeof(*ctx->vars))
            return false;
        ParserRenderVar *vars = realloc(ctx->vars, next * sizeof(*vars));
        if (!vars)
            return false;
        ctx->vars = vars;
        ctx->cap = next;
    }
    ctx->vars[ctx->len++] = (ParserRenderVar){
        .id = atom->var_id,
        .named = atom->name_key != NULL,
        .spelling = atom_symbol_current_id(atom),
        .key = atom->name_key,
    };
    return true;
}

static bool parser_render_observe_var(const Atom *atom, void *context) {
    return atom->kind != ATOM_VAR ||
        parser_render_record_var(context, (Atom *)atom);
}

static bool parser_render_collect_vars(ParserRenderContext *ctx, Atom *atom,
                                       int depth) {
    return parser_walk_syntax(atom, depth, parser_render_observe_var, ctx) == ATOM_WALK_DONE;
}

static bool parser_render_var_same_presentation(const ParserRenderVar *a,
                                                const ParserRenderVar *b) {
    if (a->named != b->named)
        return false;
    return a->named ? atom_eq(a->key, b->key) : a->spelling == b->spelling;
}

static bool parser_render_key_used(const ParserRenderContext *ctx, Atom *key) {
    for (size_t i = 0; i < ctx->len; i++) {
        if (ctx->vars[i].named && ctx->vars[i].key &&
            atom_eq(ctx->vars[i].key, key)) {
            return true;
        }
        if (ctx->vars[i].fresh_key && atom_eq(ctx->vars[i].fresh_key, key))
            return true;
    }
    return false;
}

static bool parser_render_prepare_vars(ParserRenderContext *ctx) {
    for (size_t i = 0; i < ctx->len; i++) {
        for (size_t j = i + 1u; j < ctx->len; j++) {
            if (parser_render_var_same_presentation(&ctx->vars[i],
                                                    &ctx->vars[j])) {
                ctx->vars[i].collides = true;
                ctx->vars[j].collides = true;
            }
        }
    }
    for (size_t i = 0; i < ctx->len; i++) {
        if (!ctx->vars[i].collides)
            continue;
        Atom *candidate = NULL;
        do {
            Atom *serial = atom_int(ctx->arena, (int64_t)ctx->next_fresh++);
            candidate = atom_expr2(
                ctx->arena, atom_symbol(ctx->arena, "syn:printed-variable"),
                serial);
        } while (parser_render_key_used(ctx, candidate));
        ctx->vars[i].fresh_key = candidate;
    }
    return true;
}

static bool parser_render_grounded(FILE *out, Atom *atom) {
    switch (atom->ground.gkind) {
    case GV_INT:
    case GV_BOOL:
    case GV_STRING:
    case GV_BIGINT:
    case GV_RATIONAL:
        atom_print(atom, out);
        return true;
    case GV_FLOAT:
        if (!isfinite(atom->ground.fval))
            return false;
        atom_print(atom, out);
        return true;
    case GV_SPACE:
    case GV_STATE:
    case GV_CAPTURE:
    case GV_BINDINGS:
    case GV_TENSOR:
    case GV_FOREIGN:
    case GV_STRUCTURAL:
    case GV_SEAL:
    case GV_TERM_GRAPH:
    case GV_PRIME_NEED_CAPABILITY:
    case GV_PRIME_CONTEXT:
    case GV_INTERNAL_TAG:
        return false;
    }
    return false;
}

typedef struct {
    Atom *source;
    Atom *single;
    CettaExprIndex start;
    CettaExprIndex next;
    CettaExprIndex end;
    ParserSyntaxPrintMode mode;
    int depth;
    const char *close;
    bool list;
    bool open;
    bool touching;
} ParserRenderFrame;

static bool parser_render_form(FILE *out, ParserRenderContext *ctx, Atom *atom,
                               ParserSyntaxPrintMode mode, int depth) {
    ParserRenderFrame inline_frames[32];
    ParserRenderFrame *frames = inline_frames;
    size_t len = 0u, cap = sizeof inline_frames / sizeof inline_frames[0];
    bool ok = false;
    if (!out || !ctx)
        return false;

render_node:
    atom = atom_prime_held_payload(atom);
    if (!atom || depth == 0)
        goto done;
    {
        ParserRenderFrame frame = {.mode = mode, .depth = depth, .close = ""};
        bool compact = mode == PARSER_SYNTAX_PRINT_COMPACT &&
                       g_universal_name_syntax_enabled;
        if (atom->kind == ATOM_GROUNDED) {
            if (!parser_render_grounded(out, atom))
                goto done;
            goto unwind;
        }
        if (atom->kind == ATOM_SYMBOL) {
            const char *name = atom_name_cstr(atom);
            if (mode == PARSER_SYNTAX_PRINT_EXPANDED && name[0] == '&' && name[1])
                fprintf(out, "(%s %s)",
                    parser_syntax_form(PARSER_SYNTAX_REF)->expanded, name + 1u);
            else
                fputs(name, out);
            goto unwind;
        }
        if (atom->kind == ATOM_VAR) {
            ParserRenderVar *entry = parser_render_var_find(ctx, atom->var_id);
            if (!entry)
                goto done;
            Atom *key = entry->fresh_key ? entry->fresh_key : entry->key;
            const ParserSyntaxFormSpec *var = parser_syntax_form(PARSER_SYNTAX_VAR);
            const ParserSyntaxFormSpec *quote = parser_syntax_form(PARSER_SYNTAX_QUOTE);
            if (compact) {
                fputs(var->compact, out);
                if (!key) {
                    fputs(symbol_bytes(g_symbols, entry->spelling), out);
                    goto unwind;
                }
                fputs(quote->compact, out);
            } else {
                fprintf(out, "(%s ", var->expanded);
                if (!key) {
                    fprintf(out, "%s)", symbol_bytes(g_symbols, entry->spelling));
                    goto unwind;
                }
                fprintf(out, "(%s ", quote->expanded);
                frame.mode = PARSER_SYNTAX_PRINT_EXPANDED;
                frame.close = "))";
            }
            frame.single = key;
        } else if (atom_is_prime_meta(atom)) {
            frame.source = atom;
            frame.start = frame.next = 1u;
            frame.end = 3u;
            frame.touching = true;
        } else if (atom_is_prime_braces(atom) || atom_is_prime_own_list(atom)) {
            bool braces = atom_is_prime_braces(atom);
            fputc(braces ? '{' : '(', out);
            frame.source = atom;
            frame.start = frame.next = braces ? 1u : 2u;
            frame.end = atom->expr.len;
            frame.close = braces ? "}" : ")";
        } else if (atom_is_list_form(atom)) {
            fputc('[', out);
            frame.source = atom;
            frame.start = frame.next = 1u;
            frame.end = atom->expr.len;
            frame.close = "]";
            frame.list = true;
            frame.open = atom_is_list_rest(atom);
        } else {
            Atom *head = atom->expr.len ? atom->expr.elems[0] : NULL;
            SymbolId head_id = head && head->kind == ATOM_SYMBOL
                ? atom_symbol_current_id(head) : SYMBOL_ID_NONE;
            Atom *payload = atom->expr.len == 2u ? atom->expr.elems[1] : NULL;
            Atom *key = NULL;
            if (payload && head && atom_is_symbol(head, "resolve-name") &&
                parser_quote_payload(payload, &key)) {
                const ParserSyntaxFormSpec *ref = parser_syntax_form(PARSER_SYNTAX_REF);
                const ParserSyntaxFormSpec *quote = parser_syntax_form(PARSER_SYNTAX_QUOTE);
                if (compact) {
                    fputs(ref->compact, out);
                    fputs(quote->compact, out);
                } else {
                    fprintf(out, "(%s (%s ", ref->expanded, quote->expanded);
                    frame.mode = PARSER_SYNTAX_PRINT_EXPANDED;
                    frame.close = "))";
                }
                frame.single = key;
            } else if (payload && (head_id == g_builtin_syms.quote ||
                                   atom_is_symbol(head, "unquote"))) {
                const ParserSyntaxFormSpec *spec = parser_syntax_form(
                    head_id == g_builtin_syms.quote ? PARSER_SYNTAX_QUOTE : PARSER_SYNTAX_UNQUOTE);
                if (compact) fputs(spec->compact, out);
                else {
                    fprintf(out, "(%s ", spec->expanded);
                    frame.mode = PARSER_SYNTAX_PRINT_EXPANDED;
                    frame.close = ")";
                }
                frame.single = payload;
            } else if (payload && parser_symbol_is_syntax_form(head_id, PARSER_SYNTAX_EXEC)) {
                const ParserSyntaxFormSpec *spec = parser_syntax_form(PARSER_SYNTAX_EXEC);
                if (mode == PARSER_SYNTAX_PRINT_COMPACT) fputs(spec->compact, out);
                else {
                    fprintf(out, "(%s ", spec->expanded);
                    frame.mode = PARSER_SYNTAX_PRINT_EXPANDED;
                    frame.close = ")";
                }
                frame.single = payload;
            } else {
                fputc('(', out);
                frame.source = atom;
                frame.end = atom_authored_len(atom);
                frame.close = ")";
            }
        }
        if (frame.single && !*frame.close) {
            atom = frame.single;
            mode = frame.mode;
            depth = parser_child_depth(depth);
            goto render_node;
        }
        if (len == cap) {
            if (cap > SIZE_MAX / 2u || cap * 2u > SIZE_MAX / sizeof(*frames))
                goto done;
            size_t next_cap = cap * 2u;
            ParserRenderFrame *next = frames == inline_frames
                ? malloc(sizeof(*next) * next_cap)
                : realloc(frames, sizeof(*next) * next_cap);
            if (!next)
                goto done;
            if (frames == inline_frames)
                memcpy(next, inline_frames, sizeof(*next) * len);
            frames = next;
            cap = next_cap;
        }
        frames[len++] = frame;
    }

unwind:
    while (len) {
        ParserRenderFrame *frame = &frames[len - 1u];
        if (frame->single) {
            atom = frame->single;
            frame->single = NULL;
            mode = frame->mode;
            depth = parser_child_depth(frame->depth);
            goto render_node;
        }
        if (frame->next < frame->end) {
            if (frame->next > frame->start && !frame->touching)
                fputs(frame->list && frame->open && frame->next + 1u == frame->end
                    ? " | " : " ", out);
            atom = frame->source->expr.elems[frame->next++];
            mode = frame->mode;
            depth = parser_child_depth(frame->depth);
            goto render_node;
        }
        fputs(frame->close, out);
        len--;
    }
    ok = true;

done:
    if (frames != inline_frames)
        free(frames);
    return ok;
}

static char *parser_render_syntax_text(Arena *a, Atom *atom,
                                       ParserSyntaxPrintMode mode,
                                       bool c_text, size_t *len_out) {
    if (len_out)
        *len_out = 0u;
    if (!a || !atom)
        return NULL;
    ParserRenderContext ctx = {.arena = a};
    if (!parser_render_collect_vars(&ctx, atom, CETTA_PARSE_DEPTH_LIMIT) ||
        !parser_render_prepare_vars(&ctx)) {
        free(ctx.vars);
        return NULL;
    }

    char *buffer = NULL;
    size_t length = 0u;
    FILE *stream = open_memstream(&buffer, &length);
    if (!stream) {
        free(ctx.vars);
        return NULL;
    }
    bool previous = atom_print_set_c_text(c_text);
    bool ok = parser_render_form(stream, &ctx, atom, mode,
                                 CETTA_PARSE_DEPTH_LIMIT);
    if (fclose(stream) != 0)
        ok = false;
    atom_print_set_c_text(previous);
    free(ctx.vars);
    if (!ok) {
        free(buffer);
        return NULL;
    }
    char *result = arena_alloc(a, length + 1u);
    if (length)
        memcpy(result, buffer, length);
    result[length] = '\0';
    free(buffer);
    if (len_out)
        *len_out = length;
    return result;
}

char *parser_render_syntax(Arena *a, Atom *atom, ParserSyntaxPrintMode mode) {
    return parser_render_syntax_text(a, atom, mode, true, NULL);
}

char *parser_render_syntax_bytes(Arena *a, Atom *atom,
                                 ParserSyntaxPrintMode mode, size_t *len_out) {
    return parser_render_syntax_text(a, atom, mode, false, len_out);
}

/* ── Parse entire file ──────────────────────────────────────────────────── */

static int parse_metta_buffer(const char *text, size_t text_len, Arena *a,
                              Atom ***out_atoms) {
    if (!parser_text_well_formed_n(text, text_len)) {
        *out_atoms = NULL;
        return -1;
    }

    Atom **atoms = NULL;
    int count = 0;
    int cap = 0;
    size_t pos = 0;
    for (;;) {
        size_t probe = pos;
        if (parser_rest_is_delimiters_n(text, text_len, &probe)) {
            pos = probe;
            break;
        }
        Atom *at = parse_sexpr_n(a, text, text_len, &pos);
        if (!at) {
            free(atoms);
            *out_atoms = NULL;
            return -1;
        }
        if (count >= cap) {
            cap = cap ? cap * 2 : 64;
            Atom **next = cetta_realloc(atoms, sizeof(Atom *) * (size_t)cap);
            if (!next) { free(atoms); *out_atoms = NULL; return -1; }
            atoms = next;
        }
        atoms[count++] = at;
    }

    *out_atoms = atoms;
    return count;
}

static int parse_metta_buffer_ids(const char *text, size_t text_len,
                                  TermUniverse *universe, AtomId **out_ids) {
    Arena scratch;
    if (!out_ids)
        return -1;
    *out_ids = NULL;
    if (!text || !universe || !parser_text_well_formed_n(text, text_len))
        return -1;

    arena_init(&scratch);
    arena_set_hashcons(&scratch, NULL);

    AtomId *ids = NULL;
    int count = 0;
    int cap = 0;
    size_t pos = 0;
    for (;;) {
        size_t probe = pos;
        if (parser_rest_is_delimiters_n(text, text_len, &probe)) {
            pos = probe;
            break;
        }
        ParserVarScope scope;
        ArenaMark mark = arena_mark(&scratch);
        AtomId id;
        parser_var_scope_init(&scope);
        id = parse_sexpr_to_id_scoped(universe, &scratch, text, text_len, &pos,
                                      &scope, CETTA_PARSE_DEPTH_LIMIT);
        parser_var_scope_free(&scope);
        arena_reset(&scratch, mark);
        if (id == CETTA_ATOM_ID_NONE) {
            free(ids);
            arena_free(&scratch);
            *out_ids = NULL;
            return -1;
        }
        if (count >= cap) {
            cap = cap ? cap * 2 : 64;
            AtomId *next = cetta_realloc(ids, sizeof(AtomId) * (size_t)cap);
            if (!next) { free(ids); arena_free(&scratch); return -1; }
            ids = next;
        }
        ids[count++] = id;
    }

    arena_free(&scratch);
    *out_ids = ids;
    return count;
}

static bool read_all_text(FILE *f, char **text_out, size_t *nread_out) {
    if (!f || !text_out || !nread_out) return false;

    if (fseek(f, 0, SEEK_END) == 0) {
        long fsize = ftell(f);
        if (fsize >= 0 && fseek(f, 0, SEEK_SET) == 0) {
            char *text = cetta_malloc((size_t)fsize + 1);
            if (!text) return false;
            size_t nread = fread(text, 1, (size_t)fsize, f);
            text[nread] = '\0';
            *text_out = text;
            *nread_out = nread;
            return true;
        }
        clearerr(f);
    } else {
        clearerr(f);
    }

    size_t cap = 4096;
    size_t nread = 0;
    char *text = cetta_malloc(cap + 1);
    if (!text) return false;
    for (;;) {
        size_t remaining = cap - nread;
        size_t nr = fread(text + nread, 1, remaining, f);
        nread += nr;
        if (nr < remaining) {
            if (ferror(f)) {
                free(text);
                return false;
            }
            if (feof(f)) {
                break;
            }
        }
        if (nread == cap) {
            cap *= 2;
            char *next = cetta_realloc(text, cap + 1);
            if (!next) { free(text); return false; }
            text = next;
        }
    }
    text[nread] = '\0';
    *text_out = text;
    *nread_out = nread;
    return true;
}

int parse_metta_text(const char *text, Arena *a, Atom ***out_atoms) {
    if (!text) {
        *out_atoms = NULL;
        return -1;
    }
    return parse_metta_buffer(text, PARSER_TEXT_NUL_TERMINATED, a, out_atoms);
}

int parse_metta_file(const char *filename, Arena *a, Atom ***out_atoms) {
    FILE *f = fopen(filename, "r");
    if (!f) return -1;

    char *text = NULL;
    size_t nread = 0;
    if (!read_all_text(f, &text, &nread)) {
        fclose(f);
        return -1;
    }
    fclose(f);

    int count = parse_metta_buffer(text, nread, a, out_atoms);
    free(text);
    return count;
}

int parse_metta_text_ids_diagnostic(const char *text,
                                    TermUniverse *universe,
                                    AtomId **out_ids, char *error_buf,
                                    size_t error_buf_size) {
    int result;
    if (error_buf && error_buf_size > 0u)
        error_buf[0] = '\0';
    if (!text) {
        if (out_ids)
            *out_ids = NULL;
        return -1;
    }
    if (g_document_ids_backend.parse_text_ids &&
        !g_document_ids_backend_active) {
        g_document_ids_backend_active = true;
        result = g_document_ids_backend.parse_text_ids(
            g_document_ids_backend.context, text, universe, out_ids,
            error_buf, error_buf_size);
        g_document_ids_backend_active = false;
        return result;
    }
    return parse_metta_buffer_ids(text, PARSER_TEXT_NUL_TERMINATED, universe,
                                  out_ids);
}

int parse_metta_text_ids(const char *text, TermUniverse *universe,
                         AtomId **out_ids) {
    return parse_metta_text_ids_diagnostic(
        text, universe, out_ids, NULL, 0u);
}

int parse_metta_file_ids_diagnostic(const char *filename,
                                    TermUniverse *universe,
                                    AtomId **out_ids, char *error_buf,
                                    size_t error_buf_size) {
    if (error_buf && error_buf_size > 0u)
        error_buf[0] = '\0';
    if (g_document_ids_backend.parse_file_ids &&
        !g_document_ids_backend_active) {
        int result;
        g_document_ids_backend_active = true;
        result = g_document_ids_backend.parse_file_ids(
            g_document_ids_backend.context, filename, universe, out_ids,
            error_buf, error_buf_size);
        g_document_ids_backend_active = false;
        return result;
    }
    FILE *f = fopen(filename, "r");
    if (!f)
        return -1;

    char *text = NULL;
    size_t nread = 0;
    if (!read_all_text(f, &text, &nread)) {
        fclose(f);
        return -1;
    }
    fclose(f);

    int count = parse_metta_buffer_ids(text, nread, universe, out_ids);
    free(text);
    return count;
}

int parse_metta_file_ids(const char *filename, TermUniverse *universe,
                         AtomId **out_ids) {
    return parse_metta_file_ids_diagnostic(
        filename, universe, out_ids, NULL, 0u);
}

int parse_metta_file_prefix_ids(
    const char *filename, TermUniverse *universe, AtomId **out_ids,
    int *complete_count, char *error_buf, size_t error_buf_size) {
    if (out_ids)
        *out_ids = NULL;
    if (!out_ids || !complete_count)
        return -1;
    *complete_count = 0;
    if (g_document_ids_backend.parse_file_prefix_ids &&
        !g_document_ids_backend_active) {
        g_document_ids_backend_active = true;
        int result = g_document_ids_backend.parse_file_prefix_ids(
            g_document_ids_backend.context, filename, universe, out_ids,
            complete_count, error_buf, error_buf_size);
        g_document_ids_backend_active = false;
        return result;
    }
    int result = parse_metta_file_ids_diagnostic(
        filename, universe, out_ids, error_buf, error_buf_size);
    if (result >= 0)
        *complete_count = result;
    return result;
}

int parse_metta_bytes_prefix_ids(
    const uint8_t *bytes, size_t length, TermUniverse *universe, AtomId **out_ids,
    int *complete_count, char *error_buf, size_t error_buf_size) {
    if (out_ids)
        *out_ids = NULL;
    if (!out_ids || !complete_count || !bytes)
        return -1;
    *complete_count = 0;
    if (error_buf && error_buf_size)
        error_buf[0] = '\0';
    if (g_document_ids_backend.parse_bytes_prefix_ids &&
        !g_document_ids_backend_active) {
        g_document_ids_backend_active = true;
        int result = g_document_ids_backend.parse_bytes_prefix_ids(
            g_document_ids_backend.context, bytes, length, universe, out_ids,
            complete_count, error_buf, error_buf_size);
        g_document_ids_backend_active = false;
        return result;
    }
    int result = parse_metta_buffer_ids((const char *)bytes, length, universe, out_ids);
    if (result >= 0)
        *complete_count = result;
    return result;
}
