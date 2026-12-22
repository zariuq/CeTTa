#ifndef CETTA_PARSER_H
#define CETTA_PARSER_H

#include <stdbool.h>
#include "term_universe.h"
#include "raw_source_region.h"

/* The current reader and renderer expression-depth allowance. A caller that
 * generates source syntax can report representation exhaustion before expansion. */
size_t parser_supported_expression_depth(void);

/* Parse a .metta file into a list of top-level atoms.
   Returns number of atoms parsed, or -1 on error.
   Atoms are allocated in the provided arena. */
int parse_metta_file(const char *filename, Arena *a, Atom ***out_atoms);

/* Parse MeTTa source text into a list of top-level atoms.
   Returns number of atoms parsed, or -1 on error.
   Atoms are allocated in the provided arena. */
int parse_metta_text(const char *text, Arena *a, Atom ***out_atoms);

/* Parse a .metta file into a list of top-level AtomIds born directly in the
   provided term universe. Returns number of atoms parsed, or -1 on error. */
int parse_metta_file_ids(const char *filename, TermUniverse *universe,
                         AtomId **out_ids);
int parse_metta_file_ids_diagnostic(const char *filename,
                                    TermUniverse *universe,
                                    AtomId **out_ids, char *error_buf,
                                    size_t error_buf_size);

/* Parse MeTTa source text into a list of top-level AtomIds born directly in
   the provided term universe. Returns number of atoms parsed, or -1 on error. */
int parse_metta_text_ids(const char *text, TermUniverse *universe,
                         AtomId **out_ids);
int parse_metta_text_ids_diagnostic(const char *text,
                                    TermUniverse *universe,
                                    AtomId **out_ids, char *error_buf,
                                    size_t error_buf_size);

typedef int (*ParserDocumentTextIdsBackend)(
    void *context, const char *text, TermUniverse *universe,
    AtomId **out_ids, char *error_buf, size_t error_buf_size);
typedef int (*ParserDocumentFileIdsBackend)(
    void *context, const char *filename, TermUniverse *universe,
    AtomId **out_ids, char *error_buf, size_t error_buf_size);
typedef int (*ParserDocumentFilePrefixIdsBackend)(
    void *context, const char *filename, TermUniverse *universe,
    AtomId **out_ids, int *complete_count,
    char *error_buf, size_t error_buf_size);
typedef int (*ParserDocumentBytesPrefixIdsBackend)(
    void *context, const uint8_t *bytes, size_t length, TermUniverse *universe,
    AtomId **out_ids, int *complete_count,
    char *error_buf, size_t error_buf_size);

typedef int (*ParserDocumentTermIdBackend)(
    void *context, const uint8_t *bytes, size_t length, TermUniverse *universe,
    AtomId *out_id, char *error_buf, size_t error_buf_size);

typedef struct {
    void *context;
    ParserDocumentTextIdsBackend parse_text_ids;
    ParserDocumentFileIdsBackend parse_file_ids;
    /* Optional: retain complete forms when a later form fails to parse. */
    ParserDocumentFilePrefixIdsBackend parse_file_prefix_ids;
    ParserDocumentBytesPrefixIdsBackend parse_bytes_prefix_ids;
    /* Optional: one term of the reader's form syntax, from text that holds
     * exactly that term (a dialect's parse). */
    ParserDocumentTermIdBackend parse_term_bytes_id;
} ParserDocumentIdsBackend;

/* Parse still fails on invalid source. The caller owns any complete prefix
 * returned by the active reader. A reader without this capability remains
 * atomic, returning no prefix on failure. */
int parse_metta_file_prefix_ids(
    const char *filename, TermUniverse *universe, AtomId **out_ids,
    int *complete_count, char *error_buf, size_t error_buf_size);
/* Execute and identify the same captured source bytes. The terminating byte
 * at bytes[length] must be readable, as for the other counted text entries. */
int parse_metta_bytes_prefix_ids(
    const uint8_t *bytes, size_t length, TermUniverse *universe, AtomId **out_ids,
    int *complete_count, char *error_buf, size_t error_buf_size);

/* Install the document reader for the calling thread's active session. */
bool parser_set_document_ids_backend(
    const ParserDocumentIdsBackend *backend);
void parser_clear_document_ids_backend(void *context);
/* Read with the built-in reader, whose syntax settings the caller chooses,
 * instead of the installed document reader; returns the previous setting.
 * A hosted checker reads its own source this way, whatever reader the
 * program's language installed. */
bool parser_set_builtin_document_reader(bool builtin);

typedef struct {
    ParserDocumentIdsBackend backend;
    bool active;
} ParserDocumentBackendScope;
void parser_document_backend_enter(ParserDocumentBackendScope *,
                                    const ParserDocumentIdsBackend *);
void parser_document_backend_leave(ParserDocumentBackendScope *);
/* One term read by the session's document reader, when that reader reads
 * terms: a dialect's parse then reads as its source does.  *handled is false
 * when the session has no such reader; NULL with *handled true is text that
 * is not exactly one term. */
Atom *parser_read_document_term_n(Arena *a, const char *text, size_t text_len,
                                  bool *handled);

/*
 * Project a neutral, already-recognized S-expression document into CeTTa's
 * host AtomId representation. Word grounding, namespace normalization,
 * variable co-reference, and profile-controlled rational literals remain
 * owned by the host rather than by a concrete-syntax engine.
 */
bool parser_project_document_ids(Atom *const *atoms, uint32_t atom_len,
                                 TermUniverse *universe, AtomId **out_ids);

/*
 * Incremental host projection for compiled readers.  Concrete-syntax
 * recognition stays in the generated reader while CeTTa retains one
 * implementation of token grounding, namespace normalization, variable
 * identity, and profile-controlled expression lowering.
 *
 * A projection context is bound to one term universe.  Call begin_form at
 * each top-level form boundary: variable spellings co-refer within a form and
 * receive fresh identities in the next form.
 */
typedef struct ParserHostProjectionV1 ParserHostProjectionV1;

ParserHostProjectionV1 *parser_host_projection_v1_new(
    TermUniverse *universe);
void parser_host_projection_v1_free(ParserHostProjectionV1 *projection);
bool parser_host_projection_v1_begin_form(
    ParserHostProjectionV1 *projection);
AtomId parser_host_projection_v1_word_bytes(
    ParserHostProjectionV1 *projection, const uint8_t *bytes, size_t len);
AtomId parser_host_projection_v1_variable_bytes(
    ParserHostProjectionV1 *projection, const uint8_t *bytes, size_t len);
AtomId parser_host_projection_v1_anonymous_variable(
    ParserHostProjectionV1 *projection);
AtomId parser_host_projection_v1_string_bytes(
    ParserHostProjectionV1 *projection, const uint8_t *bytes, size_t len);
AtomId parser_host_projection_v1_expression(
    ParserHostProjectionV1 *projection, const AtomId *children,
    CettaExprLen arity);
/* The list [elems...], or the list pattern [elems... | rest] when rest is not
 * CETTA_ATOM_ID_NONE; a rest that is itself a list is spliced in. */
AtomId parser_host_projection_v1_list(
    ParserHostProjectionV1 *projection, const AtomId *elems,
    CettaExprLen elem_len, AtomId rest);
/* The braces node {children...} (a Prime reader node). */
AtomId parser_host_projection_v1_braces(
    ParserHostProjectionV1 *projection, const AtomId *children,
    CettaExprLen child_len);

/* Parse a single S-expression from a string.
   Advances *pos past the parsed expression.
   Returns NULL on end-of-input or error. */
Atom *parse_sexpr(Arena *a, const char *text, size_t *pos);
/* The same over text_len bytes, which may hold NUL inside string literals
   and comments; text[text_len] must be a readable NUL, as it is after a
   string atom's bytes.  The other _n entries below read text the same way. */
Atom *parse_sexpr_n(Arena *a, const char *text, size_t text_len, size_t *pos);
/* Runtime text has the same grammar and values as source parsing, but new
 * spellings are data-born. Source loading continues to use parse_sexpr_n.
 * The wrapper restores the caller's birth mode on success and failure. */
Atom *parse_data_sexpr_n(Arena *a, const char *text, size_t text_len, size_t *pos);

/* Parse a single S-expression directly into the term universe and return its
   canonical AtomId. Returns CETTA_ATOM_ID_NONE on end-of-input or error. */
AtomId parse_sexpr_to_id(TermUniverse *universe, const char *text, size_t *pos);

/* Return whether source text has balanced strings/parentheses/comments under
   the reader's delimiter rules. */
bool parser_text_well_formed(const char *text);
bool parser_text_well_formed_n(const char *text, size_t text_len);
typedef CettaRawSourceStatus (*ParserRawSourceScanner)(
    const uint8_t *, size_t, size_t, CettaRawSourceRegion *);
ParserRawSourceScanner parser_set_raw_source_scanner(ParserRawSourceScanner scanner);
bool parser_raw_source_regions_enabled(void);

/* Advance *pos past delimiters and return whether no non-delimiter text
   remains. */
bool parser_rest_is_delimiters(const char *text, size_t *pos);
bool parser_rest_is_delimiters_n(const char *text, size_t text_len,
                                 size_t *pos);

/* Canonicalize reader sugar for qualified namespaces.
   This rewrites dotted qualified names such as mork.foo, runtime.bar, and
   import_pkg.moduleA into their canonical colon form before interning.
   Numeric literals, filesystem paths, and known source-file tokens such as
   foo.metta or bench.act must be left unchanged. The returned pointer is
   either the original token or an arena-owned canonical copy. */
const char *parser_canonicalize_namespace_token(Arena *a, const char *tok);

/* Dotted names are literal in HE; the other readers retain namespace sugar.
 * The session option also controls legacy parsing and host name publication.
 * A compiled projection can select its policy without changing the session. */
bool parser_set_namespace_sugar_enabled(bool enabled);
/* Scoped source-token interpretation for native document/form readers. */
bool parser_set_petta_scalar_policy(bool enabled);
bool parser_namespace_sugar_enabled(void);
void parser_host_projection_v1_set_namespace_sugar(
    ParserHostProjectionV1 *projection, bool enabled);

/* Reader option used by he-compat: Rust HE treats slash tokens such as 2/4 as
   ordinary symbols unless an operation explicitly interprets them. */
bool parser_set_rational_literals_enabled(bool enabled);
bool parser_set_he_fixed_numbers(bool enabled);
bool parser_set_he_number_grammar(bool enabled);
bool parser_set_he_exponent_floats(bool enabled);
bool parser_rational_literals_enabled(void);

/* Prime's reflective syntax: @e, *n, and structurally named $@e variables.
   Other language profiles retain their own reader. */
bool parser_set_universal_name_syntax_enabled(bool enabled);
bool parser_universal_name_syntax_enabled(void);
/* CeTTa's list syntax [x y]; off in the compatibility profiles, where
 * [a,b] is one symbol. */
bool parser_set_list_syntax_enabled(bool enabled);
bool parser_list_syntax_enabled(void);

/* Prime's bare `$` is a fresh anonymous variable.  Literal and shared modes
   remain internal tournament controls.  Every mode is deliberately inactive
   unless Prime's universal-name syntax is enabled, so it cannot alter an HE
   reader. */
typedef enum {
    PARSER_BARE_DOLLAR_SYMBOL = 0,
    PARSER_BARE_DOLLAR_FRESH_VARIABLE,
    PARSER_BARE_DOLLAR_SHARED_VARIABLE,
} ParserBareDollarMode;

ParserBareDollarMode parser_set_bare_dollar_mode(ParserBareDollarMode mode);
ParserBareDollarMode parser_bare_dollar_mode(void);

/* How a thread reads text: the installed document reader, which several
 * threads may use at once, and every syntax option above.  A worker that runs
 * a part of a program reads as the thread that started it does. */
typedef struct {
    ParserDocumentIdsBackend document;
    ParserRawSourceScanner raw_source;
    ParserBareDollarMode bare_dollar;
    uint8_t he_numbers;
    bool document_active;
    bool rational_literals;
    bool runtime_data_symbols;
    bool universal_names;
    bool lists;
    bool namespace_sugar;
    bool petta_scalars;
} ParserSettings;
ParserSettings parser_settings_current(void);
void parser_settings_install(const ParserSettings *settings);

typedef enum {
    PARSER_SYNTAX_QUOTE,
    PARSER_SYNTAX_UNQUOTE,
    PARSER_SYNTAX_VAR,
    PARSER_SYNTAX_REF,
    PARSER_SYNTAX_EXEC,
} ParserSyntaxFormKind;

typedef struct {
    ParserSyntaxFormKind kind;
    const char *compact;
    const char *expanded;
} ParserSyntaxFormSpec;

typedef enum {
    PARSER_SYNTAX_PRINT_COMPACT,
    PARSER_SYNTAX_PRINT_EXPANDED,
} ParserSyntaxPrintMode;

/* One notation ledger is shared by reader lowering and both printers. */
const ParserSyntaxFormSpec *parser_syntax_form_specs(size_t *count_out);

/* Parse one complete source form. A leading top-level ! is represented as
   (syn:exec form), so source directives remain ordinary inspectable data. */
Atom *parser_read_source_form(Arena *a, const char *text);
Atom *parser_read_source_form_n(Arena *a, const char *text, size_t text_len);

/* Render reader-admissible syntax. Returns NULL for runtime-only grounded
   handles, whose debug renderings are intentionally not reader syntax. */
char *parser_render_syntax(Arena *a, Atom *atom, ParserSyntaxPrintMode mode);
/* The rendered bytes exactly, with their length: a string printed raw keeps
 * its NUL. */
char *parser_render_syntax_bytes(Arena *a, Atom *atom,
                                 ParserSyntaxPrintMode mode, size_t *len_out);

bool parser_syn_exec_payload(Atom *form, Atom **payload_out);
bool parser_syn_exec_payload_id(const TermUniverse *universe, AtomId form_id,
                                AtomId *payload_out);

#endif /* CETTA_PARSER_H */
