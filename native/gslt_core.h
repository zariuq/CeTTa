#ifndef CETTA_GSLT_CORE_H
#define CETTA_GSLT_CORE_H

/*
 * The GSLT core: language definitions (LangDef) and their manifests, locks
 * and artifacts; authored parsers; parsing, recognition and runs over input
 * bytes; LanguageDef terms, their admission and rewrite steps; compositions
 * of GSLT presentations and their tcalc rendering.  It works on terms and
 * arenas (atom.h) and nothing else of an evaluator: it compiles without
 * eval.h, library.h or space.h (make test-gslt-core-host-neutral).  A host
 * binds it; MeTTa's binding is native/langdef_module.c.
 *
 * Values go in, and a value or a refusal comes out.  A refusal is data: a
 * code and a message.  The host decides how to show it (MeTTa's binding
 * shows it as an Error atom).  An operation with several outcomes gives a
 * cursor the caller pulls one outcome at a time.
 */

#include "atom.h"
#include "native/deterministic_equation_plan_v1.h"
#include "native/gslt_composition_v1.h"
#include "native/language_def_core_v1.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* ---- refusals ------------------------------------------------------------ */

typedef enum {
    GSLT_CORE_REFUSAL_NONE = 0,
    /* The request is not one the operation accepts: a missing argument, a
     * term outside the language it names, a facility this build lacks. */
    GSLT_CORE_REFUSAL_REQUEST,
    /* An allocation or a stated limit stopped the operation. */
    GSLT_CORE_REFUSAL_RESOURCE,
    /* The operation's own machinery failed or its checks disagreed. */
    GSLT_CORE_REFUSAL_FAILED
} GsltCoreRefusalCode;

#define GSLT_CORE_REFUSAL_MESSAGE_SIZE 1024u

typedef struct {
    GsltCoreRefusalCode code;
    char message[GSLT_CORE_REFUSAL_MESSAGE_SIZE];
} GsltCoreRefusal;

void gslt_core_refusal_clear(GsltCoreRefusal *refusal);
/* Records CODE and MESSAGE in REFUSAL and gives NULL, the value of an
 * operation that refuses. */
Atom *gslt_core_refuse(GsltCoreRefusal *refusal, GsltCoreRefusalCode code,
                       const char *message);
const char *gslt_core_refusal_code_name(GsltCoreRefusalCode code);

/* ---- multi-outcome cursors & host-neutral core operations ----------------- */

typedef enum {
    GSLT_CORE_CURSOR_DONE = 0,
    GSLT_CORE_CURSOR_ITEM = 1,
    GSLT_CORE_CURSOR_REFUSED = 2
} GsltCoreCursorStatus;

typedef struct GsltCoreCursor GsltCoreCursor;
struct CettaAuthoredParserV1;
struct CettaLanguageDefTermV1;

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
/* Pull the next outcome from CURSOR into ARENA.  Returns ITEM with *item_out
 * populated, DONE when exhausted, or REFUSED with REFUSAL populated. */
GsltCoreCursorStatus gslt_core_cursor_next(
    GsltCoreCursor *cursor, Arena *arena,
    Atom **item_out, GsltCoreRefusal *refusal);

/* Whether the cursor's underlying exploration reached contextual fuel zero. */
bool gslt_core_cursor_fuel_exhausted(const GsltCoreCursor *cursor);

/* Release all owned storage of CURSOR (safe on NULL). */
void gslt_core_cursor_close(GsltCoreCursor *cursor);

/* Parse BYTES[0..LEN) with a loaded authored parser handle.  Returns the
 * parse observation value allocated in ARENA, or NULL with REFUSAL populated. */
Atom *gslt_core_parse(
    const struct CettaAuthoredParserV1 *parser,
    const uint8_t *bytes, size_t len,
    Arena *arena, GsltCoreRefusal *refusal);

/* Admit a canonical Pattern wire or a ground term against LANGUAGE at
 * CATEGORY.  Returns (Gslt:Admitted) or (Gslt:Rejected STATUS DETAIL) in
 * ARENA, or NULL with REFUSAL populated on invalid request, malformed wire,
 * or resource exhaustion. */
Atom *gslt_core_admit_pattern(
    const CettaLanguageDefCoreV1 *language,
    const char *category,
    Atom *pattern_wire,
    Arena *arena,
    GsltCoreRefusal *refusal);

Atom *gslt_core_admit_term(
    const CettaLanguageDefCoreV1 *language,
    const char *category,
    Atom *term,
    Arena *arena,
    GsltCoreRefusal *refusal);

/* Alpha-equality of two canonical locally-nameless Patterns.  Bound variables
 * compare by de Bruijn index; lambda and multi-lambda binder display names
 * are ignored while multi-lambda arities, free variables, constructors,
 * explicit substitutions and collections must match. */
bool gslt_core_pattern_alpha_equal(
    const CettaLdPatternV1 *left,
    const CettaLdPatternV1 *right);

/* Decode LEFT_WIRE and RIGHT_WIRE as canonical Patterns and return a boolean
 * Atom in ARENA, or NULL with REFUSAL populated if either wire is malformed. */
Atom *gslt_core_alpha_equal(
    Atom *left_wire, Atom *right_wire,
    Arena *arena, GsltCoreRefusal *refusal);

/* Collect distinct free variable names (FVar) of PATTERN_WIRE in deterministic
 * left-to-right first-occurrence order as a tuple of strings `(n1 n2 ...)`, or
 * NULL with REFUSAL populated if PATTERN_WIRE is malformed. */
Atom *gslt_core_free_names(
    Atom *pattern_wire,
    Arena *arena, GsltCoreRefusal *refusal);

/* Compose an ordered sequence of authored GSLT presentations and compute its
 * backend-independent SHA-256 digest.  Returns
 * `(Gslt:Composition DIGEST PRESENTATION_COUNT OPERATOR_COUNT EQUATION_COUNT REWRITE_COUNT)`
 * in ARENA, or NULL with REFUSAL populated. */
Atom *gslt_core_compose(
    Atom *const *presentations, size_t presentation_count,
    Arena *arena, GsltCoreRefusal *refusal);

/* Open a pull cursor over one-step contextual rewrite outcomes of
 * SOURCE_PATTERN_WIRE under LANGUAGE_TERM, bounded by CONTEXT_FUEL and
 * WORK_LIMIT with external rows decoded from RELATION_ROWS.  Each pulled item
 * is `(Gslt:RewriteOutcome TARGET_PATTERN_WIRE RULE_NAME)`.  Returns NULL with
 * REFUSAL populated on invalid input, unsupported profile, malformed wire, or
 * runner fault. */
GsltCoreCursor *gslt_core_rewrite_steps(
    const struct CettaLanguageDefTermV1 *language_term,
    uint32_t context_fuel, uint64_t work_limit,
    Atom *relation_rows, Atom *source_pattern_wire,
    GsltCoreRefusal *refusal);

/* Compile an ordered sequence of authored GSLT presentations and requested
 * closed entry modes (`RELATION:BITS`) into a host-neutral tcalc program.
 * Returns `(Gslt:TcalcProgram SOURCE_DIGEST RULE_COUNT TEXT)` in ARENA, or
 * NULL with REFUSAL populated. */
Atom *gslt_core_render_tcalc(
    Atom *const *presentations, size_t presentation_count,
    const char *const *entry_modes, size_t entry_mode_count,
    Arena *arena, GsltCoreRefusal *refusal);
#endif

/* ---- parse observations --------------------------------------------------- */

/* A native composition that consumes a parse observation. The observation
 * and its replayed values are borrowed for the duration of the call; the
 * consumer returns its own result, allocated in arena. */
typedef Atom *(*CettaLangdefParseConsumerV1)(void *context, Arena *arena, Atom *observation);

/* ---- language definitions: manifests and locks ---------------------------- */

#define CETTA_LANGDEF_MAX_SOURCES 64u
#define CETTA_LANGDEF_MAX_EXTENSION_SOURCES 64u
#define CETTA_LANGDEF_MAX_EXTENSION_ARTIFACTS 16u

typedef struct {
    const char *name;
    Atom *start;
    const char *pack_relative;
    bool parser_pack_expected_closed;
    bool parser_pack_closure_set;
    const char *lock_relative;
    const char *program_source_relative;
    const char *program_relative;
    const char *import_entry;
    const char *source_category;
    const char *result_category;
    const char *compiled_cursor_relative;
    const char *sources[CETTA_LANGDEF_MAX_SOURCES];
    uint32_t source_len;
    const char *extension_sources[
        CETTA_LANGDEF_MAX_EXTENSION_SOURCES];
    uint32_t extension_source_len;
    const char *extension_artifact_roles[
        CETTA_LANGDEF_MAX_EXTENSION_ARTIFACTS];
    const char *extension_artifact_relatives[
        CETTA_LANGDEF_MAX_EXTENSION_ARTIFACTS];
    uint32_t extension_artifact_len;
} CettaLangDefManifestV1;

typedef struct {
    const char *manifest_sha256;
    const char *pack_file_sha256;
    const char *source_digest;
    const char *compiler_digest;
    const char *environment_digest;
    const char *pack_digest;
    const char *program_source_path;
    const char *program_source_sha256;
    const char *program_sha256;
    const char *compiled_cursor_source_sha256;
    const char *source_paths[CETTA_LANGDEF_MAX_SOURCES];
    const char *source_sha256s[CETTA_LANGDEF_MAX_SOURCES];
    uint32_t source_len;
    const char *extension_source_paths[
        CETTA_LANGDEF_MAX_EXTENSION_SOURCES];
    const char *extension_source_sha256s[
        CETTA_LANGDEF_MAX_EXTENSION_SOURCES];
    uint32_t extension_source_len;
    const char *extension_artifact_roles[
        CETTA_LANGDEF_MAX_EXTENSION_ARTIFACTS];
    const char *extension_artifact_paths[
        CETTA_LANGDEF_MAX_EXTENSION_ARTIFACTS];
    const char *extension_artifact_sha256s[
        CETTA_LANGDEF_MAX_EXTENSION_ARTIFACTS];
    uint32_t extension_artifact_len;
} CettaLangDefLockV1;

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
typedef enum {
    CETTA_LANGDEF_RUN_V1_ERROR = 0,
    CETTA_LANGDEF_RUN_V1_ACCEPTED,
    CETTA_LANGDEF_RUN_V1_ACCEPTED_INCOMPLETE,
    CETTA_LANGDEF_RUN_V1_REJECTED,
    CETTA_LANGDEF_RUN_V1_INCOMPLETE,
    CETTA_LANGDEF_RUN_V1_UNSUPPORTED
} CettaLangDefRunStatusV1;

typedef enum {
    CETTA_LANGDEF_PROOF_EXECUTION_V1_AUTHORITY = 0,
    CETTA_LANGDEF_PROOF_EXECUTION_V1_FRAME_CACHE_DIAGNOSTIC = 1,
    CETTA_LANGDEF_PROOF_EXECUTION_V1_GENERATED_RELATIONAL_AUDIT = 2
} CettaLangDefProofExecutionV1;

/* A run's outcome: its status, and its value or, when the run refused,
 * its refusal (result NULL, status CETTA_LANGDEF_RUN_V1_ERROR). */
typedef struct {
    CettaLangDefRunStatusV1 status;
    Atom *result;
    GsltCoreRefusal refusal;
} CettaLangDefRunReceiptV1;
#endif

bool cetta_langdef_text_arg(Atom *atom, const char **out);
bool cetta_langdef_expr_head(const Atom *atom, const char *head,
                             CettaExprLen arity);
bool cetta_langdef_slurp(const char *path, uint8_t **bytes_out,
                         size_t *len_out, char *error, size_t error_size);
/* The primitives LangDef programs run with: the structural data primitives
 * and the str: operations, each with the class of its value. */
extern const CettaDeterministicVocabularyV1
    cetta_langdef_deterministic_vocabulary_v1;
/* The deterministic equations a digest manifest lists, loaded with the
 * LangDef vocabulary.  Each line of the manifest is "<sha256> <file>", a file
 * beside the manifest, in load order.  NULL with the reason when there is no
 * manifest, it lists no file or more than CETTA_LANGDEF_MAX_EXTENSION_SOURCES,
 * a listed file no longer has its digest (it is stale), or the runner does
 * not admit the equations.  A language module ships its prepared equations
 * this way. */
CettaDeterministicEquationPlanV1 *
cetta_langdef_deterministic_equations_load_manifest_v1(
    const char *manifest_path, char *reason, size_t reason_size);
bool cetta_langdef_sha256_file(const char *path, char digest[65],
                               char *error, size_t error_size);
/* The SHA-256 of the generated C the compiled cursor at PATH was compiled
 * from, which the cursor carries behind its marker
 * (CETTA_LANGDEF_COMPILED_SOURCE_MARKER_V1): what a lock seals the cursor by,
 * the same whatever compiler built it.  Read from the file; the cursor is not
 * loaded. */
bool cetta_langdef_compiled_cursor_source_sha256(const char *path,
                                                 char digest[65],
                                                 char *error,
                                                 size_t error_size);
bool cetta_langdef_path_join(const char *base_file, const char *relative,
                             char output[], size_t output_size,
                             char *error, size_t error_size);
Atom *cetta_langdef_read_single_form(const char *path, Arena *arena,
                                     char *error, size_t error_size);
bool cetta_langdef_manifest_parse(Atom *root, CettaLangDefManifestV1 *out,
                                  char *error, size_t error_size);
bool cetta_langdef_lock_parse(Atom *root, CettaLangDefLockV1 *out,
                              char *error, size_t error_size);
bool cetta_langdef_validate_manifest_v1(const char *manifest_path,
                                        char *error, size_t error_size);

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
bool cetta_langdef_run_bytes_v1(
    const char *manifest_path,
    const uint8_t *bytes, size_t len,
    const char *source_path,
    Arena *arena, CettaLangDefRunReceiptV1 *receipt,
    char *error, size_t error_size);
bool cetta_langdef_run_bytes_with_proof_execution_v1(
    const char *manifest_path,
    const uint8_t *bytes, size_t len,
    const char *source_path,
    CettaLangDefProofExecutionV1 proof_execution,
    Arena *arena, CettaLangDefRunReceiptV1 *receipt,
    char *error, size_t error_size);
bool cetta_langdef_run_file_v1(
    const char *manifest_path, const char *source_path,
    Arena *arena, CettaLangDefRunReceiptV1 *receipt,
    char *error, size_t error_size);
bool cetta_langdef_run_file_with_proof_execution_v1(
    const char *manifest_path, const char *source_path,
    CettaLangDefProofExecutionV1 proof_execution,
    Arena *arena, CettaLangDefRunReceiptV1 *receipt,
    char *error, size_t error_size);
#endif

#endif /* CETTA_GSLT_CORE_H */
