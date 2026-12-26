#ifndef CETTA_GSLT2PARSE_PARSER_PACK_NATIVE_V1_H
#define CETTA_GSLT2PARSE_PARSER_PACK_NATIVE_V1_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "lib_parse_native_grammar.h"
#include "parser_pack_abi_v1.h"

typedef enum {
    PPNATIVE_V1_COMPLETED = 0,
    PPNATIVE_V1_UNSUPPORTED_OPEN_PACK = 1,
    PPNATIVE_V1_RECOGNIZER_LIMIT = 2,
    PPNATIVE_V1_REPLAY_DEPTH = 3,
    PPNATIVE_V1_RESULT_LIMIT = 4,
    /* A root-reachable symbol dependency is cyclic. Recognition and the
       packed forest remain valid; finite semantic replay is not supplied. */
    PPNATIVE_V1_CYCLIC_FOREST = 5
} PPNativeV1Outcome;

typedef struct {
    CettaLpNativeUtf8Terminal *terminals;
    CettaLpNativeUnicodeRange **owned_ranges;
    uint32_t len;
} PPNativeV1TerminalPlan;

/*
 * A prepared ParserPack owns its terminal plan and both native parser tables.
 * The pack and start-state atoms are borrowed and must remain alive and
 * immutable while the prepared value is in use.  Every parse rechecks the
 * frozen provenance, pack digest, and canonical start-state identity.
 */
typedef struct {
    void *implementation;
} PPNativeV1Prepared;

typedef struct {
    const PPABIV1Pack *pack;
    const Atom *start_state;
    uint32_t start_state_id;
    const PPNativeV1TerminalPlan *terminal_plan;
    const CettaLpNativeGllPrepared *gll;
    const CettaLpNativeGlrPrepared *glr;
} PPNativeV1PreparedView;

/*
 * A prepared start-state family owns one GLL and one GLR recognizer for each
 * distinct start state over the same immutable native grammar.  The caller's
 * binding digest identifies the LanguageDef-derived plan that produced the
 * grammar.  Repreparing an identical grammar/binding/start set is a cache hit;
 * failed replacement leaves the previous family intact.
 */
typedef struct {
    void *implementation;
} PPNativeV1PreparedStartFamily;

typedef struct {
    uint32_t terminal_id;
    Atom *identity;
} PPNativeV1TerminalExtension;

typedef struct {
    uint32_t state_id;
    Atom *identity;
} PPNativeV1StateExtension;

typedef struct {
    uint32_t production_id;
    Atom *identity;
    uint32_t lhs_state_id;
    const PPABIV1Item *items;
    uint32_t item_len;
    Atom *action;
} PPNativeV1ProductionExtension;

typedef struct {
    const PPNativeV1StateExtension *states;
    uint32_t state_len;
    const PPNativeV1TerminalExtension *terminals;
    uint32_t terminal_len;
    const PPNativeV1ProductionExtension *productions;
    uint32_t production_len;
    Atom *const *witness_values;
    uint32_t witness_len;
} PPNativeV1ForestExtension;

typedef struct {
    const Atom *state;
    const Atom *tag;
    /* Optional, already declared base state consumed before the token.
     * Its value is omitted from the token's semantic projection. */
    const Atom *prefix_state;
} PPNativeV1TokenBindingInput;

/* An owned grammar binding for externally recognized whole tokens. It uses
 * the ordinary forest-extension wire and supplies no scalar placeholder.
 * Witness values are input-specific and remain outside this immutable plan. */
typedef struct {
    Arena arena;
    PPNativeV1StateExtension *states;
    PPNativeV1TerminalExtension *terminals;
    PPNativeV1ProductionExtension *productions;
    PPABIV1Item *items;
    PPNativeV1ForestExtension extension;
} PPNativeV1TokenBindingPlan;

void ppnative_v1_token_binding_plan_init(PPNativeV1TokenBindingPlan *plan);
void ppnative_v1_token_binding_plan_free(PPNativeV1TokenBindingPlan *plan);

Atom *ppnative_v1_token_binding_plan_export_storage(
    Arena *, const PPNativeV1TokenBindingPlan *, char *, size_t);
bool ppnative_v1_token_binding_plan_import_storage(
    PPNativeV1TokenBindingPlan *, const PPABIV1Pack *, Atom *, char *, size_t);

/* Failure leaves out unchanged. A state already defined by a base grammar
 * production is not an external token state. Unreferenced declared tokens
 * receive real extension states, so they are retained rather than erased. */
bool ppnative_v1_token_binding_plan_build(
    const PPABIV1Pack *pack, const Atom *start,
    const PPNativeV1TokenBindingInput *inputs, uint32_t input_len,
    PPNativeV1TokenBindingPlan *out, char *error_buf, size_t error_buf_size);

/*
 * One replay scope validates a shared forest extension before replaying a
 * batch. The pack, extension, their arrays, and all referenced atoms are
 * borrowed and must remain alive and immutable until the scope is freed.
 * This scope is local to that batch; it is not a cache across source inputs.
 * Failed preparation leaves the previous binding intact. Each finish checks
 * the borrowed metadata and validates the individual forest as usual.
 */
typedef struct {
    void *implementation;
} PPNativeV1ReplayScope;

/* A pure, input-local observation on one symbol/production family. Rejected
 * families contribute no selected derivations. Recognition, source positions
 * and every record of the original forest remain unchanged. The callback and
 * its context are borrowed only until the selected replay returns. */
typedef struct {
    bool (*accepts)(void *context, const PPABIV1Pack *pack,
                    const CettaLpNativeUtf8Forest *forest,
                    uint32_t symbol_node, uint32_t production_index);
    void *context;
} PPNativeV1FamilySelection;

typedef struct {
    Arena arena;
    PPNativeV1Outcome outcome;
    CettaLpNativeUtf8Forest forest;
    Atom *canonical_forest;
    bool canonical_forest_materialized;
    Atom **semantic_results;
    uint32_t semantic_result_len;
    bool accepted;
    /* Set by a caller that reads only the values, before the parse: the
     * forest then gets no digest, which costs more than the parse. */
    bool without_identity;
    char forest_digest[65];
    char detail[512];
} PPNativeV1Result;

void ppnative_v1_result_init(PPNativeV1Result *result);
void ppnative_v1_result_free(PPNativeV1Result *result);

void ppnative_v1_prepared_init(PPNativeV1Prepared *prepared);
void ppnative_v1_prepared_free(PPNativeV1Prepared *prepared);
bool ppnative_v1_prepare(PPNativeV1Prepared *prepared,
                         const PPABIV1Pack *pack,
                         const Atom *start_state,
                         char *error_buf,
                         size_t error_buf_size);
bool ppnative_v1_prepared_view(
    const PPNativeV1Prepared *prepared,
    PPNativeV1PreparedView *view,
    char *error_buf,
    size_t error_buf_size);
/* The owner keeps the pack and start immutable until the last parse finishes.
 * Unlike prepared_view, this does not re-render or audit borrowed authorities. */
bool ppnative_v1_prepared_immutable_view(
    const PPNativeV1Prepared *prepared, PPNativeV1PreparedView *view);
/* Restore an immutable preparation by copying its stored terminal decisions
 * and GLL/GLR programs. The enclosing owner retains pack for its lifetime.
 * This does not rebuild classes, FIRST/FOLLOW, LR tables or provenance. */
bool ppnative_v1_prepared_import_programs(
    PPNativeV1Prepared *out, const PPABIV1Pack *pack, uint32_t start_state_id,
    const PPNativeV1TerminalPlan *terminals,
    const CettaLpNativeGllProgram *gll, const CettaLpNativeSlrProgram *glr,
    char *error, size_t error_size);
uint32_t ppnative_v1_prepared_table_build_count(
    const PPNativeV1Prepared *prepared);

void ppnative_v1_prepared_start_family_init(
    PPNativeV1PreparedStartFamily *family);
void ppnative_v1_prepared_start_family_free(
    PPNativeV1PreparedStartFamily *family);
bool ppnative_v1_prepared_start_family_prepare(
    PPNativeV1PreparedStartFamily *family,
    const CettaLpNativeGrammar *grammar,
    const char *binding_digest,
    const uint32_t *start_state_ids,
    uint32_t start_state_len,
    char *error_buf,
    size_t error_buf_size);
bool ppnative_v1_prepared_start_family_import_programs(
    PPNativeV1PreparedStartFamily *out, const char *binding_digest,
    const CettaLpNativeGllProgram *gll, const CettaLpNativeSlrProgram *glr,
    char *error, size_t error_size);
bool ppnative_v1_prepared_start_family_lookup(
    const PPNativeV1PreparedStartFamily *family,
    const char *binding_digest,
    uint32_t start_state_id,
    const CettaLpNativeGllPrepared **gll,
    const CettaLpNativeGlrPrepared **glr,
    char *error_buf,
    size_t error_buf_size);
uint32_t ppnative_v1_prepared_start_family_len(
    const PPNativeV1PreparedStartFamily *family);
uint32_t ppnative_v1_prepared_start_family_build_count(
    const PPNativeV1PreparedStartFamily *family);

void ppnative_v1_terminal_plan_free(PPNativeV1TerminalPlan *plan);
bool ppnative_v1_class_ranges_build(
    const PPABIV1Pack *pack,
    Atom *class_expression,
    CettaLpNativeUnicodeRange **out_ranges,
    uint32_t *out_range_len,
    char *error_buf,
    size_t error_buf_size);
bool ppnative_v1_terminal_plan_build(const PPABIV1Pack *pack,
                                     PPNativeV1TerminalPlan *plan,
                                     char *error_buf,
                                     size_t error_buf_size);
bool ppnative_v1_grammar_build(const PPABIV1Pack *pack,
                               CettaLpNativeGrammar *grammar);
bool ppnative_v1_grammar_extend(
    const PPABIV1Pack *pack,
    const PPNativeV1ForestExtension *extension,
    CettaLpNativeGrammar *grammar,
    char *error_buf,
    size_t error_buf_size);
int32_t ppnative_v1_state_find(const PPABIV1Pack *pack,
                               const Atom *state);
int32_t ppnative_v1_state_find_extended(
    const PPABIV1Pack *pack,
    const PPNativeV1ForestExtension *extension,
    const Atom *state);

bool ppnative_v1_start_is_closed_extended(
    const PPABIV1Pack *pack,
    const Atom *start_state,
    const PPNativeV1ForestExtension *extension,
    char *error_buf,
    size_t error_buf_size);

/* Execute one validated ParserPack action tree without running a parser. */
bool ppnative_v1_apply_action_term(Arena *arena,
                                   Atom *action,
                                   Atom *const *values,
                                   uint32_t value_len,
                                   Atom **out,
                                   char *error_buf,
                                   size_t error_buf_size);

bool ppnative_v1_finish(PPNativeV1Result *result,
                        const PPABIV1Pack *pack,
                        const Atom *start_state,
                        uint32_t replay_depth,
                        uint32_t result_limit,
                        char *error_buf,
                        size_t error_buf_size);

/* Replay a fresh native forest against its immutable compiled owner. No
 * canonical evidence or digest is constructed. Equal-valued derivations
 * remain distinct. External forest data must use the checked finish APIs.
 * The values share the witness values of `extension`, which must live until
 * the results are read for the last time; freeing the result reads none. */
bool ppnative_v1_finish_values(
    PPNativeV1Result *result, const PPABIV1Pack *pack,
    const PPNativeV1ForestExtension *extension,
    uint32_t replay_depth, uint32_t result_limit,
    char *error_buf, size_t error_buf_size);

/* Apply the declared family observation before child-product expansion. The
 * returned values retain derivation order and multiplicity. A NULL selection
 * is the ordinary unrestricted replay. An accepted raw forest may have no
 * selected values; this is not a recognizer rejection. */
bool ppnative_v1_finish_values_selected(
    PPNativeV1Result *result, const PPABIV1Pack *pack,
    const PPNativeV1ForestExtension *extension,
    uint32_t replay_depth, uint32_t result_limit,
    const PPNativeV1FamilySelection *selection,
    char *error_buf, size_t error_buf_size);

/* The values of a deterministic corridor's postfix derivation trace. Each
 * step is replayed exactly as the forest replay replays the corresponding
 * node of a tree-shaped forest: terminal values, production actions and
 * span materialization. This route requires replay_depth == UINT32_MAX;
 * bounded replay uses the forest route. Selection, if supplied, must depend
 * only on the production, input scalars and the current node's scalar
 * boundaries. Its one-node view does not expose forest topology or original
 * node identities. Other observers use ppnative_v1_finish_values_selected.
 * result->forest carries the parsed input; result->accepted is the caller's. */
bool ppnative_v1_finish_values_trace(
    PPNativeV1Result *result, const PPABIV1Pack *pack,
    const CettaLpNativeLrTrace *trace, uint32_t replay_depth, uint32_t result_limit,
    const PPNativeV1FamilySelection *selection,
    char *error_buf, size_t error_buf_size);

bool ppnative_v1_finish_extended(
    PPNativeV1Result *result,
    const PPABIV1Pack *pack,
    const Atom *start_state,
    const PPNativeV1ForestExtension *extension,
    uint32_t replay_depth,
    uint32_t result_limit,
    char *error_buf,
    size_t error_buf_size);

void ppnative_v1_replay_scope_init(PPNativeV1ReplayScope *scope);
void ppnative_v1_replay_scope_free(PPNativeV1ReplayScope *scope);
bool ppnative_v1_replay_scope_prepare(
    PPNativeV1ReplayScope *scope,
    const PPABIV1Pack *pack,
    const PPNativeV1ForestExtension *extension,
    char *error_buf,
    size_t error_buf_size);
bool ppnative_v1_finish_in_scope(
    PPNativeV1Result *result,
    const PPNativeV1ReplayScope *scope,
    const Atom *start_state,
    uint32_t replay_depth,
    uint32_t result_limit,
    char *error_buf,
    size_t error_buf_size);

/*
 * Materialize the backend-neutral canonical `pf-v1` term for an already
 * completed result.  Ordinary parsing retains only a digest above its small
 * hot-path threshold; evidence consumers may opt into a larger explicit
 * bound.  Failure leaves `canonical_forest_materialized` false.
 */
bool ppnative_v1_materialize_canonical_forest(
    PPNativeV1Result *result,
    const PPABIV1Pack *pack,
    const Atom *start_state,
    uint32_t item_limit,
    char *error_buf,
    size_t error_buf_size);

bool ppnative_v1_materialize_canonical_forest_extended(
    PPNativeV1Result *result,
    const PPABIV1Pack *pack,
    const Atom *start_state,
    const PPNativeV1ForestExtension *extension,
    uint32_t item_limit,
    char *error_buf,
    size_t error_buf_size);

#endif
