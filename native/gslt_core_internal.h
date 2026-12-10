#ifndef CETTA_GSLT_CORE_INTERNAL_H
#define CETTA_GSLT_CORE_INTERNAL_H

/* What the GSLT core's files share with each other and with its MeTTa
 * binding (native/langdef_module.c): the resources a language, a term
 * language and an authored parser are loaded into, and the functions
 * one file defines for another.  The public interface is
 * native/gslt_core.h. */

#include "native/gslt_core.h"
#include "native/prepared_artifact_v1.h"
#include "lang.h"
#include "native/grammar_canonical_bnf_v1.h"

#include "native_sha256.h"
#include "str_natives.h"
#include "parser.h"

#include "parser_pack_abi_stream_v1.h"
#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
#include "native/language_def_contextual_runner_v1.h"
#include "native/language_def_core_v1.h"
#include "native/language_def_ground_term_v1.h"
#include "native/language_def_parser_pack_v1.h"
#include "native/parser_token_runtime_v1.h"
#include "native/parser_token_ast_v1.h"
#include "native/parser_baked_v1.h"
#include "native/language_def_pattern_atom_v1.h"
#include "native/language_def_pattern_admission_v1.h"
#include "native/gslt_petta_direct_v1.h"
#include "native/deterministic_equation_plan_v1.h"
#include "native/decimal_value_v1.h"
#include "native/ebnf_derivation_projection_native_v1.h"
#include "native/utf8_scalar_v1.h"
#include "native/operational_language_def_v1.h"
#include "native/structural_tree_relabel_v1.h"
#include "native/syntax_gslt_v1.h"
#include "native/source_compiler_module_v1.h"
#include "native/source_parser_plan_v1.h"
#include "native/lbnf_document_v1.h"
#include "native/module_value_v1.h"
#include "native/module_package_v1.h"
#include "native/source_input_view_v1.h"
#include "native/source_occurrence_view_v1.h"
#include "native/module_value_internal_v1.h"
#include "native/module_fields_v1.h"
#include "native_handle.h"
#include "finite_horn_ground_term_v1.h"
#include "parser_pack_gll_v1.h"
#include "parser_pack_glr_v1.h"
#endif
#include "native/langdef_compiled_cursor_v1.h"
#if !defined(CETTA_LANGDEF_ARTIFACT_ONLY) && !defined(CETTA_NO_STDLIB)
#define CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME 1
#include "finite_horn_answer_stream_v1.h"
#include "parser_pack_guard_evidence_stream_v1.h"
#include "parser_pack_guarded_lexical_exec_v1.h"
#include "parser_occurrence_file_resolver_v1.h"
#include "parser_occurrence_source_composition_v1.h"
#include "first_order_frame_decoder_v1.h"
#include "oslf_native_type_plan_v1.h"
#include "oslf_native_type_vm_v1.h"
#include "certificate_gslt_plan_v1.h"
#include "certificate_gslt_relational_assertion_v1.h"
#include "certificate_gslt_relational_machine_v1.h"
#include "certificate_gslt_relational_runtime_v1.h"
#include "certificate_gslt_sequence_evidence_v1.h"
#include "proof_storage_plan_v1.h"
#include <dlfcn.h>
#endif

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#define LANGDEF_HANDLE_KIND "cetta.langdef.v1"
#define LANGUAGE_DEF_TERM_HANDLE_KIND "cetta.language-def-term.v1"
#define AUTHORED_PARSER_HANDLE_KIND "cetta.authored-parser.v1"
#define STRUCTURAL_TREE_RELABEL_HANDLE_KIND \
    "cetta.structural-tree-relabel.v1"
#define DETERMINISTIC_EQUATION_HANDLE_KIND \
    "cetta.deterministic-equations.v1"
#define GSLT_CORE_CURSOR_HANDLE_KIND \
    "cetta.gslt-core-cursor.v1"
#define LANGDEF_MINIMUM_WORK_LIMIT UINT64_C(4000000)
#define LANGDEF_WORK_PER_SOURCE_BYTE UINT64_C(64)
#define LANGDEF_DEFAULT_REPLAY_DEPTH 4096u
#define LANGDEF_DEFAULT_RESULT_LIMIT 65536u
#define LANGDEF_DEFAULT_INCLUDE_DEPTH 4096u
#define LANGDEF_DEFAULT_PROOF_RULE_ATTEMPTS UINT64_C(100000000)
#define LANGDEF_GENERATED_PROOF_GOAL_DEPTH UINT32_MAX

typedef struct {
    PPABIV1Wire wire;
    PPABIV1Pack pack;
    char *name;
    char *manifest_path;
    char *pack_path;
    char *program_path;
    char *import_entry;
    char *source_category;
    char *result_category;
    char *compiled_cursor_path;
    char *proof_machine_native_types_path;
    char *proof_generated_runtime_path;
    char manifest_sha256[65];
    char pack_file_sha256[65];
#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
    CettaOperationalLanguageDefV1 source_language_wire;
    CettaLanguageDefCoreV1 source_language;
    bool source_language_ready;
    CettaOperationalLanguageDefV1 result_language_wire;
    CettaLanguageDefCoreV1 result_language;
    bool result_language_ready;
#endif
#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
    void *compiled_cursor_handle;
    const CettaLangDefCompiledCursorV1 *compiled_cursor;
    PPGuardedLexCursorV1Program compiled_program;
    PPOccurrenceFoldV1Plan compiled_fold;
    PPOccurrenceSpanMaskV1Plan compiled_span_mask;
    PPRelationalStateProgramV1Plan compiled_state;
    PPSourceResolutionControlV1Plan compiled_source_control;
    FHAnswerStreamV1 parser_lexical_answers;
    FHAnswerStreamV1 parser_guard_answers;
    FHAnswerStreamV1 parser_guarded_answers;
    RSNFAV1Plan parser_lexical_nfa;
    RSNFAV1Plan parser_guard_nfa;
    PPLexV1Plan parser_lexical_plan;
    PPGuardEvidenceWireV1 parser_guard_evidence;
    PPGuardPlanV1 parser_guard_plan;
    PPGuardedLexV1Plan parser_guarded_plan;
    PPGuardedLexExecV1Plan parser_guarded_exec;
    PPCertificateGSLTPlanV1 proof_plan;
    PPCertificateGSLTSequenceEvidenceABIV1 proof_evidence;
    PPCertificateGSLTRelationalAssertionPlanV1 proof_relational;
    PPOSLFNativeTypePlanV1 proof_native_types;
    PPOSLFNativeTypePlanV1 proof_machine_native_types;
    PPOSLFNativeTypeVMV1 proof_machine_vm;
    PPCertificateGSLTRelationalRuntimeV1 proof_generated_runtime;
    PPProofStoragePlanV1 proof_storage_plan;
    PPCertificateGSLTRelationalMachineV1Workspace proof_workspace;
    const PPProofPreparedActionCaseV1 *proof_exact_action_cases;
    uint32_t proof_exact_action_case_len;
    PPFirstOrderFrameDecoderV1 *proof_frame_decoders;
    PPRelationalStackProofV1CacheAdmission *proof_frame_cache_admissions;
    uint32_t proof_frame_decoder_len;
    bool compiled_program_ready;
    bool compiled_fold_ready;
    bool compiled_span_mask_ready;
    bool compiled_state_ready;
    bool compiled_source_control_ready;
    bool parser_guarded_exec_initialized;
    bool parser_guarded_exec_ready;
    bool proof_plan_ready;
    bool proof_evidence_ready;
    bool proof_relational_ready;
    bool proof_native_types_ready;
    bool proof_machine_native_types_ready;
    bool proof_machine_vm_ready;
    bool proof_generated_runtime_ready;
    bool proof_storage_plan_ready;
    bool proof_workspace_ready;
    bool proof_frame_decoders_ready;
    bool proof_frame_cache_admissions_ready;
    bool proof_extension_ready;
#endif
} CettaLangDefV1;

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
typedef struct CettaLanguageDefTermV1 {
    CettaOperationalLanguageDefV1 wire;
    CettaLanguageDefCoreV1 language;
    CettaLdCrV1Program contextual_program;
    CettaLdCrV1Status contextual_status;
    bool contextual_ready;
    char contextual_error[256];
} CettaLanguageDefTermV1;

typedef struct CettaAuthoredParserV1 {
    CettaOperationalLanguageDefV1 wire;
    CettaLanguageDefCoreV1 language;
    CettaOpLangV1Document profile_document;
    CettaLdParserProfileV1 profile;
    CettaLdParserPackV1 compiled;
    PPNativeV1Prepared prepared;
    CettaParserTokenRuntimeV1 token_runtime;
    CettaLpNativePredictiveProgram predictive;
    bool predictive_ready;
    char *name;
    /* The host's cache that shares this parser between its users (MeTTa's
     * binding: its library context), NULL when the parser is unshared. */
    void *cache_context;
    struct CettaAuthoredParserV1 *cache_next;
    uint32_t users;
    bool preparation_ready;
    bool corridor_licensed;
    Arena storage;
    Atom *syntax_value;
    char syntax_key[65];
    /* Restored programs share by their actual immutable carrier bytes, not
     * by source provenance alone or by an unaudited stored digest. */
    uint8_t *artifact_bytes;
    size_t artifact_length;
    /* The baked parser a library instance retains, and that handle. */
    const CettaBakedParserV1 *library_baked;
    uint64_t library_handle;
} CettaAuthoredParserV1;

typedef enum {
    PARSER_STRATEGY_GENERAL_V1 = 0,
    PARSER_STRATEGY_AUTO_V1,
    PARSER_STRATEGY_PREDICTIVE_V1
} CettaParserStrategyV1;

typedef struct {
    CettaAuthoredParserV1 *owner;
    CettaParserStrategyV1 strategy;
} CettaParserInstanceV1;

typedef struct {
    CettaLdTextV1 relation;
    uint64_t receipt_id;
    CettaLdPatternV1 *tuple;
    uint32_t tuple_len;
} CettaLanguageDefRelationRowV1;

typedef struct {
    CettaLanguageDefRelationRowV1 *rows;
    uint32_t len;
} CettaLanguageDefRelationEnvV1;

typedef struct {
    uint32_t remaining_work;
    char *error;
    size_t error_size;
} AuthoredParserStructuredValueContext;

typedef CettaDeterministicPrimitiveResultV1 (*LangdefPrimitiveHandler)(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size);

#endif

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
void language_def_term_resource_free(void *opaque);

const char *authored_parser_strategy_name(CettaParserStrategyV1 strategy);

bool authored_parser_instance_predictive(const CettaParserInstanceV1 *instance);

Atom *authored_parser_predictive_witness(Arena *arena, const CettaAuthoredParserV1 *owner);

void language_def_relation_env_free(
    CettaLanguageDefRelationEnvV1 *environment);

void structural_tree_relabel_resource_free(void *opaque);

bool structural_tree_relabel_resource_load_composition(
    const char *composition_path, const char *entry_operator,
    const char *label_operator, CettaStructuralTreeRelabelV1 **out,
    CettaStructuralTreeRelabelV1Status *status,
    char *error, size_t error_size);

void deterministic_equation_resource_free(void *opaque);

CettaLanguageDefTermV1 *language_def_term_resource_load(
    const char *path, char *error, size_t error_size);

CettaAuthoredParserV1 *authored_parser_resource_alloc(
    char *error, size_t error_size);

bool authored_parser_resource_decode(
    CettaAuthoredParserV1 *resource,
    char *error, size_t error_size);

bool authored_parser_resource_finish(
    CettaAuthoredParserV1 *resource, char *error, size_t error_size);

CettaOpLangV1SExpr *authored_parser_structured_value_decode(
    Atom *value, AuthoredParserStructuredValueContext *context,
    char authority_sha256[65]);

bool authored_parser_structured_value_decode_language(
    CettaOperationalLanguageDefV1 *out, Atom *value,
    char *error, size_t error_size);

bool authored_parser_structured_value_decode_document(
    CettaOpLangV1Document *out, Atom *value,
    char *error, size_t error_size);

CettaLanguageDefTermV1 *language_def_term_resource_from_value(
    Atom *value, char *error, size_t error_size);

Atom *authored_parser_store_source(Arena *arena, const CettaOpLangV1SExpr *root);

bool authored_parser_artifact_digest(const uint8_t *bytes, size_t length, char out[65]);

bool authored_parser_freeze_bytes(const CettaAuthoredParserV1 *resource,
    CettaParserStrategyV1 strategy,
    uint8_t **bytes, size_t *length, char digest[65], char *error, size_t error_size);

bool authored_parser_stored_grammar_matches(
    const CettaLdParserPackV1 *compiled, const CettaLpNativeGllProgram *grammar,
    char *error, size_t error_size);

bool authored_parser_publish_artifact(const char *path, const uint8_t *bytes,
    size_t length, char *error, size_t error_size);

#endif
bool langdef_set_error(char *buffer, size_t size,
                              const char *format, ...);

void gslt_core_refusal_clear(GsltCoreRefusal *refusal);

Atom *gslt_core_refuse(GsltCoreRefusal *refusal, GsltCoreRefusalCode code,
                       const char *message);

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
uint64_t langdef_source_work_limit(size_t source_len);

uint32_t langdef_source_work_limit_u32(size_t source_len);

#endif
bool cetta_langdef_text_arg(Atom *atom, const char **out);

bool cetta_langdef_expr_head(const Atom *atom, const char *head,
                             CettaExprLen arity);

bool cetta_langdef_slurp(const char *path, uint8_t **bytes_out,
                         size_t *len_out, char *error, size_t error_size);

bool cetta_langdef_sha256_file(const char *path, char digest[65],
                               char *error, size_t error_size);

bool cetta_langdef_path_join(const char *base_file, const char *relative,
                             char output[], size_t output_size,
                             char *error, size_t error_size);

Atom *cetta_langdef_read_single_form(const char *path, Arena *arena,
                                     char *error, size_t error_size);

void langdef_resource_free(void *raw_resource);

#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
PPGuardedLexExecV1Limits langdef_guarded_parser_limits(void);

bool langdef_generated_proof_prepare(
    CettaLangDefV1 *resource, char *error, size_t error_size);

bool langdef_proof_frame_prepare(
    CettaLangDefV1 *resource, char *error, size_t error_size);

#endif
CettaLangDefV1 *langdef_load_resource(const char *manifest_argument,
                                             char *error,
                                             size_t error_size);

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
bool langdef_registry_name_valid(const char *name);

Atom *langdef_expr(Arena *arena, const char *head,
                          Atom **arguments, uint32_t argument_len);

bool langdef_context_relation_env_decode(
    Atom *source, CettaLanguageDefRelationEnvV1 *out,
    char *error, size_t error_size);

bool langdef_context_relation_query(
    void *opaque, const CettaLdTextV1 *relation,
    const CettaLdPatternV1 *applied_arguments,
    uint32_t argument_len, uint32_t row_index,
    const CettaLdPatternV1 **row, uint32_t *row_len,
    uint64_t *receipt_id, bool *present,
    char *error, size_t error_size);

Atom *langdef_context_results_atom(
    Arena *arena, const CettaLanguageDefCoreV1 *language,
    const CettaLdCrV1Results *results, char *error, size_t error_size);

Atom *langdef_context_term_results_atom(
    Arena *arena, const CettaLanguageDefCoreV1 *language,
    const char *target_category, const CettaLdCrV1Results *results,
    uint64_t codec_work_limit,
    CettaLdGroundTermV1Status *codec_status,
    bool *target_decode_failed,
    char *error, size_t error_size);

Atom *authored_parser_parse_values(
    const CettaAuthoredParserV1 *resource,
    bool predictive,
    const uint8_t *bytes, size_t len, uint32_t forest_item_limit,
    bool include_forest, Atom *selection_descriptor, Arena *arena,
    CettaLangdefParseConsumerV1 consume, void *consume_context);

Atom *authored_parser_parse_bytes(
    const CettaAuthoredParserV1 *resource,
    const uint8_t *bytes, size_t len,
    bool include_forest, uint32_t forest_item_limit,
    Arena *arena, GsltCoreRefusal *refusal);

#ifdef CETTA_LANGDEF_COMPILED_CURSOR_RUNTIME
Atom *langdef_parse_runtime_occurrence_bytes(
    CettaLangDefV1 *langdef,
    const uint8_t *bytes,
    size_t len,
    const char *source_path,
    Arena *arena,
    GsltCoreRefusal *refusal);

#endif
Atom *langdef_recognize_delimited_sequence_file(
    CettaLangDefV1 *langdef, const Atom *record_state,
    uint8_t delimiter, uint32_t candidate_limit,
    size_t buffer_limit, const char *source_path,
    Arena *arena, GsltCoreRefusal *refusal);

Atom *langdef_parse_bytes(CettaLangDefV1 *langdef,
                                 const uint8_t *bytes, size_t len,
                                 const char *source_path,
                                 Arena *arena, GsltCoreRefusal *refusal,
                                 bool execute_state,
                                 CettaLangDefProofExecutionV1 proof_execution,
                                 bool materialize_values,
                                 Atom ***values_out, uint32_t *value_len_out);

bool langdef_codepoints_collect(Atom *term, uint8_t **bytes,
                                       size_t *len, size_t *cap,
                                       uint32_t depth);

Atom *langdef_string_codepoints(
    Atom *string, Arena *arena, char *error, size_t error_size);

bool deterministic_equation_sources(
    Atom *envelope, const char **paths, size_t *path_count,
    char *error, size_t error_size);

Atom *deterministic_equation_call(
    Atom *envelope, Arena *arena, char *error, size_t error_size);

CettaDeterministicPrimitiveResultV1
langdef_deterministic_equation_primitive(
    void *context, const char *head, Atom *const *arguments,
    uint32_t argument_count, Arena *arena, Atom **out,
    char *error, size_t error_size);

Atom *langdef_admit_transform_source(CettaLangDefV1 *resource,
                                            Arena *arena,
                                            GsltCoreRefusal *refusal,
                                            Atom *transform_source);

#endif

#endif /* CETTA_GSLT_CORE_INTERNAL_H */
