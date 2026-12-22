#ifndef CETTA_SESSION_H
#define CETTA_SESSION_H

#include <stdbool.h>
#include <stdatomic.h>
#include <stdint.h>
#include <limits.h>
#include <stdio.h>

#include "lang.h"

#ifndef PATH_MAX
#define PATH_MAX 4096
#endif
/* A module is named by one file-system name. */
#ifndef NAME_MAX
#define NAME_MAX 255
#endif

#define CETTA_MAX_REMOTE_REVISION 128
#define CETTA_MAX_EVAL_OPTION_KEY 64
#define CETTA_MAX_EVAL_OPTION_REPR 128
#define CETTA_MAX_EVAL_OPTIONS 32

typedef struct Space Space;

#include "generated/cetta_profiles.generated.h"

/* What the short spelling `&self` denotes inside code evaluated in another
 * space: the program's default space, the space the code was captured in,
 * or the space the evaluation is currently in. */
typedef enum {
    CETTA_CONTEXT_SELF_PROGRAM = 0,
    CETTA_CONTEXT_SELF_HOME = 1,
    CETTA_CONTEXT_SELF_HERE = 2
} CettaContextSelf;

/* Identity policy of a Prime profile; the values mirror the kernel's own
 * constants in prime_regular_kernel.h. */
typedef enum {
    CETTA_IDENTITY_POLICY_J = 0,
    CETTA_IDENTITY_POLICY_SCOPED = 1,
    CETTA_IDENTITY_POLICY_UIP = 2,
    CETTA_IDENTITY_POLICY_UNIVALENCE = 3
} CettaIdentityPolicy;

typedef enum {
    CETTA_PROFILE_MASK_HE_FORMAL = 1u << 0,
    CETTA_PROFILE_MASK_HE_COMPAT = 1u << 1,
    CETTA_PROFILE_MASK_HE_EXTENDED = 1u << 2,
    CETTA_PROFILE_MASK_PRIME = 1u << 3,
    CETTA_PROFILE_MASK_HE_BASE =
        CETTA_PROFILE_MASK_HE_FORMAL |
        CETTA_PROFILE_MASK_HE_COMPAT,
    CETTA_PROFILE_MASK_HE_PUBLIC =
        CETTA_PROFILE_MASK_HE_FORMAL |
        CETTA_PROFILE_MASK_HE_COMPAT |
        CETTA_PROFILE_MASK_HE_EXTENDED |
        CETTA_PROFILE_MASK_PRIME,
    CETTA_PROFILE_MASK_HE_EXTENDED_PLUS =
        CETTA_PROFILE_MASK_HE_EXTENDED |
        CETTA_PROFILE_MASK_PRIME,
    CETTA_PROFILE_MASK_HE_NON_COMPAT =
        CETTA_PROFILE_MASK_HE_FORMAL |
        CETTA_PROFILE_MASK_HE_EXTENDED |
        CETTA_PROFILE_MASK_PRIME,
    /* Plain --lang petta is the reference-compatible dialect.  Its named
       extended profile adds CeTTa capabilities explicitly. */
    CETTA_PROFILE_MASK_PETTA_BASE = 1u << 4,
    CETTA_PROFILE_MASK_PETTA_EXTENDED = 1u << 5,
    CETTA_PROFILE_MASK_PETTA_BASE_FORMS =
        CETTA_PROFILE_MASK_PETTA_BASE |
        CETTA_PROFILE_MASK_PETTA_EXTENDED,
    CETTA_PROFILE_MASK_ALL =
        CETTA_PROFILE_MASK_HE_PUBLIC |
        CETTA_PROFILE_MASK_PETTA_BASE_FORMS
} CettaProfileMask;

/* Registered language contracts. A profile implements one version of its
 * language; PeTTa's default is the corrected stable contract,
 * and PeTTa 1.1 is the typed language PeTTa's main line adopted with its
 * checker.  PeTTa 1.1.c is CeTTa's own version of that typed line: its
 * declarations are call contracts whose failed checks raise on every route
 * a call takes.  HE has one version, 0.2.10: CeTTa develops one fork of
 * Hyperon Experimental 0.2.10, and its profiles are variants of that fork.
 * A version names the libraries its programs import first. */
typedef struct {
    CettaLanguageVersionId id;
    CettaLanguageId language_id;
    const char *name;
    /* The profile a program runs under when it names none; NULL: the
     * language's own default. */
    const char *default_profile;
    /* The directory, inside the language's library directory, whose
     * libraries are read before the language's own; NULL: none. */
    const char *library_overlay;
    const char *note;
    CettaRelativeModulePolicy relative_imports;
    /* A recursive request for an already loading file is a successful no-op. */
    bool loading_import_is_noop;
    /* The contract selected when neither the language nor its profile names
     * another version. Exactly one registered version per language is default. */
    bool is_default;
} CettaLanguageVersion;

typedef struct {
    CettaProfileId id;
    CettaLanguageId language_id;
    const char *name;
    const char *note;
    bool he_compatible_builtin;
    bool enable_cetta_extensions;
    bool enable_dependent_telescope;
    bool rust_he_compat_semantics;
    CettaIdentityPolicy identity_policy;
    CettaContextSelf context_self;
    /* Prime seals quotations against every binder's substitution.  This
     * opt-in keeps the source-capturing reading instead: binders other than
     * lam substitute into quotations, and a quoted parameter captures its
     * argument as written. */
    bool quote_as_written;
    /* The version of its language this profile implements; NONE for a
     * language without versions, and for PeTTa's current default. */
    CettaLanguageVersionId version;
} CettaProfile;

typedef enum {
    CETTA_MODULE_PROVIDER_REGISTERED_ROOTS = 1u << 0,
    CETTA_MODULE_PROVIDER_RELATIVE_FILES = 1u << 1,
    CETTA_MODULE_PROVIDER_STDLIB = 1u << 2,
    CETTA_MODULE_PROVIDER_GIT = 1u << 3,
    CETTA_MODULE_PROVIDER_CATALOG = 1u << 4
} CettaModuleProviderFlags;

typedef enum {
    CETTA_MODULE_SPEC_REGISTERED_ROOT = 0,
    CETTA_MODULE_SPEC_RELATIVE_FILE = 1,
    CETTA_MODULE_SPEC_STDLIB = 2,
    CETTA_MODULE_SPEC_MODULE_NAME = 3
} CettaModuleSpecKind;

typedef enum {
    CETTA_MODULE_PROVIDER_REGISTERED_ROOT = 0,
    CETTA_MODULE_PROVIDER_RELATIVE_FILE = 1,
    CETTA_MODULE_PROVIDER_STDLIB_FILE = 2,
    CETTA_MODULE_PROVIDER_GIT_REMOTE = 3,
    CETTA_MODULE_PROVIDER_CATALOG_ENTRY = 4
} CettaModuleProviderKind;

typedef enum {
    CETTA_MODULE_FORMAT_METTA = 0,
    CETTA_MODULE_FORMAT_FOREIGN = 1,
    CETTA_MODULE_FORMAT_MORK_ACT = 2,
    CETTA_MODULE_FORMAT_MM2 = 3
} CettaModuleFormatKind;

typedef enum {
    CETTA_FOREIGN_BACKEND_NONE = 0,
    CETTA_FOREIGN_BACKEND_PYTHON = 1
} CettaForeignBackendKind;

typedef struct {
    CettaModuleFormatKind kind;
    CettaForeignBackendKind foreign_backend;
} CettaModuleFormat;

typedef enum {
    CETTA_MODULE_LOCATOR_FILESYSTEM_PATH = 0,
    CETTA_MODULE_LOCATOR_GIT_URL = 1,
    CETTA_MODULE_LOCATOR_CATALOG_KEY = 2
} CettaModuleLocatorKind;

typedef enum {
    CETTA_REMOTE_REVISION_NONE = 0,
    CETTA_REMOTE_REVISION_DEFAULT_BRANCH_ONLY = 1,
    CETTA_REMOTE_REVISION_EXPLICIT_COMMIT = 2,
    CETTA_REMOTE_REVISION_CATALOG_CONTROLLED = 3
} CettaRemoteRevisionPolicy;

typedef struct {
    CettaModuleProviderKind kind;
    const char *name;
    CettaModuleProviderFlags flag;
    bool implemented;
    bool remote_source;
    bool cache_backed;
    CettaModuleLocatorKind locator_kind;
    CettaRemoteRevisionPolicy revision_policy;
    const char *update_policy;
    const char *note;
} CettaModuleProviderDescriptor;

typedef struct {
    CettaModuleSpecKind kind;
    char raw_spec[PATH_MAX];
    char namespace_name[NAME_MAX + 1];
    char path_or_member[PATH_MAX];
    /* include reports a name that does not resolve as it was written. */
    bool reports_written_name;
} CettaModuleSpec;

typedef struct {
    CettaModuleProviderKind provider_kind;
    char namespace_name[NAME_MAX + 1];
    char root_path[PATH_MAX];
    CettaModuleLocatorKind locator_kind;
    char source_locator[PATH_MAX];
    CettaRemoteRevisionPolicy revision_policy;
    char revision_value[CETTA_MAX_REMOTE_REVISION];
    uint32_t profile_visibility_mask;
} CettaModuleMount;

struct CettaModuleSourceImage;

typedef struct {
    CettaModuleSpec spec;
    CettaModuleProviderKind provider_kind;
    CettaModuleFormat format;
    char canonical_path[PATH_MAX];
    Space *logical_target_space;
    Space *execution_target_space;
    bool target_is_fresh;
    bool transactional;
    /* Borrowed from the selected library's retained source catalogue. */
    const struct CettaModuleSourceImage *source_image;
    CettaModuleProviderFlags source_requirements;
} CettaImportPlan;

typedef struct {
    uint32_t provider_flags;
    CettaRelativeModulePolicy relative_module_policy;
    bool transactional_imports;
} CettaModulePolicy;

typedef CettaModulePolicy CettaModuleResolver;

typedef enum {
    CETTA_INTERPRETER_DEFAULT = 0,
    CETTA_INTERPRETER_BARE_MINIMAL = 1
} CettaInterpreterMode;

typedef enum {
    CETTA_EVAL_OPTION_VALUE_SYMBOL = 0,
    CETTA_EVAL_OPTION_VALUE_INT = 1,
    CETTA_EVAL_OPTION_VALUE_TEXT = 2
} CettaEvalOptionValueKind;

typedef struct {
    char key[CETTA_MAX_EVAL_OPTION_KEY];
    CettaEvalOptionValueKind kind;
    int64_t int_value;
    char repr[CETTA_MAX_EVAL_OPTION_REPR];
} CettaEvalOptionEntry;

/* HE's typing judgments, `(pragma! type-judgments MODE)`. */
typedef enum {
    CETTA_HE_TYPE_JUDGMENTS_PER_CALL = 0,
    CETTA_HE_TYPE_JUDGMENTS_PER_REVISION = 1,
    CETTA_HE_TYPE_JUDGMENTS_RESOLVED = 2,
    CETTA_HE_TYPE_JUDGMENTS_MASK = 3,
} CettaHeTypeJudgments;

/* `(pragma! curried-arrows on)`, or --curried-arrows: HE's `he` and
 * `extended` profiles read a function type curried, as HOL does. */
#define CETTA_HE_TYPING_CURRIED_ARROWS 4u

typedef struct {
    bool type_check_auto;
    /* HE's typing settings, decoded from the entries that name them when
     * they are stored, since the evaluator reads them at every type lookup:
     * the CettaHeTypeJudgments mode in the low bits, and
     * CETTA_HE_TYPING_CURRIED_ARROWS. */
    uint8_t he_typing;
    CettaInterpreterMode interpreter_mode;
    int max_stack_depth;
    int fuel_limit;
    CettaEvalOptionEntry entries[CETTA_MAX_EVAL_OPTIONS];
    uint32_t entry_len;
} CettaEvaluatorOptions;

typedef enum {
    CETTA_EXIT_DISCARD_ANSWER_DISPLAY = 0,
    CETTA_EXIT_PUBLISH_PRIOR_ANSWERS = 1
} CettaExitAnswerPolicy;

typedef struct {
    /* Any branch may ask the process to exit, and every branch reads whether
     * one did; the first request stands. */
    atomic_bool exit_requested;
    atomic_bool exit_claimed;
    int exit_code;
    CettaExitAnswerPolicy answer_policy;
} CettaProcessControl;

typedef struct {
    /* Public dialect identity, independent of its current evaluator family. */
    CettaLanguageId dialect_id;
    CettaLanguageId language_id;
    const CettaProfile *profile;
    CettaModulePolicy module_policy;
    CettaEvaluatorOptions options;
    CettaProcessControl process_control;
    /* Native host authority, never a pragma/environment/MeTTa option. The
     * host supplies a fresh observation and accepts only closed proposals. */
    bool speculative;
    /* Named experiments are session-local, never process-global switches. */
    uint32_t experiments;
    /* Shared by nested evaluations and their workers; never rolled back with
     * a rejected branch or hidden by an expression's error handling. */
    _Atomic uint64_t effect_denials;
    /* Optional native assertion observer; execution owns the callback scope.
     * It neither handles exceptions nor changes a dialect's test result. */
    void (*test_verdict)(void *context, bool passed);
    void *test_verdict_context;
} CettaEvalSession;

typedef enum {
    CETTA_EXPERIMENT_FAILURE_VALUES = 1u << 0,
    CETTA_EXPERIMENT_OUTCOME_KERNEL = 1u << 1,
    CETTA_EXPERIMENT_HE_COMPOSED_EXECUTION = 1u << 2,
} CettaExperiment;

bool cetta_session_allows_experiments(const CettaEvalSession *session);
typedef enum {
    CETTA_EXPERIMENT_ENABLED,
    CETTA_EXPERIMENT_UNKNOWN,
    CETTA_EXPERIMENT_UNSUPPORTED_HOST,
    CETTA_EXPERIMENT_CONFLICT,
} CettaExperimentAdmission;
CettaExperimentAdmission cetta_session_enable_experiment(
    CettaEvalSession *session, const char *name);

typedef struct {
    const char *name;
    uint32_t visibility_mask;
    const char *builtin_classification;
} CettaBuiltinPolicy;

const CettaProfile *cetta_profile_he_formal(void);
const CettaProfile *cetta_profile_he_compat(void);
const CettaProfile *cetta_profile_he_extended(void);
const CettaProfile *cetta_profile_he_dtt(void);
const CettaProfile *cetta_profile_prime_default(void);
const CettaProfile *cetta_profile_petta_extended(void);
/* HE has one default, including for callers that omit a profile. Preserve
 * the other dialects' own convention for an unspecified profile. */
static inline const CettaProfile *cetta_resolve_he_default(
        CettaLanguageId language, const CettaProfile *profile) {
    return language == CETTA_LANGUAGE_HE && !profile ? cetta_profile_he_formal() : profile;
}
/* Experiments layer on a stable evaluator profile; they do not replace it. */
const CettaProfile *cetta_profile_base(const CettaProfile *profile);
/* Whether `profile` is petta@1.1.c, which runs declarations as call contracts:
 * a check commits to its first answer, a failed one raises the language's
 * type error, a position whose declared type is a variable is not checked,
 * and no run-time dispatch recovers a contract's error. */
bool cetta_profile_is_petta_1_1_c(const CettaProfile *profile);
/* Whether `profile` is PeTTa's ai profile, corrected stable PeTTa with sealed
 * sorts: a function's declaration types the answers of its calls and never an
 * unevaluated application of it, which has its tuple type. */
bool cetta_profile_is_petta_ai(const CettaProfile *profile);
/* Whether `version` is of PeTTa's typed line (1.1 and 1.1.c), whose
 * evaluation laws differ from release 1.0.6's. */
bool cetta_language_version_petta_typed_line(
    const CettaLanguageVersion *version);
bool cetta_language_has_named_profiles(CettaLanguageId language_id);
bool cetta_profile_is_valid_for_language(CettaLanguageId language_id,
                                         const CettaProfile *profile);
const CettaProfile *cetta_profile_from_name_for_language(CettaLanguageId language_id,
                                                         const char *name);
const CettaLanguageVersion *cetta_language_version_from_name(
    CettaLanguageId language_id, const char *name);
const CettaLanguageVersion *cetta_language_version_of(
    CettaLanguageId language_id, const CettaProfile *profile);
void cetta_language_print_versions(FILE *out, CettaLanguageId language_id);
uint32_t cetta_profile_mask(const CettaProfile *profile);
uint32_t cetta_language_builtin_mask(CettaLanguageId language_id,
                                     const CettaProfile *profile);
bool cetta_language_visible_in(CettaLanguageId language_id,
                               const CettaProfile *profile,
                               uint32_t visibility_mask);
void cetta_profile_print_inventory_for_language(FILE *out,
                                                CettaLanguageId language_id);
const CettaBuiltinPolicy *cetta_builtin_policy_lookup(const char *name);
/* Positions name policies compactly: a policy's index plus one, zero for
 * none.  Every position is below CETTA_BUILTIN_POLICY_POSITIONS. */
#define CETTA_BUILTIN_POLICY_POSITIONS 256u
uint32_t cetta_builtin_policy_position(const CettaBuiltinPolicy *policy);
const CettaBuiltinPolicy *cetta_builtin_policy_at_position(uint32_t position);
bool cetta_language_allows_builtin(CettaLanguageId language_id,
                                   const CettaProfile *profile,
                                   const char *name);
bool cetta_language_allows_builtin_policy(CettaLanguageId language_id,
                                          const CettaProfile *profile,
                                          const CettaBuiltinPolicy *policy);
bool cetta_language_enables_dependent_telescope(CettaLanguageId language_id,
                                                const CettaProfile *profile);
bool cetta_language_reads_lists(CettaLanguageId language_id,
                                const CettaProfile *profile);
bool cetta_language_reads_rational_literals(CettaLanguageId language_id,
                                            const CettaProfile *profile);
bool cetta_language_reads_raw_source(CettaLanguageId language_id,
                                     const CettaProfile *profile);
bool cetta_language_uses_rust_he_compat_semantics(CettaLanguageId language_id,
                                                  const CettaProfile *profile);
uint32_t cetta_module_provider_count(void);
const CettaModuleProviderDescriptor *cetta_module_provider_at(uint32_t index);
const CettaModuleProviderDescriptor *cetta_module_provider_descriptor(CettaModuleProviderKind kind);
const char *cetta_module_provider_name(CettaModuleProviderKind kind);
CettaModuleProviderFlags cetta_module_provider_flag(CettaModuleProviderKind kind);
const char *cetta_module_locator_kind_name(CettaModuleLocatorKind kind);
const char *cetta_remote_revision_policy_name(CettaRemoteRevisionPolicy policy);
bool cetta_module_provider_is_remote(CettaModuleProviderKind kind);
bool cetta_module_provider_is_cache_backed(CettaModuleProviderKind kind);
const char *cetta_module_provider_update_policy(CettaModuleProviderKind kind);
bool cetta_language_allows_provider_kind(CettaLanguageId language_id,
                                         const CettaProfile *profile,
                                         CettaModuleProviderKind kind);

bool cetta_module_policy_allows(const CettaModulePolicy *policy,
                                CettaModuleProviderFlags provider_flag);
void cetta_module_policy_init_for_language_profile(CettaModulePolicy *policy,
                                                   CettaLanguageId language_id,
                                                   const CettaProfile *profile);
bool cetta_module_resolver_allows(const CettaModuleResolver *resolver,
                                  CettaModuleProviderFlags provider_flag);
void cetta_module_resolver_init_for_language_profile(CettaModuleResolver *resolver,
                                                     CettaLanguageId language_id,
                                                     const CettaProfile *profile);
void cetta_evaluator_options_init(CettaEvaluatorOptions *options);
bool cetta_evaluator_options_is_bare_minimal(const CettaEvaluatorOptions *options);
int cetta_evaluator_options_effective_fuel_limit(const CettaEvaluatorOptions *options);
const CettaEvalOptionEntry *cetta_evaluator_options_find(const CettaEvaluatorOptions *options,
                                                         const char *key);
bool cetta_eval_session_set_type_check_auto(CettaEvalSession *session, bool enabled);
/* How often a setting of a session was changed, and the settings of SESSION
 * with that count, for a thread that reads them while another may set one:
 * its copy is current while the count stands. */
uint64_t cetta_eval_session_settings_changes(void);
uint64_t cetta_eval_session_settings_copy(const CettaEvalSession *session,
                                          CettaEvaluatorOptions *out);
bool cetta_eval_session_set_interpreter_mode(CettaEvalSession *session,
                                             CettaInterpreterMode mode);
bool cetta_eval_session_set_max_stack_depth(CettaEvalSession *session, int depth);
bool cetta_eval_session_set_relative_module_policy(CettaEvalSession *session,
                                                   CettaRelativeModulePolicy policy);
CettaRelativeModulePolicy
cetta_eval_session_relative_module_policy(const CettaEvalSession *session);
void cetta_eval_session_set_fuel_limit(CettaEvalSession *session, int fuel_limit);
bool cetta_eval_session_record_generic_setting(CettaEvalSession *session,
                                               const char *key,
                                               CettaEvalOptionValueKind kind,
                                               const char *repr,
                                               int64_t int_value);
void cetta_eval_session_clear_process_exit(CettaEvalSession *session);
void cetta_eval_session_request_process_exit(CettaEvalSession *session,
                                             int exit_code);
void cetta_eval_session_request_process_exit_with_answer_policy(
    CettaEvalSession *session, int exit_code, CettaExitAnswerPolicy policy);
bool cetta_eval_session_process_exit_requested(
    const CettaEvalSession *session);
int cetta_eval_session_process_exit_code(const CettaEvalSession *session);
void cetta_eval_session_init(CettaEvalSession *session,
                             CettaLanguageId language_id,
                             const CettaProfile *profile);
void cetta_eval_session_init_he_compat(CettaEvalSession *session);
void cetta_eval_session_init_he_extended(CettaEvalSession *session);

#endif /* CETTA_SESSION_H */
