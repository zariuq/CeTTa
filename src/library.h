#ifndef CETTA_LIBRARY_H
#define CETTA_LIBRARY_H

#include "atom.h"
#include "call_outcome.h"
#include "eval_completion.h"
#include "foreign.h"
#include "mork_space_bridge_runtime.h"
#include "native_handle.h"
#include "lib_prolog.h"
#include "petta_program.h"
#include "petta_semantics.h"
#include "petta_libpl.h"
#include "session.h"
#include "space.h"
#include <stdbool.h>
#include <limits.h>
#include <pthread.h>

typedef struct ResultSet ResultSet;
typedef struct EvalOutcome EvalOutcome;

#define CETTA_IMPORT_PREFIX_MAX 128

/* One name of a module instance (import-as!): the space that shows the
 * instance's own atoms with the module's definitions under PREFIX.  Its
 * atoms are derived from the instance's at each change of the instance, and
 * a write addressed to it is made to the instance in the instance's names.
 * The names it gives are kept twice, ordered by the module's name and by the
 * given name; they only join, so a name once given stays. */
typedef struct {
    char prefix[CETTA_IMPORT_PREFIX_MAX];
    Space *space;
    /* The namespace the prefix replaces, "" when it stands before each
     * name; chosen when the view is made. */
    char replaced_namespace[CETTA_IMPORT_PREFIX_MAX];
    SymbolId *names_from, *names_to;
    SymbolId *given_from, *given_to;
    uint32_t names_len;
} CettaImportAsView;

typedef struct {
    char display_name[PATH_MAX];
    char canonical_path[PATH_MAX];
    CettaModuleProviderKind provider_kind;
    CettaModuleFormat format;
    Space *space;
    /* import-as!: the names of this one instance.  The instance's own data
       that no name changes is shown once, by shared_data_space, which each
       view links; the rest by each view.  Both follow the instance: while
       views_current, they were last derived from its first views_own_len
       own atoms under its prefix stamp views_prefix_epoch. */
    Space *shared_data_space;
    CettaImportAsView *import_as_views;
    uint32_t import_as_view_len, import_as_view_cap;
    uint64_t views_prefix_epoch;
    CettaCount views_own_len;
    bool views_current, views_deriving;
    /* An HE module's own tokens: its `&self`, and those its code binds.
       They are read into its text as it is loaded and stay private to it.
       NULL for a module without its own tokens. */
    Registry *tokens;
    /* An explicitly declared library vocabulary, not an ordinary MeTTa
       module, may publish its whole-word naming to each importer. */
    bool export_words;
    /* An HE module's name in the module tree, `top:...`, which its space
       prints by; heap-owned, NULL for other modules. */
    char *module_name;
    bool loading;
    /* A Python module providing this HE module, and the importers that
       asked for its names. NULL for other modules. */
    CettaForeignHEModule *provider;
    struct CettaHEProviderExport *exports;
} CettaLoadedModule;

typedef struct {
    Space *space;
    bool loading;
    char path[PATH_MAX];
} CettaImportedFile;

typedef struct {
    SymbolId head;
    CettaExprLen arity;
} CettaPettaRelationKey;

typedef struct {
    char path[PATH_MAX];
} CettaPettaLibraryPathOccurrence;

typedef struct {
    CettaPettaLibraryPathOccurrence *items;
    uint32_t len;
    uint32_t cap;
    uint64_t revision;
} CettaPettaLibraryPathRelation;

/* One observation of PeTTa's ordered library-reference relation.  Exhaustion
 * is ordinary nondeterministic failure; refusal is a distinct policy or
 * representation error and must not be silently reinterpreted as absence. */
typedef enum {
    CETTA_PETTA_LIBRARY_REFERENCE_YIELD = 0,
    CETTA_PETTA_LIBRARY_REFERENCE_EXHAUSTED,
    CETTA_PETTA_LIBRARY_REFERENCE_REFUSED,
} CettaPettaLibraryReferenceObservationKind;

typedef struct {
    CettaPettaLibraryReferenceObservationKind kind;
    const char *reason;
} CettaPettaLibraryReferenceObservation;

typedef enum {
    CETTA_PETTA_MEMO_STRATEGY_WTINYLFU = 0,
    CETTA_PETTA_MEMO_STRATEGY_LRU,
} CettaPettaMemoStrategy;

typedef enum {
    CETTA_PETTA_MEMO_AGGREGATE_NONE = 0,
    CETTA_PETTA_MEMO_AGGREGATE_MIN,
    CETTA_PETTA_MEMO_AGGREGATE_MAX,
    CETTA_PETTA_MEMO_AGGREGATE_SUM,
    CETTA_PETTA_MEMO_AGGREGATE_COUNT,
} CettaPettaMemoAggregate;

typedef enum {
    CETTA_PETTA_MEMO_CONTROL_MEMOIZE = 0,
    CETTA_PETTA_MEMO_CONTROL_CONFIGURE,
    CETTA_PETTA_MEMO_CONTROL_GET_CONFIG,
    CETTA_PETTA_MEMO_CONTROL_CLEAR,
    CETTA_PETTA_MEMO_CONTROL_INVALIDATE,
    CETTA_PETTA_MEMO_CONTROL_IS_MEMOIZED,
    CETTA_PETTA_MEMO_CONTROL_GET_STATS,
    CETTA_PETTA_MEMO_CONTROL_CLEAR_STATS,
    CETTA_PETTA_MEMO_CONTROL_COUNT,
} CettaPettaMemoControl;

typedef struct {
    SymbolId *all_arities;
    uint32_t all_arity_len;
    uint32_t all_arity_cap;
    CettaPettaRelationKey *exact_arities;
    uint32_t exact_arity_len;
    uint32_t exact_arity_cap;
    uint64_t symbol_table_instance;
    CettaPettaMemoStrategy strategy;
    uint32_t unique_limit;
    uint64_t size_limit_bytes;
    uint32_t float_precision;
    uint32_t answer_limit;
    CettaPettaMemoAggregate aggregate;
    uint64_t stat_tick;
    uint64_t cache_hits;
    uint64_t cache_hits_stamp;
    uint64_t cache_misses;
    uint64_t cache_misses_stamp;
    uint64_t cache_bypasses;
    uint64_t cache_bypasses_stamp;
    uint64_t answer_limit_truncated;
    uint64_t answer_limit_truncated_stamp;
    bool imported_controls[CETTA_PETTA_MEMO_CONTROL_COUNT];
} CettaPettaMemoState;

struct PettaMachineTable;

struct CettaPettaTokenSpaceClauseRegistry;

struct CettaNikRuntimeV1;
struct CettaPettaRuntimeState;
struct CettaIoRuntime;
struct CettaJsonLibraryRuntimeV1;
struct CettaAuthoredParserV1;
struct CettaEvalMutexRegistry;

struct CettaHEModuleFailure;
struct CettaDocumentSourceScope;
typedef struct CettaLibraryResourceContext CettaLibraryResourceContext;
typedef struct CettaLibraryResourceScope {
    struct CettaLibraryResourceScope *previous;
    CettaLibraryResourceContext *context;
    uint32_t import_depth;
} CettaLibraryResourceScope;
typedef struct CettaHEModuleRunScope {
    struct CettaLibraryContext *context;
    struct CettaHEModuleRunScope *previous;
    struct CettaHEModuleFailure *failures;
} CettaHEModuleRunScope;

typedef struct CettaLibraryContext {
    CettaEvalSession session;
    pthread_mutex_t named_mutexes_init_lock;
    bool named_mutexes_init_lock_ready;
    struct CettaEvalMutexRegistry *named_mutexes;
    pthread_mutex_t nik_runtime_mutex;
    bool nik_runtime_mutex_ready;
    struct CettaNikRuntimeV1 *nik_runtime;
    struct CettaTmettaRuntime *tmetta_runtime;
    /* The modules a Relay program has met (relay_modules.inc), and of a
     * pending import!, which its next import takes, the names it lists and
     * whether it is a line of a text. */
    struct CettaRelayModules *relay_modules;
    /* A receiver owns its imported names. Nested sessions cannot select
     * further receivers through the host's public interface. */
    struct CettaLibraryReceiver *receivers;
    bool receiving;
    Atom *import_names;
    bool import_line, import_standard;
    pthread_mutex_t parser_cache_mutex;
    bool parser_cache_mutex_ready;
    struct CettaAuthoredParserV1 *parser_cache;
    uint64_t fixed_source_plan_anchor;
    TermUniverse term_universe;
    /* The session's imports: libraries in the lower half, native modules in
     * the upper half (native/native_modules.h). */
    uint64_t active_mask;
    SpaceTheoryToken transform_program;
    SpaceTheoryToken *transform_views;
    size_t transform_view_count;
    Arena transform_definitions;
    Atom *transform_definition_atoms;
    bool transform_definitions_ready;
    SpaceReadToken transform_read;
    CettaCount transform_scanned_atoms;
    bool transform_program_valid;
    char root_dir[4096];
    char working_dir[PATH_MAX];
    char script_path[PATH_MAX];
    char script_dir[PATH_MAX];
    char (*import_dirs)[PATH_MAX];
    uint32_t import_dir_len, import_dir_cap;
    /* Registered module roots. A record keeps its address while the
       inventory of pointers grows. */
    CettaModuleMount **module_mounts;
    uint32_t module_mount_len, module_mount_cap;
    CettaPettaLibraryPathRelation petta_library_paths;
    CettaImportedFile *imported_files;
    uint32_t imported_file_len, imported_file_cap;
    /* Set while an he-compat include that met a syntax fault keeps the
       statements it had already read. */
    bool include_fault_keeps_prefix;
    /* When true in PeTTa, import! loads each MeTTa module once in its own
       linked space (as in HE) instead of copying its atoms into the importer. */
    bool petta_linked_import;
    /* The prefix of a pending import-as!.  The next module document read
       takes it, so imports that document performs are not renamed. */
    char import_as_prefix[CETTA_IMPORT_PREFIX_MAX];
    /* The destination of that import-as! as the program wrote it, which its
     * refusal names. */
    Atom *import_as_destination;
    /* Further `top:` names under which loaded HE modules were imported. */
    char **he_module_aliases;
    uint32_t he_module_alias_len, he_module_alias_cap;
    char *const *cmdline_args; /* the end of argv, which outlives the context */
    uint32_t cmdline_arg_len;
    /* Initializers retain their module record across nested loads. Grow
       the pointer inventory without moving those active records. */
    CettaLoadedModule **loaded_modules;
    uint32_t loaded_module_len, loaded_module_cap;
    /* The native modules (native/native_modules.c) that a loaded module
       names, one bit per descriptor: brought up to date wherever a record
       joins or leaves loaded_modules (cetta_native_modules_note_loaded). */
    uint32_t native_modules_loaded;
    /* The tokens of the HE module being loaded, read into each statement
       as it is reached; NULL outside a module load. */
    Registry *module_token_scope;
    struct CettaHEModuleFailure *he_module_failures;
    CettaHEModuleRunScope *he_module_run_scope;
    struct CettaImportFailureScope *import_failure_scope;
    struct CettaDocumentSourceScope *document_source_scope;
    CettaLibraryResourceScope *resource_scope;
    /* HE's top module space, named `top`. */
    const Space *top_module_space;
    Registry *top_module_registry;
    struct {
        Space *source;
        uint64_t source_instance_id;
        Space *view;
    } *module_own_views;
    uint32_t module_own_view_len, module_own_view_cap;
    /* Spaces of HE modules whose loading failed.  They stay allocated, with
       their names, until the context ends: values that still name them,
       such as an error reporting the failed call, keep a valid identity. */
    struct {
        Space *space;
        char *module_name;
        Registry *tokens;
        char resource_dir[PATH_MAX];
    } *retired_modules;
    uint32_t retired_module_len, retired_module_cap;
    CettaNativeHandleRegistry *native_handle_registry;
    uint64_t native_handle_next_id;
    /* a context without a session (compiled code's, cetta_library_call_sessionless): the handles
     * its operations make are plain data, kept until closed, since no arena reference follows a
     * handle compiled code holds */
    bool retain_handles;
    SymbolId *petta_translator_rules;
    uint32_t petta_translator_rule_len;
    uint32_t petta_translator_rule_cap;
    uint64_t petta_translator_symbol_table_instance;
    uint64_t petta_translator_rule_revision;
    /* Advances whenever membership changes in the translator, tabled or memo
     * relations, or in the imported memo controls: the facts that decide how
     * a relation call is dispatched. */
    uint64_t petta_admission_revision;
    CettaPettaRelationKey *petta_tabled_relations;
    uint32_t petta_tabled_relation_len;
    uint32_t petta_tabled_relation_cap;
    /* The provider's declarations have an independent lifetime. */
    CettaPettaRelationKey *petta_prolog_tables;
    uint32_t petta_prolog_table_len;
    /* Tabled relations whose answers are joined (tabled-lattice): the join
     * of each, min or max. */
    CettaPettaRelationKey *petta_lattice_relations;
    SymbolId *petta_lattice_joins;
    uint32_t petta_lattice_len;
    uint32_t petta_lattice_cap;
    uint64_t petta_tabled_symbol_table_instance;
    CettaPettaMemoState petta_memo;
    struct PettaMachineTable *petta_shared_table;
    /* The open equation tier's compiled programs, kept for the session:
     * each serves while its Space program and the admission facts it was
     * compiled under are current.  Owned by the evaluator, which frees it
     * through `petta_open_programs_free`. */
    void *petta_open_programs;
    void (*petta_open_programs_free)(void *programs);
    /* Module-compiled prepared-pure programs shared across importers that add
     * nothing on their dependency heads.  Owned by the evaluator, freed
     * through `module_pure_programs_free`. */
    void *module_pure_programs;
    void (*module_pure_programs_free)(void *programs);
    /* Session-owned prepared-pure closed-call program cache, serial per
     * session lease.  Owned by the evaluator, freed through
     * `prepared_pure_programs_free`. */
    void *prepared_pure_programs;
    void (*prepared_pure_programs_free)(void *cache);
    /* Space-compiled tcalc programs guarded by per-head version counters.
     * Owned by the tcalc module, freed through `tcalc_space_cache_free`. */
    void *tcalc_space_cache;
    void (*tcalc_space_cache_free)(void *cache);
    /* The search machine's compiled match decisions, kept for the session
     * per space; owned by the evaluator, which frees them through
     * `petta_match_decisions_free`. */
    void *petta_match_decisions;
    void (*petta_match_decisions_free)(void *decisions);
    /* What static-import! loaded in the session, owned by the evaluator,
     * which frees it through `petta_static_imports_free`. */
    void *petta_static_imports;
    void (*petta_static_imports_free)(void *imports);
    bool prime_relational_plan_enabled;
    struct CettaPettaRuntimeState *petta_runtime;
    PettaProgram *petta_program;
    struct CettaPettaTokenSpaceClauseRegistry *
        petta_token_space_clause_registry;
    CettaLibPrologRuntime *lib_prolog;
    CettaForeignRuntime *foreign_runtime;
    struct CettaIoRuntime *io_runtime;
    struct CettaJsonLibraryRuntimeV1 *json_runtime;
    /* Optional independent physical term/symbol owner; no Space is retained. */
    struct CettaTermDomain *owned_term_domain;
} CettaLibraryContext;

void cetta_library_context_init(CettaLibraryContext *ctx);
void cetta_library_context_init_for_language_profile(CettaLibraryContext *ctx,
                                                     CettaLanguageId language_id,
                                                     const CettaProfile *profile);
/* Always establishes a disposable owner. On failure, context_free releases
 * the completed initialization prefix; no work may enter the failed owner. */
bool cetta_library_context_try_init_for_language_profile(CettaLibraryContext *,
    CettaLanguageId, const CettaProfile *);
void cetta_library_context_free(CettaLibraryContext *ctx);
TermUniverse *cetta_library_context_universe(CettaLibraryContext *);
struct CettaTermDomain *cetta_library_context_term_domain(const CettaLibraryContext *);
/* Only a pristine context can adopt a matching active symbol domain.
 * Other borrowed Spaces still require the caller to keep the domain live. */
bool cetta_library_context_set_term_domain(CettaLibraryContext *, struct CettaTermDomain *);
/* Compatibility initialization refusals are scoped to one runner request.
 * Default profiles retain their refusals across requests. */
void cetta_library_he_run_begin(CettaLibraryContext *ctx,
                                CettaHEModuleRunScope *scope);
void cetta_library_he_run_end(CettaHEModuleRunScope *scope);
struct CettaNikRuntimeV1 *cetta_library_context_nik_runtime(
    CettaLibraryContext *ctx,
    char *error_buf,
    size_t error_buf_size);
/* The file of the program that was started as ARGV0. */
bool cetta_library_resolve_exec_path(const char *argv0, char *resolved /* PATH_MAX */);
bool cetta_library_root_for_exec_path(const char *argv0,
                                      char *output, size_t output_size);
void cetta_library_context_set_exec_path(CettaLibraryContext *ctx, const char *argv0);
void cetta_library_context_set_script_path(CettaLibraryContext *ctx, const char *filename);
/* A document the runtime runs into a space counts as imported into it: an
 * import of the same file later, from the document or from a library it
 * loads, adds nothing a second time. */
void cetta_library_context_note_document_file(CettaLibraryContext *ctx, Space *space,
                                              const char *filename);
void cetta_library_context_set_cli_args(CettaLibraryContext *ctx, int argc,
                                        char **argv, int arg_start);
uint32_t cetta_library_module_mount_count(const CettaLibraryContext *ctx);
const CettaModuleMount *cetta_library_module_mount_at(const CettaLibraryContext *ctx,
                                                      uint32_t index);
const CettaModuleMount *cetta_library_find_module_mount(const CettaLibraryContext *ctx,
                                                        const char *namespace_name);
uint32_t cetta_library_loaded_module_count(const CettaLibraryContext *ctx);
const CettaLoadedModule *cetta_library_loaded_module_at(const CettaLibraryContext *ctx,
                                                        uint32_t index);

/* Whether NAME is one of CeTTa's registered libraries, native or built in. */
bool cetta_library_registered(const char *name);
/* (library NAME) selects the installed library even beside a local
 * module of the same name. The selected language reads NAME. */
static inline Atom *cetta_library_member(Atom *spec) {
    return spec && spec->kind == ATOM_EXPR && spec->expr.len == 2u &&
        atom_is_symbol(spec->expr.elems[0], "library") ? spec->expr.elems[1] : NULL;
}
/* CeTTa's own library file NAME, lib/NAME.metta under the library root, for
 * the lanes that read lib/; false for a NAME that is no plain name or no
 * such file. */
bool cetta_library_file_path(const CettaLibraryContext *ctx, const char *name,
                             char *out, size_t size);
/* The import spec (library NAME) stands for when NAME is no registered
 * library: CeTTa's library file NAME, its path in A; NULL otherwise. */
const char *cetta_library_file_spec(const CettaLibraryContext *ctx, Arena *a,
                                    const char *name);
bool cetta_library_import(CettaLibraryContext *ctx, const char *name,
                          Space *space, Arena *eval_arena,
                          Arena *persistent_arena, Registry *registry,
                          int fuel, Atom **error_out);
/* An import that runs: until it publishes them, the contents of LOGICAL_SPACE
 * stand in WORK_SPACE.  This holds for the thread that runs the import and for
 * the branches the import starts.  To any other thread the logical space is
 * what it was, and what is written there the import takes with it when it
 * publishes.  The record lives in the import's frame. */
typedef struct CettaImportAlias {
    const CettaLibraryContext *context;
    Space *work_space;
    Space *logical_space;
    const struct CettaImportAlias *outer;
} CettaImportAlias;
/* The imports this thread is in, innermost first. */
extern _Thread_local const CettaImportAlias *g_cetta_import_aliases;
/* Captured space values retain their published identity. During an import,
 * resource operations use the active transactional contents of that identity. */
Space *cetta_library_import_execution_space(const CettaLibraryContext *ctx,
                                           Space *space);
/* Public module identity, never the temporary storage of an inline load. */
Space *cetta_library_logical_module_space(CettaLibraryContext *ctx, Space *space);

bool cetta_library_register_module(CettaLibraryContext *ctx, const char *path,
                                   Arena *eval_arena, Arena *persistent_arena,
                                   Registry *registry, int fuel,
                                   Atom **error_out);
bool cetta_library_register_git_module(CettaLibraryContext *ctx, const char *url,
                                       Arena *eval_arena,
                                       Arena *persistent_arena,
                                       Registry *registry, int fuel,
                                       Atom **error_out);
bool cetta_library_petta_git_import(CettaLibraryContext *ctx,
                                    const char *git_path,
                                    const char *build_command,
                                    const char *base_directory,
                                    const char *commit_sha,
                                    Arena *eval_arena,
                                    Atom **error_out);
bool cetta_library_petta_lib_import_enabled(
    const CettaLibraryContext *ctx);
bool cetta_library_petta_tabling_enabled(
    const CettaLibraryContext *ctx);
bool cetta_library_petta_library_path_apply(
    CettaLibraryContext *ctx,
    const PeTTaLibraryPathEffect *effect);
uint32_t cetta_library_petta_library_path_count(
    const CettaLibraryContext *ctx);
const char *cetta_library_petta_library_path_at(
    const CettaLibraryContext *ctx, uint32_t index);
/* Return the Nth authored root occurrence whose path has the requested SWI
 * suffix.  This is the relational authority behind `(library Root Member)`;
 * module mounts are only a physical index over the same roots. */
bool cetta_library_petta_root_path_at(
    const CettaLibraryContext *ctx, const char *root,
    uint32_t occurrence, char *path, size_t path_size);
/* Enumerate the ordered path relation denoted by a library reference.
 * Existence never decides whether an admitted descriptor yields: rooted
 * references construct every matching occurrence, while a standard
 * reference renders its language-owned overlay path even when absent.
 * import! is the later partial observer that checks and loads candidates. */
CettaPettaLibraryReferenceObservation
cetta_library_petta_reference_observe(
    CettaLibraryContext *ctx,
    const PeTTaLibraryReference *reference,
    uint32_t occurrence, char *path, size_t path_size);

/* Import `spec` into `space`.  In HE a MeTTa module is loaded once into its
 * own space, and the import links it, followed by the modules it imports,
 * as dependencies of `space`; into a fresh target nothing is linked and
 * `*module_space_out` names the module's space, which the target's token
 * then denotes.  Other languages and formats load the module into `space`.
 * `module_space_out` may be NULL. */
bool cetta_library_import_module(CettaLibraryContext *ctx, const char *spec,
                                 Space *space, bool target_is_fresh,
                                 Arena *eval_arena,
                                 Arena *persistent_arena, Registry *registry,
                                 int fuel, Space **module_space_out,
                                 Atom **error_out);
/* Resolve a given name and expose the existing given-name table to an
 * authority snapshot. Its storage is borrowed from the live module view. */
const Space *cetta_library_import_as_view_instance(const Space *view, SymbolId given,
    SymbolId *own_out, const SymbolId **given_names, uint32_t *name_count);
/* The namespace import-as!'s PREFIX names, a symbol or a string. One trailing
 * colon is the separator itself, so `mg` and `mg:` are the same prefix. */
bool cetta_library_import_as_prefix(const Atom *prefix, char *out, size_t size);

/* STATEMENT of the file being read, a Relay program's or a library's, with
 * the words its imports gave it read as the names they stand for.  NONE with
 * *ERROR_OUT set when a word stands for two names, or when the statement
 * defines a name of a module it does not belong to. */
AtomId cetta_relay_read_statement(CettaLibraryContext *ctx, TermUniverse *universe,
                                  Arena *arena, AtomId statement, bool directive,
                                  Atom **error_out);
/* Why ATOM may not be added to DESTINATION, or NULL: it would define a name
 * of a module other than the one whose space is WRITER (NULL: a program), or
 * a shared word in a module's own space. */
Atom *cetta_relay_refused_definition(const CettaLibraryContext *ctx, Arena *a,
                                     const Space *destination, const Space *writer,
                                     const Atom *atom);
/* Whether STATEMENT is import!, import-as! or include. */
bool cetta_relay_import_line(const Atom *statement);
/* Whether one of Relay's modules that is loaded, or being loaded, lists the
 * file GIVEN. */
bool cetta_relay_file_loaded(const CettaLibraryContext *ctx, const char *given);
/* Read the statements of the file SPEC names into SPACE.  They have the words
 * of the text that includes the file, if the include is a LINE of it. */
bool cetta_relay_include(CettaLibraryContext *ctx, const char *spec, Space *space, bool line,
                         Arena *eval_arena, Arena *persistent_arena, Registry *registry,
                         int fuel, Atom **error_out);
/* The name of the module whose files SPACE holds, or NULL, and back. */
const char *cetta_relay_module_name(const CettaLibraryContext *ctx, const Space *space);
const Space *cetta_relay_module_space(const CettaLibraryContext *ctx, const Atom *name);
/* The space of the module that owns NAME, or NULL. */
const Space *cetta_relay_owner(const CettaLibraryContext *ctx, SymbolId name);
void cetta_relay_modules_free(CettaLibraryContext *ctx);
/* A write addressed to VIEW, a name import-as! gave a module instance, is
 * made to the instance: this answers the instance, with `*atom` spelled in
 * the instance's names (the names the prefix gave return to the module's,
 * the view to the instance).  Any other space answers itself, `*atom`
 * unchanged. */
Space *cetta_library_import_as_write_target(Space *view, Arena *arena,
                                            Atom **atom);
/* Whether ATOM, a write addressed to VIEW (a name import-as! gave a module
 * instance), spells a definition of the module by the module's own name,
 * which the view does not give it: the definition's name through VIEW is the
 * one the prefix gave, and the module's own spelling there is the importer's
 * symbol, which has no spelling in the instance apart from the definition's.
 * Such a write is refused.  `*name_out` is that symbol, `*arity_out` the
 * arity of the expression it heads, or 0. */
bool cetta_library_import_as_private_name(Space *view, Atom *atom,
                                          SymbolId *name_out,
                                          CettaExprLen *arity_out);
/* Whether ATOM, written to IMPORTER, defines, or as data spells, a name that
 * a view import-as! linked into IMPORTER gives a module's definition. The
 * body and patterns of a definition may use such names. Otherwise the
 * importer's own symbol would be read as the module's, and the prefix would rename
 * two names alike, which no renaming does (Mettapedia SpaceKindAtoms,
 * `Controls.prefix_collision`).  *NAME_OUT is that spelling and *ARITY_OUT
 * the arity of the expression it heads, else 0. */
bool cetta_library_import_as_collision(const Space *importer, Atom *atom,
                                       SymbolId *name_out,
                                       CettaExprLen *arity_out);
/* Whether `spec` names a module cetta_library_import_module would read,
 * found as that import finds it, without running it; `*metta_document_out`
 * says whether it is a MeTTa document, whose atoms the import adds to its
 * space.  When it is not found, `*error_out` is the import's error; in the
 * PeTTa lane a document found but unreadable is not resolved either, and
 * `*error_out` is the reference's syntax error for it (P-ERR-5), since PeTTa
 * reads a whole document before it runs or adds any of it. */
bool cetta_library_import_source_resolves(CettaLibraryContext *ctx,
                                          const char *spec,
                                          Arena *eval_arena,
                                          bool *metta_document_out,
                                          Atom **error_out);
/* The reference's syntax error for the PeTTa document at `path` when it
 * cannot be read (petta_semantics_document_syntax_error); NULL when it
 * reads, or cannot be opened. */
Atom *cetta_library_petta_document_read_error(Arena *arena, const char *path);
/* Whether `error`, as cetta_library_import_module reports a failure, says
 * that no file answers the requested module. */
bool cetta_library_import_error_is_missing_module(Atom *error);
/* Whether `space` is a module space the library context owns and frees. */
bool cetta_library_owns_space(const CettaLibraryContext *ctx,
                              const Space *space);
/* Make `space` HE's top module space, named `top`. */
void cetta_library_set_top_module_space(CettaLibraryContext *ctx,
                                        const Space *space);
void cetta_library_set_top_module_registry(CettaLibraryContext *ctx,
                                           Registry *registry);
/* Resolve a retained runner's lifetime-qualified module context. No stale
 * external pointer is dereferenced to establish that it is still alive. */
bool cetta_library_module_context(CettaLibraryContext *ctx, uint64_t instance,
                                  Space **space_out, Registry **registry_out);
typedef bool (*CettaDocumentResultObserver)(void *context, const ResultSet *results);
typedef bool (*CettaDocumentOutcomeObserver)(void *context, const EvalOutcome *outcome);
typedef enum {
    CETTA_DOCUMENT_COMPLETE,
    CETTA_DOCUMENT_PARSE_FAILED,
    CETTA_DOCUMENT_REJECTED,
    CETTA_DOCUMENT_RESOURCE_FAILURE,
    CETTA_DOCUMENT_INTERRUPTED,
    CETTA_DOCUMENT_OBSERVER_REFUSED,
} CettaDocumentRunStatus;
typedef struct {
    CettaDocumentRunStatus status;
    CettaEvalCompletion completion;
    Atom *detail;
} CettaDocumentRunReport;
/* Scoped host observation of import failure; language control is unchanged. */
typedef struct CettaImportFailureScope {
    struct CettaImportFailureScope *previous;
    void *context;
    void (*observe)(void *context, const char *specification, Atom *reason);
} CettaImportFailureScope;
void cetta_library_import_observe_begin(CettaLibraryContext *, CettaImportFailureScope *);
void cetta_library_import_observe_end(CettaLibraryContext *, CettaImportFailureScope *);
/* Shared document ingress with typed directive observations. Error values
 * remain values; the observer may stop at a raised or interrupted outcome.
 * A parse failure precedes execution of the document. */
bool cetta_library_run_text(CettaLibraryContext *ctx, Space *space,
    Registry *registry, const char *text, Arena *arena, Arena *persistent,
    CettaDocumentOutcomeObserver observer, void *observer_context,
    CettaDocumentRunReport *report);
/* A canonical file origin scopes relative imports and entry-directory
 * metadata. Completed documents join the existing import inventory; failed
 * attempts leave their already committed prefix and no completed-file entry. */
/* Internal reader handoff. The forms are borrowed IDs in the target
 * context's universe, never foreign IDs or a serialized heap. */
bool cetta_library_run_forms(CettaLibraryContext *ctx, Space *space,
    Registry *registry, AtomId *forms, int count, Arena *arena, Arena *persistent,
    CettaDocumentOutcomeObserver observer, void *observer_context,
    CettaDocumentRunReport *report);
bool cetta_library_run_text_at(CettaLibraryContext *ctx, Space *space,
    Registry *registry, const char *text, const char *canonical_path,
    Arena *arena, Arena *persistent, CettaDocumentOutcomeObserver observer,
    void *observer_context, CettaDocumentRunReport *report);
/* Immutable directory metadata retained by entered work. Activation hides
 * the caller's import stack; imports opened after activation remain live. */
CettaLibraryResourceContext *cetta_library_resource_capture(CettaLibraryContext *);
void cetta_library_resource_release(CettaLibraryResourceContext *);
void cetta_library_resource_enter(CettaLibraryContext *, CettaLibraryResourceContext *,
    CettaLibraryResourceScope *);
void cetta_library_resource_leave(CettaLibraryContext *, CettaLibraryResourceScope *);
/* Install a closed block of equation/type declarations using the document
 * compiler's forward-call registration. Directives are rejected before any
 * declaration is installed. */
bool cetta_library_install_definitions(CettaLibraryContext *ctx, Space *space,
    const char *text, size_t length, Arena *arena, Atom **error_out);
bool cetta_library_run_source_bytes(CettaLibraryContext *,Space *,const uint8_t *,size_t,
    Arena *,Atom **results,Atom **error_out);
/* The existing document executor, with one observation per directive. */
bool cetta_library_he_run_text(CettaLibraryContext *ctx, Space *space,
    Registry *registry, const char *text, Arena *arena, Arena *persistent,
    CettaDocumentResultObserver observer, void *observer_context, Atom **error_out);
Space *cetta_library_module_space_no_deps(
    CettaLibraryContext *ctx, Space *space);
/* The module name of an HE module space, by identity only, or NULL. */
const char *cetta_library_module_space_name(const CettaLibraryContext *ctx,
                                            const void *space);
bool cetta_library_import_petta_reference_at(
    CettaLibraryContext *ctx,
    const PeTTaLibraryReference *reference,
    uint32_t occurrence,
    Space *space, bool target_is_fresh,
    Arena *eval_arena, Arena *persistent_arena,
    Registry *registry, int fuel, Atom **error_out);
/* Resolve PeTTa's two distinct library-reference constructors without
 * loading them.  `(library Member)` addresses the language standard-library
 * overlay; `(library Root Member)` addresses a registered package root. */
bool cetta_library_petta_resolve_reference(
    CettaLibraryContext *ctx,
    const PeTTaLibraryReference *reference,
    char *canonical_path,
    size_t canonical_path_size);
bool cetta_library_include_module(CettaLibraryContext *ctx, const char *spec,
                                  Space *space, Arena *eval_arena,
                                  Arena *persistent_arena, Registry *registry,
                                  int fuel, ResultSet *last_results, Atom **error_out);
Atom *cetta_library_mod_space(CettaLibraryContext *ctx, const char *spec,
                              Arena *eval_arena, Arena *persistent_arena,
                              Registry *registry, int fuel, Atom **error_out);
Atom *cetta_library_module_inventory_space(CettaLibraryContext *ctx,
                                           Arena *eval_arena,
                                           Arena *persistent_arena,
                                           Atom **error_out);
bool cetta_library_print_loaded_modules(CettaLibraryContext *ctx, FILE *out,
                                        Arena *eval_arena, Atom **error_out);

/* A native operation of an active library, and what it did
 * (call_outcome.h): a library operation's value, or a foreign call's
 * outcome, whose failure PeTTa raises.  False when no active library
 * defines `head` for these arguments. The vector is borrowed and read-only
 * for this synchronous call; an operation may not retain its address. Atom
 * lifetimes and borrowed result views have their separate contracts below. */
bool cetta_library_call_native(CettaLibraryContext *ctx, Space *space,
                               Arena *a, Atom *head, Atom **args,
                               uint32_t nargs, CettaCallOutcome *out);
/* A native operation of the system and fs libraries (__cetta_lib_system_*, __cetta_lib_fs_*), or of
 * a native module by its head's prefix (syntax:, a compiled language's stage module, ...), called with no session:
 * the standard streams, the files, the environment, the compiled stages.  An operation that reads a
 * session (the command line, the runtime's root) answers as with an empty one; a process exit it
 * asks for (system:exit) ends the process at once, as no session holds answers to publish first.
 * False when HEAD is none of them. */
bool cetta_library_call_sessionless(Arena *a, Atom *head, Atom **args, uint32_t nargs,
                                    CettaCallOutcome *out);
/* Whether any active operation can request old-generation result allocation. */
bool cetta_library_result_pretenure_enabled(const CettaLibraryContext *ctx);
/* Whether an active library's operation `head` makes a value built to be
 * consumed by later calls (a grounder's program), which an evaluator with
 * generations makes in its old one instead of copying it there. */
bool cetta_library_result_long_lived(const CettaLibraryContext *ctx, SymbolId head);
/* The prepared pure machine keeps every argument alive until it has consumed
 * the result.  A library may therefore return an immutable view into an
 * argument instead of copying it; callers outside that lifetime use the
 * owned-result function above.  Libraries without such a view fall back to
 * the ordinary dispatcher. */
bool cetta_library_call_native_prepared_view(
    CettaLibraryContext *ctx, Space *space,
    Arena *a, Atom *head, Atom **args,
    uint32_t nargs, CettaCallOutcome *out);
bool cetta_library_lookup_explicit_mork_bridge(CettaLibraryContext *ctx,
                                               Atom *space_arg,
                                               CettaMorkSpaceHandle **bridge_out);
bool cetta_library_petta_translator_rule_contains(
    CettaLibraryContext *ctx, SymbolId head);
/* Publish one occurrence, or reconsider pending rules after a batch of
 * predeclarations (added == NULL). */
bool cetta_library_petta_publish(CettaLibraryContext *ctx, Space *space,
        Registry *registry, Arena *storage, Atom *added, AtomId code, const PettaPlanNode *plan);
bool cetta_library_petta_translator_rule_set(
    CettaLibraryContext *ctx, SymbolId head, bool enabled);
uint64_t cetta_library_petta_translator_rule_revision(
    CettaLibraryContext *ctx);
/* The revision of every relation-dispatch table above, after synchronizing
 * them with the current symbol table. */
uint64_t cetta_library_petta_admission_revision(CettaLibraryContext *ctx);
bool cetta_library_transform_program_current(CettaLibraryContext *ctx, Space *space);
/* Replace the provider's table declarations. Takes ownership of keys. */
void cetta_library_petta_prolog_tables(
    CettaLibraryContext *ctx, CettaPettaRelationKey *keys, uint32_t count);
bool cetta_library_petta_tabled_relation_contains(
    CettaLibraryContext *ctx, SymbolId head, CettaExprLen arity);
/* The join of a tabled-lattice relation, or SYMBOL_ID_NONE. */
SymbolId cetta_library_petta_tabled_relation_join(
    CettaLibraryContext *ctx, SymbolId head, CettaExprLen arity);
bool cetta_library_petta_tabled_relation_join_set(
    CettaLibraryContext *ctx, SymbolId head, CettaExprLen arity,
    SymbolId join);
bool cetta_library_petta_tabled_relation_set(
    CettaLibraryContext *ctx, SymbolId head, CettaExprLen arity,
    bool enabled);
bool cetta_library_petta_memo_contains(
    CettaLibraryContext *ctx, SymbolId head, CettaExprLen arity);
bool cetta_library_petta_memo_enable(
    CettaLibraryContext *ctx, SymbolId head,
    bool every_arity, CettaExprLen arity);
bool cetta_library_petta_memo_is_enabled(
    CettaLibraryContext *ctx, SymbolId head,
    bool exact_arity, CettaExprLen arity);
void cetta_library_petta_memo_clear(CettaLibraryContext *ctx);
void cetta_library_petta_memo_invalidate(
    CettaLibraryContext *ctx, SymbolId head);
void cetta_library_petta_memo_clear_stats(
    CettaLibraryContext *ctx);
void cetta_library_petta_memo_observe(
    CettaLibraryContext *ctx, SymbolId head,
    CettaExprLen arity, bool cache_hit);
void cetta_library_petta_memo_observe_bypass(
    CettaLibraryContext *ctx, SymbolId head,
    CettaExprLen arity);
void cetta_library_petta_memo_observe_truncation(
    CettaLibraryContext *ctx, SymbolId head,
    CettaExprLen arity);
bool cetta_library_petta_memo_control_import(
    CettaLibraryContext *ctx, SymbolId head);
bool cetta_library_petta_memo_control_imported(
    CettaLibraryContext *ctx, SymbolId head);
PeTTaNamedArity cetta_library_petta_memo_control_named_arity(
    CettaLibraryContext *ctx, SymbolId head,
    CettaExprLen supplied);
bool cetta_library_petta_process_text(
    CettaLibraryContext *ctx, Space *space,
    Arena *eval_arena, Arena *persistent_arena,
    Registry *registry, const char *text,
    Atom **result_out, Atom **error_out);
bool cetta_library_pack_mork_expr_batch(Arena *scratch, Atom **items,
                                        uint32_t item_count,
                                        uint8_t **packet_out,
                                        size_t *packet_len_out,
                                        uint64_t *packet_bytes_out,
                                        uint64_t *pack_ns_out,
                                        const char **error_out);

#endif /* CETTA_LIBRARY_H */
