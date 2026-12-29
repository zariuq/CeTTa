#include "runtime_session.h"
#include "registry_spaces.h"
#include "waiting_rules.h"
#include "petta_compiled_reader.h"
#include "he_compiled_reader.h"

static int reader_text(void *context, const char *text, TermUniverse *universe,
                       AtomId **ids, char *error, size_t capacity) {
    CettaRuntimeReader *reader = context;
    return reader->petta_reader ? petta_compiled_reader_v1_parse_text_ids(
        reader->petta_reader, text, universe, ids, NULL, error, capacity)
        : he_compiled_reader_v1_parse_text_ids(reader->he_reader, text, universe, ids, NULL, error, capacity);
}
static int reader_file(void *context, const char *path, TermUniverse *universe,
                       AtomId **ids, char *error, size_t capacity) {
    CettaRuntimeReader *reader = context;
    return reader->petta_reader ? petta_compiled_reader_v1_parse_file_ids(
        reader->petta_reader, path, universe, ids, NULL, error, capacity)
        : he_compiled_reader_v1_parse_file_ids(reader->he_reader, path, universe, ids, NULL, error, capacity);
}
static int reader_term(void *context, const uint8_t *bytes, size_t length,
                       TermUniverse *universe, AtomId *id, char *error, size_t capacity) {
    CettaRuntimeReader *reader = context;
    return petta_compiled_reader_v1_parse_term_bytes_id(reader->petta_reader,
        bytes, length, universe, id, error, capacity);
}

static int reader_bytes_prefix(void *context, const uint8_t *bytes, size_t length,
        TermUniverse *universe, AtomId **ids, int *complete,
        char *error, size_t capacity) {
    CettaRuntimeReader *reader = context;
    if (!reader->petta_reader)
        return he_compiled_reader_v1_parse_bytes_prefix_ids(reader->he_reader,
            bytes, length, universe, ids, complete, error, capacity);
    /* Embedded documents also admit directives on bare values (! 42).
     * Keep that grammar while using the PeTTa reader's literal names. */
    bool previous = parser_set_namespace_sugar_enabled(false);
    int count = parse_metta_bytes_prefix_ids(bytes, length, universe,
        ids, complete, error, capacity);
    parser_set_namespace_sugar_enabled(previous);
    return count;
}

static int reader_file_prefix(void *context, const char *path,
        TermUniverse *universe, AtomId **ids, int *complete,
        char *error, size_t capacity) {
    CettaRuntimeReader *reader = context;
    if (!reader->petta_reader)
        return he_compiled_reader_v1_parse_file_prefix_ids(reader->he_reader,
            path, universe, ids, complete, error, capacity);
    bool previous = parser_set_namespace_sugar_enabled(false);
    int count = parse_metta_file_prefix_ids(path, universe, ids, complete, error, capacity);
    parser_set_namespace_sugar_enabled(previous);
    return count;
}

bool cetta_runtime_reader_init(CettaRuntimeReader *reader, CettaLanguageId language,
                               const CettaProfile *profile) {
    bool lists = cetta_language_reads_lists(language, profile);
    if (language == CETTA_LANGUAGE_PETTA)
        reader->petta_reader = lists ? petta_compiled_reader_v1_new_with_lists() : petta_compiled_reader_v1_new();
    else
        reader->he_reader = lists ? he_compiled_reader_v1_new_with_lists() : he_compiled_reader_v1_new();
    reader->backend = (ParserDocumentIdsBackend){.context = reader, .parse_text_ids = reader_text,
        .parse_file_ids = reader_file, .parse_bytes_prefix_ids = reader_bytes_prefix,
        .parse_file_prefix_ids = reader_file_prefix,
        .parse_term_bytes_id = reader->petta_reader ? reader_term : NULL};
    return reader->petta_reader || reader->he_reader;
}

bool cetta_runtime_reader_prepare(CettaRuntimeReader *reader) {
    char error[512];
    return reader->petta_reader
        ? petta_compiled_reader_v1_prepare(reader->petta_reader, error, sizeof(error))
        : reader->he_reader && he_compiled_reader_v1_prepare(reader->he_reader, error, sizeof(error));
}

void cetta_runtime_reader_free(CettaRuntimeReader *reader) {
    petta_compiled_reader_v1_free(reader->petta_reader);
    he_compiled_reader_v1_free(reader->he_reader);
    *reader = (CettaRuntimeReader){0};
}

void cetta_runtime_session_enter(CettaRuntimeSession *runtime, CettaRuntimeScope *scope,
                                 const ParserDocumentIdsBackend *reader) {
    CettaLanguageId language = runtime->libraries.session.language_id;
    const CettaProfile *profile = runtime->libraries.session.profile;
    scope->resources = eval_resources_exchange(runtime->resources);
    scope->collector = eval_collector_exchange(eval_resources_collector(runtime->resources));
    scope->libraries = eval_exchange_library_context(&runtime->libraries);
    scope->rationals = parser_set_rational_literals_enabled(
        cetta_language_reads_rational_literals(language, profile));
    scope->he_numbers = parser_set_he_number_grammar(
        cetta_language_uses_rust_he_compat_semantics(language, profile));
    scope->he_exponents = parser_set_he_exponent_floats(
        language == CETTA_LANGUAGE_HE);
    scope->he_fixed_numbers = parser_set_he_fixed_numbers(
        language == CETTA_LANGUAGE_HE && profile == cetta_profile_he_dtt());
    scope->universal = parser_set_universal_name_syntax_enabled(language == CETTA_LANGUAGE_PRIME);
    scope->lists = parser_set_list_syntax_enabled(
        cetta_language_reads_lists(language, profile));
    scope->raw = parser_set_raw_source_reader(
        cetta_language_reads_raw_source(language, profile) ? &cetta_raw_source_reader : NULL);
    scope->namespaces = parser_set_namespace_sugar_enabled(
        language != CETTA_LANGUAGE_HE && language != CETTA_LANGUAGE_RELAY);
    scope->petta_scalars = parser_set_petta_scalar_policy(language == CETTA_LANGUAGE_PETTA);
    parser_document_backend_enter(&scope->reader, reader);
}

void cetta_runtime_session_leave(CettaRuntimeScope *scope) {
    parser_document_backend_leave(&scope->reader);
    parser_set_petta_scalar_policy(scope->petta_scalars);
    parser_set_namespace_sugar_enabled(scope->namespaces);
    parser_set_raw_source_reader(scope->raw);
    parser_set_list_syntax_enabled(scope->lists);
    parser_set_universal_name_syntax_enabled(scope->universal);
    parser_set_he_fixed_numbers(scope->he_fixed_numbers);
    parser_set_he_number_grammar(scope->he_numbers);
    parser_set_he_exponent_floats(scope->he_exponents);
    parser_set_rational_literals_enabled(scope->rationals);
    eval_exchange_library_context(scope->libraries);
    eval_resources_exchange(scope->resources);
    eval_collector_exchange(scope->collector);
}

bool cetta_runtime_session_init(CettaRuntimeSession *runtime, Arena *persistent,
    CettaLanguageId language, const CettaProfile *profile) {
    return cetta_runtime_session_init_in_domain(runtime, persistent, language, profile, NULL);
}

bool cetta_runtime_session_init_in_domain(CettaRuntimeSession *runtime, Arena *persistent,
    CettaLanguageId language, const CettaProfile *profile, struct CettaTermDomain *domain) {
    if (!runtime || !persistent || runtime->libraries_ready) return false;
    runtime->work_closed = false;
    runtime->libraries_ready = true;
    if (!cetta_library_context_try_init_for_language_profile(&runtime->libraries, language, profile))
        return false;
    if (domain && !cetta_library_context_set_term_domain(&runtime->libraries, domain)) return false;
    term_universe_set_persistent_arena(cetta_library_context_universe(&runtime->libraries), persistent);
    runtime->resources = eval_resources_new();
    return runtime->resources != NULL;
}

bool cetta_runtime_session_open_root(CettaRuntimeSession *runtime, Arena *persistent) {
    if (!runtime || !persistent || !runtime->resources || !runtime->libraries_ready ||
        runtime->space_ready || runtime->work_closed) return false;
    if (!space_try_init_with_universe(&runtime->space, cetta_library_context_universe(&runtime->libraries)))
        return false;
    runtime->space_ready = true;
    if (!registry_try_init(&runtime->registry)) return false;
    runtime->registry_ready = true;
    if (!arena_try_reserve(persistent, sizeof(Atom))) return false;
    Atom *self = atom_space(persistent, &runtime->space);
    if (!self) return false;
    cetta_provenance_assert_not_transient(self, "runtime.registry.self");
    registry_bind_id(&runtime->registry, g_builtin_syms.self, self);
    if (runtime->libraries.session.language_id == CETTA_LANGUAGE_HE) {
        cetta_library_set_top_module_space(&runtime->libraries, &runtime->space);
        cetta_library_set_top_module_registry(&runtime->libraries, &runtime->registry);
    } else if (runtime->libraries.session.language_id == CETTA_LANGUAGE_PETTA) {
        cetta_library_set_top_module_registry(&runtime->libraries, &runtime->registry);
    }
    return true;
}

void cetta_runtime_session_stop(CettaRuntimeSession *runtime) {
    if (!runtime || !runtime->libraries_ready || runtime->work_closed) return;
    runtime->work_closed = true;
    cetta_native_handle_cleanup_all(&runtime->libraries);
}

static void release_registry_spaces(CettaRuntimeSession *runtime) {
    Registry *registry = &runtime->registry;
    /* A waiting list ends with its space, whoever has named it. */
    for (uint32_t index = 0; index < registry->len; ++index) {
        Atom *value = registry->entries[index].value;
        if (value && value->kind == ATOM_GROUNDED && value->ground.gkind == GV_SPACE &&
            space_waiting_home(value->ground.ptr))
            registry->entries[index].value = NULL;
    }
    RegistrySpaces named;
    registry_spaces_init(&named, registry, registry->len);
    for (uint32_t index = 0; index < registry->len; ++index) {
        Atom *value = registry->entries[index].value;
        if (!value || value->kind != ATOM_GROUNDED || value->ground.gkind != GV_SPACE) continue;
        Space *space = value->ground.ptr;
        bool repeated = registry_space_first(&named, space) != index;
        if (repeated) continue;
        /* A module's space belongs to the library context, which frees it
         * with the other modules; a held space's record frees it
         * (eval_cleanup_owned_new_spaces). */
        if (space == &runtime->space || space->arena_hold ||
            cetta_library_owns_space(&runtime->libraries, space)) continue;
        if (runtime->libraries.petta_program)
            petta_program_forget_space(runtime->libraries.petta_program, space);
        space_free(space);
    }
    cetta_u64_index_free(&named.first);
}

void cetta_runtime_session_dispose(CettaRuntimeSession *runtime) {
    if (!runtime) return;
    CettaLibraryContext *library = runtime->libraries_ready ? &runtime->libraries : NULL;
    if (library)
        waiting_rules_end(cetta_library_context_universe(library));
    CettaLibraryContext *previous_library = eval_exchange_library_context(library);
    CettaEvalResources *resources = runtime->resources;
    CettaEvalResources *previous_resources = eval_resources_exchange(resources);
    CettaEvalGc *collector = eval_resources_collector(resources);
    CettaEvalGc *previous_collector = eval_collector_exchange(collector);
    bool own_library = previous_library == library;
    bool own_resources = previous_resources == resources;
    bool own_collector = previous_collector == collector;
    cetta_runtime_session_stop(runtime);
    if (library && !cetta_library_context_term_domain(library))
        term_universe_set_collection_mode(cetta_library_context_universe(library), TERM_UNIVERSE_COLLECTION_OFF);
    if (runtime->registry_ready) release_registry_spaces(runtime);
    eval_resources_free(resources, library ? library->petta_program : NULL,
        runtime->registry_ready ? &runtime->registry : NULL,
        runtime->space_ready ? &runtime->space : NULL);
    runtime->resources = NULL;
    eval_resources_exchange(own_resources ? NULL : previous_resources);
    eval_collector_exchange(own_collector ? NULL : previous_collector);
    if (runtime->registry_ready) registry_free(&runtime->registry);
    runtime->registry_ready = false;
    if (library) cetta_library_context_free(library);
    runtime->libraries_ready = false;
    if (runtime->space_ready) space_free(&runtime->space);
    runtime->space_ready = false;
    eval_exchange_library_context(own_library ? NULL : previous_library);
}
