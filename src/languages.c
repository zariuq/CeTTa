#include "languages.h"

#include <stdlib.h>
#include <string.h>

#include "eval.h"
#include "lang.h"
#include "parser.h"
#include "petta_program.h"
#include "petta_semantics.h"
#include "runtime_prelude.h"
#include "runtime_session.h"
#include "shared_transition.h"

typedef struct LanguageSession {
    struct LanguageSession *next;
    CettaLanguageId language;
    CettaLibraryContext *library;
    Space *space;
    Registry *registry;
    /* What this session owns; the program's own is the command line's. */
    CettaRuntimeSession *made;
} LanguageSession;

/* Every session of the program knows the others through this list. */
typedef struct {
    LanguageSession *first;
} Languages;

/* How the language reads its text, and what it evaluates with. */
typedef struct {
    CettaLibraryContext *library;
    CettaEvalGc *collector;
    ParserDocumentBackendScope reader;
    bool rationals, he_numbers, he_exponents, he_fixed_numbers, universal, lists, namespaces;
    bool petta_scalars;
} LanguageScope;

static void language_enter(LanguageScope *scope, const LanguageSession *session) {
    CettaLanguageId language = session->language;
    const CettaProfile *profile = session->library->session.profile;
    scope->library = eval_exchange_library_context(session->library);
    scope->collector = eval_collector_exchange(session->made
        ? eval_resources_collector(session->made->resources) : NULL);
    parser_document_backend_enter(&scope->reader, NULL);
    scope->rationals = parser_set_rational_literals_enabled(
        cetta_language_reads_rational_literals(language, profile));
    scope->he_numbers = parser_set_he_number_grammar(
        cetta_language_uses_rust_he_compat_semantics(language, profile));
    scope->he_exponents = parser_set_he_exponent_floats(language == CETTA_LANGUAGE_HE);
    scope->he_fixed_numbers = parser_set_he_fixed_numbers(
        language == CETTA_LANGUAGE_HE && profile == cetta_profile_he_dtt());
    scope->universal = parser_set_universal_name_syntax_enabled(false);
    scope->lists = parser_set_list_syntax_enabled(cetta_language_reads_lists(language, profile));
    scope->namespaces = parser_set_namespace_sugar_enabled(
        language != CETTA_LANGUAGE_HE && language != CETTA_LANGUAGE_RELAY);
    scope->petta_scalars = parser_set_petta_scalar_policy(language == CETTA_LANGUAGE_PETTA);
}

static void language_leave(LanguageScope *scope) {
    parser_set_petta_scalar_policy(scope->petta_scalars);
    parser_set_namespace_sugar_enabled(scope->namespaces);
    parser_set_list_syntax_enabled(scope->lists);
    parser_set_universal_name_syntax_enabled(scope->universal);
    parser_set_he_fixed_numbers(scope->he_fixed_numbers);
    parser_set_he_exponent_floats(scope->he_exponents);
    parser_set_he_number_grammar(scope->he_numbers);
    parser_set_rational_literals_enabled(scope->rationals);
    parser_document_backend_leave(&scope->reader);
    eval_collector_exchange(scope->collector);
    eval_exchange_library_context(scope->library);
}

static void languages_free(void *opaque) {
    Languages *languages = opaque;
    while (languages->first) {
        LanguageSession *session = languages->first;
        languages->first = session->next;
        if (session->made) {
            session->library->languages = NULL;
            session->library->languages_free = NULL;
            cetta_runtime_session_dispose(session->made);
            free(session->made);
        }
        free(session);
    }
    free(languages);
}

/* A session for LANGUAGE beside the program's own. */
static LanguageSession *language_open(Languages *languages, CettaLibraryContext *program,
                                      CettaLanguageId language) {
    LanguageSession *session = calloc(1u, sizeof(*session));
    CettaRuntimeSession *made = calloc(1u, sizeof(*made));
    if (!session || !made) {
        free(session);
        free(made);
        return NULL;
    }
    const CettaProfile *profile = cetta_resolve_he_default(language, NULL);
    struct CettaTermDomain *domain = cetta_library_context_term_domain(program);
    Arena *persistent = cetta_library_context_universe(program)->persistent_arena;
    *session = (LanguageSession){.language = language, .library = &made->libraries,
        .space = &made->space, .registry = &made->registry, .made = made};
    bool ready = cetta_runtime_session_init_in_domain(made, persistent, language, profile, domain);
    if (ready) {
        CettaLibraryContext *library = &made->libraries;
        memcpy(library->root_dir, program->root_dir, sizeof(library->root_dir));
        memcpy(library->working_dir, program->working_dir, sizeof(library->working_dir));
        memcpy(library->script_path, program->script_path, sizeof(library->script_path));
        memcpy(library->script_dir, program->script_dir, sizeof(library->script_dir));
        library->languages = languages;
        LanguageScope scope;
        language_enter(&scope, session);
        ready = cetta_runtime_session_open_root(made, persistent) &&
            cetta_runtime_load_prelude(&made->space, persistent, language, profile);
        language_leave(&scope);
    }
    if (!ready) {
        cetta_runtime_session_dispose(made);
        free(made);
        free(session);
        return NULL;
    }
    session->next = languages->first;
    languages->first = session;
    return session;
}

static LanguageSession *language_session(CettaLibraryContext *library, CettaLanguageId language) {
    Languages *languages = library->languages;
    if (!languages) {
        languages = calloc(1u, sizeof(*languages));
        if (!languages) return NULL;
        library->languages = languages;
        library->languages_free = languages_free;
    }
    for (LanguageSession *session = languages->first; session; session = session->next)
        if (session->language == language) return session;
    return language_open(languages, library, language);
}

/* A term on its way from one language into another. */
typedef struct {
    CettaLanguageId from, to;
    const void *self;   /* the space the sender's text calls &self */
} Crossing;

/* Each language writes truth in its own way, and &self is the space of the
 * program that reads it.  Everything else is the same value in both. */
static Atom *crossing_leaf(Arena *arena, Atom *leaf, void *context) {
    const Crossing *way = context;
    if (leaf->kind == ATOM_GROUNDED && leaf->ground.gkind == GV_SPACE &&
        leaf->ground.ptr == way->self)
        return atom_symbol_id(arena, g_builtin_syms.self);
    if (leaf->kind == ATOM_GROUNDED && leaf->ground.gkind == GV_BOOL &&
        way->to == CETTA_LANGUAGE_PETTA)
        return petta_semantics_boolean_value(arena, leaf->ground.bval);
    if (way->from == CETTA_LANGUAGE_PETTA &&
        (atom_is_symbol(leaf, "true") || atom_is_symbol(leaf, "false")))
        return atom_bool(arena, atom_is_symbol(leaf, "true"));
    return atom_deep_copy(arena, leaf);
}

static Atom *languages_error(Arena *arena, Atom *head, Atom **args, uint32_t nargs, const char *why) {
    Atom **call = arena_alloc(arena, (nargs + 1u) * sizeof(*call));
    call[0] = head;
    memcpy(call + 1, args, nargs * sizeof(*call));
    return atom_error(arena, atom_expr(arena, call, nargs + 1u), atom_symbol(arena, why));
}

bool cetta_languages_module_call(CettaLibraryContext *library, Space *space, Arena *arena,
                                 Atom *head, Atom **args, uint32_t nargs, CettaCallOutcome *out) {
    (void)space;
    if (nargs != 2u || !atom_is_symbol(head, "__cetta_lib_languages_in")) return false;
    const CettaLanguageSpec *language = args[0]->kind == ATOM_SYMBOL
        ? cetta_language_lookup(atom_name_cstr(args[0])) : NULL;
    if (!language || language->id != CETTA_LANGUAGE_RELAY) {
        *out = cetta_call_raised(languages_error(arena, head, args, nargs, "UnknownLanguage"));
        return true;
    }
    /* A session has one user at a time. */
    CETTA_SCOPED_WORLD(conversation);
    LanguageSession *session = language_session(library, language->id);
    if (!session) {
        *out = cetta_call_raised(languages_error(arena, head, args, nargs, "LanguageUnavailable"));
        return true;
    }
    Registry *names = eval_current_registry();
    Atom *self = names ? registry_lookup_id(names, g_builtin_syms.self) : NULL;
    Crossing there = {.from = library->session.language_id, .to = language->id,
        .self = self && self->kind == ATOM_GROUNDED && self->ground.gkind == GV_SPACE
            ? self->ground.ptr : NULL};
    Crossing back = {.from = there.to, .to = there.from};
    Atom *expression = atom_deep_copy_mapped(arena, args[1], crossing_leaf, &there);
    if (!expression) {
        eval_mark_interrupted(CETTA_EVAL_INCOMPLETE_CAPACITY);
        *out = cetta_call_interrupted();
        return true;
    }
    EvalOutcome outcome;
    eval_outcome_init(&outcome);
    LanguageScope scope;
    language_enter(&scope, session);
    eval_top_with_registry_outcome(session->space, arena,
        cetta_library_context_universe(session->library)->persistent_arena,
        session->registry, expression, &outcome, NULL, NULL);
    language_leave(&scope);
    for (size_t i = 0; i < outcome.results.len; ++i) {
        Atom *answer = atom_deep_copy_mapped(arena, outcome.results.items[i], crossing_leaf, &back);
        if (answer) outcome.results.items[i] = answer;
        else cetta_eval_completion_record(&outcome.completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
    }
    if (outcome.completion != CETTA_EVAL_COMPLETE) {
        eval_mark_interrupted(outcome.completion);
        *out = cetta_call_interrupted();
    } else if (outcome.petta_raised_error && outcome.results.len) {
        *out = cetta_call_raised(outcome.results.items[0]);
    } else {
        *out = cetta_call_completed_frontier(
            atom_expr(arena, outcome.results.items, outcome.results.len));
    }
    eval_outcome_free(&outcome);
    return true;
}
