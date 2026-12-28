#include "atom.h"
#include "eval.h"
#include "grounded.h"
#include "library.h"
#include "match.h"
#include "native_handle.h"
#include "native_query.h"
#include "parser.h"
#include "prime_semantics.h"
#include "session.h"
#include "space.h"
#include "symbol.h"
#include "term_universe.h"

#include <assert.h>
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static bool grounded_profile_contract(void) {
    CettaLibraryContext he_dtt = {0};
    CettaLibraryContext prime = {0};
    CettaLibraryContext petta = {0};
    cetta_eval_session_init(
        &he_dtt.session, CETTA_LANGUAGE_HE, cetta_profile_he_dtt());
    cetta_eval_session_init(
        &prime.session, CETTA_LANGUAGE_PRIME, cetta_profile_prime_default());
    cetta_eval_session_init(
        &petta.session, CETTA_LANGUAGE_PETTA, cetta_profile_petta_extended());

    SymbolId typing = symbol_intern_cstr(g_symbols, "normalize-type");
    SymbolId repra = symbol_intern_cstr(g_symbols, "repra");
    SymbolId ordinary = symbol_intern_cstr(g_symbols, "ordinary-constructor");

    eval_set_library_context(NULL);
    bool fallback_ok =
        is_grounded_op(g_builtin_syms.op_plus) &&
        !is_grounded_op(typing) &&
        !is_grounded_op(g_builtin_syms.prime_package) &&
        !is_grounded_op(repra) &&
        !is_grounded_op(ordinary);

    /* HE's dependent typing has no typing operations: they are Prime's. */
    eval_set_library_context(&he_dtt);
    bool he_dtt_ok =
        !is_grounded_op(typing) &&
        !is_grounded_op(g_builtin_syms.prime_package) &&
        !is_grounded_op(repra) && !is_grounded_op(ordinary);

    eval_set_library_context(&prime);
    bool prime_ok =
        is_grounded_op(typing) &&
        is_grounded_op(g_builtin_syms.prime_package) &&
        is_grounded_op(g_builtin_syms.prime_package) &&
        !is_grounded_op(repra) && !is_grounded_op(ordinary);

    eval_set_library_context(&petta);
    bool petta_ok =
        !is_grounded_op(typing) &&
        !is_grounded_op(g_builtin_syms.prime_package) &&
        is_grounded_op(repra) && is_grounded_op(repra) &&
        !is_grounded_op(ordinary);

    eval_set_library_context(&prime);
    bool restored_prime_ok =
        is_grounded_op(typing) &&
        is_grounded_op(g_builtin_syms.prime_package) &&
        !is_grounded_op(repra);

    eval_set_library_context(NULL);
    bool restored_fallback_ok =
        !is_grounded_op(typing) &&
        !is_grounded_op(g_builtin_syms.prime_package) &&
        !is_grounded_op(repra) && !is_grounded_op(ordinary);
    return fallback_ok && he_dtt_ok && prime_ok && petta_ok &&
           restored_prime_ok && restored_fallback_ok;
}

static uint32_t declared_type_count(Space *space, Arena *arena, Atom *subject) {
    Atom **types = NULL;
    uint32_t count = space_declared_types(
        space, SPACE_TYPES_SCHEMATIC_IN_ORDER, arena, subject, &types);
    free(types);
    return count;
}

static bool new_space_signatures(Space *space, Arena *arena, Atom *subject,
                                 uint32_t expected_count) {
    static const char *const expected[] = {
        "(-> SpaceType)", "(-> Atom SpaceType)", "(-> Atom Atom SpaceType)"};
    Atom **types = NULL;
    uint32_t count = space_get_declared_types(space, arena, subject, &types);
    bool ok = count == expected_count &&
        count <= sizeof(expected) / sizeof(*expected);
    for (uint32_t i = 0u; ok && i < count; i++) {
        size_t pos = 0u;
        Atom *signature = parse_sexpr(arena, expected[i], &pos);
        ok = signature && atom_eq(types[i], signature);
    }
    free(types);
    return ok;
}

/* HE's grounded operation types follow the active session, not the process:
 * new-space's kind and kind/backend signatures appear outside he-compat, and no
 * grounded type exists outside HE. */
static bool he_grounded_type_session_contract(Space *space, Arena *arena) {
    /* A library context is megabytes: the four live on the heap. */
    CettaLibraryContext *he_extended = calloc(1u, sizeof(*he_extended));
    CettaLibraryContext *he_compat = calloc(1u, sizeof(*he_compat));
    CettaLibraryContext *petta = calloc(1u, sizeof(*petta));
    CettaLibraryContext *prime = calloc(1u, sizeof(*prime));
    if (!he_extended || !he_compat || !petta || !prime) {
        free(he_extended);
        free(he_compat);
        free(petta);
        free(prime);
        return false;
    }
    cetta_eval_session_init(
        &he_extended->session, CETTA_LANGUAGE_HE, cetta_profile_he_extended());
    cetta_eval_session_init(
        &he_compat->session, CETTA_LANGUAGE_HE, cetta_profile_he_compat());
    cetta_eval_session_init(
        &petta->session, CETTA_LANGUAGE_PETTA, cetta_profile_petta_extended());
    cetta_eval_session_init(
        &prime->session, CETTA_LANGUAGE_PRIME, cetta_profile_prime_default());
    Atom *new_space = atom_symbol_id(arena, g_builtin_syms.new_space);
    Atom *plus = atom_symbol_id(arena, g_builtin_syms.op_plus);

    eval_set_library_context(he_extended);
    bool extended_ok = new_space_signatures(space, arena, new_space, 3u) &&
        declared_type_count(space, arena, plus) == 1u;
    eval_set_library_context(he_compat);
    bool compat_ok = new_space_signatures(space, arena, new_space, 1u) &&
        declared_type_count(space, arena, plus) == 1u;
    eval_set_library_context(petta);
    bool petta_ok = new_space_signatures(space, arena, new_space, 0u) &&
        declared_type_count(space, arena, plus) == 0u;
    eval_set_library_context(prime);
    bool prime_ok = new_space_signatures(space, arena, new_space, 0u) &&
        declared_type_count(space, arena, plus) == 0u;
    eval_set_library_context(he_extended);
    bool extended_again_ok =
        new_space_signatures(space, arena, new_space, 3u);
    eval_set_library_context(he_compat);
    bool compat_again_ok =
        new_space_signatures(space, arena, new_space, 1u);
    bool ok = extended_ok && compat_ok && petta_ok && prime_ok &&
        extended_again_ok && compat_again_ok;
    if (!ok) {
        CettaLibraryContext *contexts[] = {he_extended, he_compat, petta, prime};
        const char *names[] = {"he-extended", "he-compat", "petta", "prime"};
        for (size_t i = 0u; i < sizeof(contexts) / sizeof(*contexts); i++) {
            eval_set_library_context(contexts[i]);
            fprintf(stderr, "%s grounded types: new-space=%u plus=%u\n", names[i],
                declared_type_count(space, arena, new_space),
                declared_type_count(space, arena, plus));
        }
    }
    eval_set_library_context(NULL);
    free(he_extended);
    free(he_compat);
    free(petta);
    free(prime);
    return ok;
}

static Atom *module_atom(Arena *arena, const char *text) {
    size_t pos = 0u;
    return parse_sexpr(arena, text, &pos);
}

/* Render a list of atoms as one space-separated line. */
static void module_render(Arena *arena, Atom *const *atoms, CettaCount count,
                          char *out, size_t out_size) {
    size_t used = 0u;
    out[0] = '\0';
    for (CettaCount i = 0u; i < count && used < out_size; i++) {
        char *text = atom_to_string(arena, atoms[i]);
        used += (size_t)snprintf(out + used, out_size - used, "%s%s",
                                 i ? " " : "", text ? text : "?");
    }
}

static bool module_equation_answers(Space *space, Arena *arena,
                                    const char *query, const char *expected) {
    QueryResults results;
    query_results_init(&results);
    query_equations(space, module_atom(arena, query), arena, &results);
    Atom *answers[16];
    CettaCount count = results.len < 16u ? results.len : 16u;
    for (CettaCount i = 0u; i < count; i++)
        answers[i] = results.items[i].result;
    char rendered[512];
    module_render(arena, answers, count, rendered, sizeof(rendered));
    query_results_free(&results);
    if (strcmp(rendered, expected) != 0)
        fprintf(stderr, "equations of %s: [%s], expected [%s]\n", query,
                rendered, expected);
    return strcmp(rendered, expected) == 0;
}

static bool module_match_answers(Space *space, Arena *arena,
                                 const char *pattern, const char *expected) {
    Atom *query = module_atom(arena, pattern);
    SubstMatchSet matches;
    space_subst_query(space, arena, query, &matches);
    Atom *answers[16];
    CettaCount count = 0u;
    for (CettaIndex i = 0u; i < matches.len && count < 16u; i++) {
        Bindings final_b;
        if (!space_subst_match_with_seed(space, query, &matches.items[i],
                                         NULL, arena, &final_b))
            continue;
        answers[count++] = bindings_apply(&final_b, arena, query);
        bindings_free(&final_b);
    }
    smset_free(&matches);
    char rendered[512];
    module_render(arena, answers, count, rendered, sizeof(rendered));
    if (strcmp(rendered, expected) != 0)
        fprintf(stderr, "match of %s: [%s], expected [%s]\n", pattern,
                rendered, expected);
    return strcmp(rendered, expected) == 0;
}

/* PATTERN's atoms as the occurrence cursor lends them, each matched: their
 * instances, in the cursor's order. */
static bool module_cursor_answers(Space *space, Arena *arena,
                                  const char *pattern, const char *expected) {
    Atom *query = module_atom(arena, pattern);
    SpaceOccurrenceCursor cursor;
    space_occurrence_cursor_init_empty(&cursor);
    if (!space_occurrence_cursor_init(space, query, &cursor)) {
        fprintf(stderr, "cursor of %s declined\n", pattern);
        return false;
    }
    Atom *answers[16];
    CettaCount count = 0u;
    bool ended = false;
    for (;;) {
        Atom *atom = NULL;
        SpaceOccurrenceCursorStep step =
            space_occurrence_cursor_next(&cursor, NULL, &atom);
        if (step != SPACE_OCCURRENCE_CURSOR_ITEM) {
            ended = step == SPACE_OCCURRENCE_CURSOR_END;
            break;
        }
        Bindings b;
        bindings_init(&b);
        if (atom && count < 16u && match_atoms(query, atom, &b, arena))
            answers[count++] = bindings_apply(&b, arena, query);
        bindings_free(&b);
    }
    space_occurrence_cursor_release(&cursor);
    char rendered[512];
    module_render(arena, answers, count, rendered, sizeof(rendered));
    if (!ended || strcmp(rendered, expected) != 0)
        fprintf(stderr, "cursor of %s: [%s]%s, expected [%s]\n", pattern,
                rendered, ended ? "" : " (invalidated)", expected);
    return ended && strcmp(rendered, expected) == 0;
}

/* The native query engine's status for PATTERN over SPACE, collecting a
 * constant per answer. */
static CettaNativeQueryStatus module_native_query(Space *space, Arena *arena,
                                                  const char *pattern,
                                                  uint64_t *answers) {
    Atom *patterns[1] = {module_atom(arena, pattern)};
    CettaNativeQuery query = {
        .source = space,
        .patterns = patterns,
        .pattern_count = 1u,
        .template_atom = module_atom(arena, "found"),
        .consumer = CETTA_NATIVE_QUERY_COLLECT,
    };
    CettaNativeQueryResult result;
    CettaNativeQueryStatus status =
        cetta_native_query_run(&query, arena, &result);
    *answers = result.answers;
    return status;
}

static int module_text_compare(const void *left, const void *right) {
    const char *const *a = left, *const *b = right;
    return strcmp(*a, *b);
}

/* The answers of PATTERN as a bag: their texts sorted, against EXPECTED
 * written sorted.  A read answers a bag in every kind of space; an ordered
 * kind shows its order through peek, pop, get and truncate alone. */
static bool module_match_bag(Space *space, Arena *arena, const char *pattern,
                             const char *expected) {
    Atom *query = module_atom(arena, pattern);
    SubstMatchSet matches;
    space_subst_query(space, arena, query, &matches);
    const char *texts[16];
    CettaCount count = 0u;
    for (CettaIndex i = 0u; i < matches.len && count < 16u; i++) {
        Bindings final_b;
        if (!space_subst_match_with_seed(space, query, &matches.items[i],
                                         NULL, arena, &final_b))
            continue;
        Atom *answer = bindings_apply(&final_b, arena, query);
        bindings_free(&final_b);
        char *text = atom_to_string(arena, answer);
        texts[count++] = text ? text : "?";
    }
    smset_free(&matches);
    qsort(texts, (size_t)count, sizeof(*texts), module_text_compare);
    char rendered[512];
    size_t used = 0u;
    rendered[0] = '\0';
    for (CettaCount i = 0u; i < count && used < sizeof(rendered); i++)
        used += (size_t)snprintf(rendered + used, sizeof(rendered) - used,
                                 "%s%s", i ? " " : "", texts[i]);
    if (strcmp(rendered, expected) != 0)
        fprintf(stderr, "match of %s as a bag: [%s], expected [%s]\n", pattern,
                rendered, expected);
    return strcmp(rendered, expected) == 0;
}

static bool module_types_are(Space *space, Arena *arena, const char *subject,
                             const char *expected) {
    Atom **types = NULL;
    uint32_t count = space_declared_types(
        space, SPACE_TYPES_SCHEMATIC_IN_ORDER, arena, module_atom(arena, subject), &types);
    char rendered[512];
    module_render(arena, types, count, rendered, sizeof(rendered));
    free(types);
    if (strcmp(rendered, expected) != 0)
        fprintf(stderr, "types of %s: [%s], expected [%s]\n", subject,
                rendered, expected);
    return strcmp(rendered, expected) == 0;
}

#define MODULE_CHECK(condition)                                           \
    do {                                                                  \
        if (!(condition)) {                                               \
            fprintf(stderr, "module dependency contract, line %d: %s\n", \
                    __LINE__, #condition);                                \
            return false;                                                 \
        }                                                                 \
    } while (0)

/* A bounded set of generated fixtures is reused under an exclusive lock.
 * Profile runs cannot rewrite one another's selected source versions. */
static const char SOURCE_IMAGE_DIRECTORY[] = "runtime/bootstrap/source-image-controls";

static bool source_image_write(const char *name, const char *text) {
    char path[PATH_MAX];
    int n = snprintf(path, sizeof(path), "%s/%s.metta", SOURCE_IMAGE_DIRECTORY, name);
    if (n <= 0 || (size_t)n >= sizeof(path)) return false;
    FILE *file = fopen(path, "wb");
    if (!file) return false;
    size_t length = strlen(text);
    bool ok = fwrite(text, 1u, length, file) == length;
    return fclose(file) == 0 && ok;
}

static bool source_image_capture(CettaLibraryContext *ctx, CettaModuleSpecKind kind,
    const char *name, Arena *arena, CettaModuleSourceReference **reference, Atom **error) {
    CettaModuleSpec spec = {.kind = kind};
    int a = snprintf(spec.raw_spec, sizeof(spec.raw_spec), "%s", name);
    int b = snprintf(spec.path_or_member, sizeof(spec.path_or_member), "%s", name);
    return a > 0 && (size_t)a < sizeof(spec.raw_spec) &&
        b > 0 && (size_t)b < sizeof(spec.path_or_member) &&
        cetta_library_module_source_capture(ctx, &spec, arena, reference, error);
}

static bool source_image_scope_query(CettaLibraryContext *ctx, const char *spec,
    size_t values, bool expected_read, bool expected_binding) {
    char text[4096];
    int n = snprintf(text, sizeof(text),
        "(scope:profile lexical-fresh per-call reference)\n"
        "!(import! &self %s)\n!(let $x outer (frozen-pick", spec);
    if (n <= 0 || (size_t)n >= sizeof(text)) return false;
    size_t length = (size_t)n;
    for (size_t i = 0u; i < values; i++) {
        n = snprintf(text + length, sizeof(text) - length, " seed");
        if (n <= 0 || (size_t)n >= sizeof(text) - length) return false;
        length += (size_t)n;
    }
    n = snprintf(text + length, sizeof(text) - length, " $x $x))\n");
    if (n <= 0 || (size_t)n >= sizeof(text) - length) return false;
    Arena arena; arena_init(&arena);
    TermUniverse universe; term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &arena);
    AtomId *ids = NULL;
    char error[512];
    CettaLibraryContext *previous = eval_swap_library_context(ctx);
    int count = prime_semantics_read_source_text_ids(NULL, text, &universe,
        &ids, error, sizeof(error));
    eval_swap_library_context(previous);
    Atom *query = count > 0 ? term_universe_get_atom(&universe, ids[count - 1]) : NULL;
    Atom *outer = query && query->kind == ATOM_EXPR && query->expr.len >= 4u &&
        atom_is_symbol_id(query->expr.elems[0], g_builtin_syms.let) ? query->expr.elems[1] : NULL;
    Atom *body = outer ? query->expr.elems[3] : NULL;
    bool shaped = outer && outer->kind == ATOM_VAR && body && body->kind == ATOM_EXPR &&
        body->expr.len == values + 3u && atom_is_symbol(body->expr.elems[0], "frozen-pick") &&
        body->expr.elems[values + 1u]->kind == ATOM_VAR &&
        body->expr.elems[values + 2u]->kind == ATOM_VAR &&
        var_id_eq(body->expr.elems[values + 1u]->var_id, body->expr.elems[values + 2u]->var_id);
    bool binding = shaped && !var_id_eq(outer->var_id, body->expr.elems[values + 1u]->var_id);
    bool ok = expected_read ? shaped && binding == expected_binding
        : count < 0 && !ids && error[0];
    if (!ok) fprintf(stderr, "source image scope %s: forms=%d binding=%d error=%s\n",
        spec, count, binding, error);
    if (!ok && query) fprintf(stderr, "source image query: %s\n", atom_to_string(&arena, query));
    free(ids); term_universe_free(&universe); arena_free(&arena);
    return ok;
}

static bool module_source_image_contract(void) {
    bool ok = false;
    int lock_fd = -1;
    CettaLibraryContext *contexts[3] = {NULL, NULL, NULL};
    bool initialized[3] = {false, false, false};
    CettaModuleSourceReference *a = NULL, *b = NULL, *alias = NULL;
    CettaModuleSourceReference *parent = NULL, *child = NULL, *bad = NULL, *native = NULL;
    CettaModuleSourceReference *words = NULL, *include_words = NULL, *git = NULL;
    CettaModuleSourceScope scope = {0};
    bool foreign_directory = false;
    CettaLibraryContext *previous = eval_current_library_context();
    Arena persistent, scratch; arena_init(&persistent); arena_init(&scratch);
    TermUniverse universe; term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    Space spaces[3]; Registry registries[3];
    for (size_t i = 0u; i < 3u; i++) {
        space_init_with_universe(&spaces[i], &universe); registry_init(&registries[i]);
        registry_bind_id(&registries[i], g_builtin_syms.self, atom_space(&persistent, &spaces[i]));
    }
#define SOURCE_CHECK(condition) do { if (!(condition)) { \
    fprintf(stderr, "source image contract line %d: %s\n", __LINE__, #condition); \
    goto cleanup; } } while (0)
    SOURCE_CHECK(mkdir(SOURCE_IMAGE_DIRECTORY, 0700) == 0 || errno == EEXIST);
    char lock_path[PATH_MAX];
    snprintf(lock_path, sizeof(lock_path), "%s/lock", SOURCE_IMAGE_DIRECTORY);
    lock_fd = open(lock_path, O_CREAT | O_RDWR, 0600);
    SOURCE_CHECK(lock_fd >= 0);
    struct flock lock = {.l_type = F_WRLCK, .l_whence = SEEK_SET};
    int locked;
    do { locked = fcntl(lock_fd, F_SETLKW, &lock); } while (locked < 0 && errno == EINTR);
    SOURCE_CHECK(locked == 0);
    static const char version_a[] =
        "(scope:binder (frozen-pick value pattern body))\n"
        "(scope:binder (frozen-pick value value value value value value pattern body))\n"
        "(= (frozen-value) A)\n";
    static const char version_b[] = "(= (frozen-value) B)\n";
    SOURCE_CHECK(source_image_write("main", "") && source_image_write("frozen_shapes", version_a) &&
        source_image_write("frozen_parent", "!(import! &self frozen_child)\n(= (parent-value) parent)\n") &&
        source_image_write("frozen_child", "(= (child-value) A)\n") &&
        source_image_write("bad_shapes", "(scope:binder (unfinished") &&
        source_image_write("unprepared", "(= (unprepared-value) forbidden)\n"));
    for (size_t i = 0u; i < 3u; i++) {
        contexts[i] = calloc(1u, sizeof(*contexts[i]));
        SOURCE_CHECK(contexts[i]);
        cetta_library_context_init_for_language_profile(contexts[i], CETTA_LANGUAGE_PRIME,
            cetta_profile_prime_default());
        initialized[i] = true;
        cetta_library_context_set_script_path(contexts[i],
            "runtime/bootstrap/source-image-controls/main.metta");
        if (i == 0u) {
            contexts[i]->module_mounts = calloc(1u, sizeof(*contexts[i]->module_mounts));
            SOURCE_CHECK(contexts[i]->module_mounts);
            contexts[i]->module_mount_cap = contexts[i]->module_mount_len = 1u;
            CettaModuleMount *mount = calloc(1u, sizeof(*mount));
            contexts[i]->module_mounts[0] = mount;
            SOURCE_CHECK(mount);
            mount->provider_kind = CETTA_MODULE_PROVIDER_GIT_REMOTE;
            mount->profile_visibility_mask = cetta_profile_mask(cetta_profile_prime_default());
            snprintf(mount->namespace_name, sizeof(mount->namespace_name), "frozen_git");
            int written = snprintf(mount->root_path, sizeof(mount->root_path),
                "%s/%s/frozen_shapes.metta", contexts[i]->working_dir, SOURCE_IMAGE_DIRECTORY);
            SOURCE_CHECK(written > 0 && (size_t)written < sizeof(mount->root_path));
            contexts[i]->session.module_policy.provider_flags |= CETTA_MODULE_PROVIDER_GIT;
        }
        if (i < 2u) SOURCE_CHECK(cetta_library_source_catalogue_begin(contexts[i]));
    }
    Atom *error = NULL;
    SOURCE_CHECK(source_image_capture(contexts[0], CETTA_MODULE_SPEC_MODULE_NAME, "frozen_shapes", &scratch, &a, &error));
    const uint8_t *a_bytes, *alias_bytes; size_t a_length, alias_length; const char *path;
    SOURCE_CHECK(cetta_library_module_source_view(a, &a_bytes, &a_length, &path) &&
        a_length == strlen(version_a) && !memcmp(a_bytes, version_a, a_length));
    SOURCE_CHECK(source_image_write("frozen_shapes", version_b));
    SOURCE_CHECK(source_image_capture(contexts[0], CETTA_MODULE_SPEC_RELATIVE_FILE, path, &scratch, &alias, &error) &&
        cetta_library_module_source_view(alias, &alias_bytes, &alias_length, NULL) &&
        alias_bytes == a_bytes && alias_length == a_length);
    SOURCE_CHECK(source_image_capture(contexts[1], CETTA_MODULE_SPEC_MODULE_NAME, "frozen_shapes", &scratch, &b, &error));
    SOURCE_CHECK(source_image_capture(contexts[0], CETTA_MODULE_SPEC_MODULE_NAME, "frozen_git", &scratch, &git, &error));
    uint32_t route_flags = contexts[0]->session.module_policy.provider_flags;
    contexts[0]->session.module_policy.provider_flags &= ~CETTA_MODULE_PROVIDER_REGISTERED_ROOTS;
    SOURCE_CHECK(cetta_library_module_source_lookup(contexts[0], "frozen_git", NULL, NULL) ==
        CETTA_MODULE_SOURCE_REFUSED && !cetta_library_module_source_enter(contexts[0], git, &scope) &&
        cetta_library_module_source_view(git, NULL, NULL, NULL));
    contexts[0]->session.module_policy.provider_flags = route_flags;
    SOURCE_CHECK(source_image_scope_query(contexts[0], "frozen_shapes", 1u, true, true) &&
        source_image_scope_query(contexts[1], "frozen_shapes", 1u, true, false) &&
        source_image_scope_query(contexts[0], "frozen_shapes", 1u, true, true) &&
        source_image_scope_query(contexts[0], "frozen_shapes", 6u, true, true) &&
        source_image_scope_query(contexts[1], "frozen_shapes", 6u, true, false));
    SOURCE_CHECK(source_image_capture(contexts[0], CETTA_MODULE_SPEC_MODULE_NAME, "frozen_parent", &scratch, &parent, &error));
    SOURCE_CHECK(cetta_library_module_source_enter(contexts[0], parent, &scope));
    SOURCE_CHECK(contexts[0]->loads.import_dir_len < contexts[0]->loads.import_dir_cap);
    snprintf(contexts[0]->loads.import_dirs[contexts[0]->loads.import_dir_len++], PATH_MAX, ".");
    foreign_directory = true;
    SOURCE_CHECK(!source_image_capture(contexts[0], CETTA_MODULE_SPEC_MODULE_NAME, "frozen_child", &scratch, &child, &error) &&
        !child && !cetta_library_module_source_leave(&scope) && scope.active);
    contexts[0]->loads.import_dir_len--; foreign_directory = false;
    SOURCE_CHECK(source_image_capture(contexts[0], CETTA_MODULE_SPEC_MODULE_NAME, "frozen_child", &scratch, &child, &error));
    SOURCE_CHECK(cetta_library_module_source_leave(&scope));
    SOURCE_CHECK(!cetta_library_module_source_enter(contexts[1], parent, &scope));
    SOURCE_CHECK(source_image_write("frozen_child", "(= (child-value) B)\n"));
    SOURCE_CHECK(source_image_capture(contexts[0], CETTA_MODULE_SPEC_MODULE_NAME, "bad_shapes", &scratch, &bad, &error));
    SOURCE_CHECK(source_image_write("bad_shapes", version_a));
    SOURCE_CHECK(source_image_scope_query(contexts[0], "bad_shapes", 1u, false, false) &&
        source_image_scope_query(contexts[1], "bad_shapes", 1u, true, true) &&
        source_image_scope_query(contexts[1], "bad_shapes", 6u, true, true) &&
        source_image_scope_query(contexts[0], "bad_shapes", 1u, false, false));
    eval_set_library_context(contexts[0]);
    CettaLibraryMask mask = contexts[0]->active_mask;
    SOURCE_CHECK(source_image_capture(contexts[0], CETTA_MODULE_SPEC_STDLIB, "str", &scratch, &native, &error) &&
        contexts[0]->active_mask == mask);
    SOURCE_CHECK(cetta_library_import_module(contexts[0], "str", &spaces[0], false,
        &scratch, &persistent, &registries[0], -1, NULL, &error) && contexts[0]->active_mask != mask);
    SOURCE_CHECK(source_image_capture(contexts[0], CETTA_MODULE_SPEC_STDLIB, "math", &scratch, &words, &error));
    SOURCE_CHECK(cetta_library_source_catalogue_freeze(contexts[0]));
    SOURCE_CHECK(cetta_library_import_module(contexts[0], "math", &spaces[0], false,
        &scratch, &persistent, &registries[0], -1, NULL, &error));
    SOURCE_CHECK(!cetta_library_context_prime_snapshot_source_admitted(contexts[0]));
    SOURCE_CHECK(cetta_library_include_module(contexts[0], "frozen_shapes", &spaces[0],
        &scratch, &persistent, &registries[0], -1, NULL, &error));
    SOURCE_CHECK(module_equation_answers(&spaces[0], &scratch, "(frozen-value)", "A"));
    SOURCE_CHECK(cetta_library_include_module(contexts[0], "frozen_parent", &spaces[0],
        &scratch, &persistent, &registries[0], -1, NULL, &error));
    SOURCE_CHECK(module_equation_answers(&spaces[0], &scratch, "(child-value)", "A"));
    SpaceReadToken before = space_read_token(&spaces[0]);
    SOURCE_CHECK(!cetta_library_include_module(contexts[0], "unprepared", &spaces[0],
        &scratch, &persistent, &registries[0], -1, NULL, &error) &&
        atom_is_symbol(error, "ModuleSourceNotCaptured") && space_read_token_is_current(before));
    uint32_t flags = contexts[0]->session.module_policy.provider_flags;
    contexts[0]->session.module_policy.provider_flags = 0u;
    SOURCE_CHECK(cetta_library_module_source_lookup(contexts[0], "frozen_shapes", NULL, NULL) ==
        CETTA_MODULE_SOURCE_REFUSED && cetta_library_module_source_view(a, NULL, NULL, NULL));
    contexts[0]->session.module_policy.provider_flags = flags;
    char saved = contexts[0]->working_dir[0]; contexts[0]->working_dir[0] = '#';
    SOURCE_CHECK(cetta_library_module_source_lookup(contexts[0], "frozen_shapes", NULL, NULL) ==
        CETTA_MODULE_SOURCE_REFUSED);
    contexts[0]->working_dir[0] = saved;
    eval_set_library_context(contexts[1]);
    SOURCE_CHECK(cetta_library_include_module(contexts[1], "frozen_shapes", &spaces[1],
        &scratch, &persistent, &registries[1], -1, NULL, &error) &&
        module_equation_answers(&spaces[1], &scratch, "(frozen-value)", "B"));
    SOURCE_CHECK(source_image_capture(contexts[1], CETTA_MODULE_SPEC_STDLIB, "math",
        &scratch, &include_words, &error) && !contexts[1]->active_mask);
    SOURCE_CHECK(cetta_library_source_catalogue_freeze(contexts[1]));
    SOURCE_CHECK(cetta_library_include_module(contexts[1], "math", &spaces[1],
        &scratch, &persistent, &registries[1], -1, NULL, &error) && contexts[1]->active_mask);
    mask = contexts[1]->active_mask;
    contexts[1]->session.module_policy.provider_flags = 0u;
    SOURCE_CHECK(!cetta_library_import_module(contexts[1], "str", &spaces[1], false,
        &scratch, &persistent, &registries[1], -1, NULL, &error) && contexts[1]->active_mask == mask);
    eval_set_library_context(contexts[2]);
    SOURCE_CHECK(cetta_library_include_module(contexts[2], "frozen_shapes", &spaces[2],
        &scratch, &persistent, &registries[2], -1, NULL, &error) &&
        !cetta_library_source_catalogue_begin(contexts[2]));
    eval_set_library_context(previous);
    cetta_library_context_free(contexts[0]); initialized[0] = false;
    SOURCE_CHECK(cetta_library_module_source_view(a, &a_bytes, &a_length, NULL) &&
        a_length == strlen(version_a) && !memcmp(a_bytes, version_a, a_length) &&
        !cetta_library_module_source_enter(contexts[0], a, &scope));
    CettaStorageCensus census = {0};
    cetta_library_module_source_storage(a, &census); cetta_storage_finish(&census);
    bool counted = !census.incomplete && !census.invalidated && !census.overflow && census.bytes > a_length;
    cetta_storage_census_free(&census);
    SOURCE_CHECK(counted);
    ok = true;
cleanup:
    if (foreign_directory) contexts[0]->loads.import_dir_len--;
    cetta_library_module_source_leave(&scope);
    eval_set_library_context(previous);
    for (size_t i = 0u; i < 3u; i++) {
        if (initialized[i]) cetta_library_context_free(contexts[i]);
        free(contexts[i]); registry_free(&registries[i]); space_free(&spaces[i]);
    }
    cetta_library_module_source_release(a); cetta_library_module_source_release(b);
    cetta_library_module_source_release(alias); cetta_library_module_source_release(parent);
    cetta_library_module_source_release(child); cetta_library_module_source_release(bad);
    cetta_library_module_source_release(native);
    cetta_library_module_source_release(words);
    cetta_library_module_source_release(include_words);
    cetta_library_module_source_release(git);
    term_universe_free(&universe); arena_free(&scratch); arena_free(&persistent);
    if (lock_fd >= 0) close(lock_fd);
    return ok;
#undef SOURCE_CHECK
}

/* HE's ModuleSpace: a space reads its own atoms, then those it imports as a
 * prefix, then each dependency's own atoms in import order.  Listing and
 * mutation see the space's own atoms; a dependency's change advances its
 * importers' revisions; links end with either space and travel with a
 * committed transaction. */
static bool space_module_dependency_contract(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    arena_init(&persistent);
    arena_set_runtime_kind(&persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    Space top, a_mod, d_mod;
    space_init_with_universe(&top, &universe);
    space_init_with_universe(&a_mod, &universe);
    space_init_with_universe(&d_mod, &universe);
    /* Each space carries the library as an imported prefix. */
    Space *spaces[3] = {&top, &a_mod, &d_mod};
    for (int i = 0; i < 3; i++) {
        space_add(spaces[i], module_atom(&scratch, "(= (dep-f) lib)"));
        space_add(spaces[i], module_atom(&scratch, "(: dep-g (-> Lib Lib))"));
        MODULE_CHECK(space_mark_imported_prefix(spaces[i]));
    }
    space_add(&top, module_atom(&scratch, "(= (dep-f) top)"));
    space_add(&top, module_atom(&scratch, "(dep-fact top)"));
    space_add(&a_mod, module_atom(&scratch, "(= (dep-f) a)"));
    space_add(&a_mod, module_atom(&scratch, "(dep-fact a)"));
    space_add(&a_mod, module_atom(&scratch, "(: dep-g (-> A A))"));
    space_add(&d_mod, module_atom(&scratch, "(= (dep-f) d)"));
    space_add(&d_mod, module_atom(&scratch, "(dep-fact d)"));

    /* Linking: once per dependency, never to itself; a link advances the
     * importer's revisions and ends its prefix epoch. */
    SpaceReadToken before_link = space_read_token(&top);
    uint64_t global_before_link = space_global_mutation_epoch();
    uint64_t equations_before = space_equation_revision(&top);
    MODULE_CHECK(!space_add_dependency(&top, &top));
    MODULE_CHECK(space_add_dependency(&top, &a_mod));
    MODULE_CHECK(space_add_dependency(&top, &d_mod));
    MODULE_CHECK(space_add_dependency(&top, &a_mod));
    MODULE_CHECK(space_dependency_count(&top) == 2u);
    MODULE_CHECK(space_dependency_at(&top, 0u) == &a_mod);
    MODULE_CHECK(space_dependency_at(&top, 1u) == &d_mod);
    MODULE_CHECK(!space_read_token_is_current(before_link));
    MODULE_CHECK(!space_read_token_prefix_intact(before_link));
    MODULE_CHECK(space_equation_revision(&top) != equations_before);
    MODULE_CHECK(space_global_mutation_epoch() != global_before_link);
    MODULE_CHECK(space_has_dependencies(&top));
    MODULE_CHECK(!space_has_dependencies(&a_mod));

    /* Composed reads: own, imported prefix, then each dependency's own
     * atoms; a dependency's prefix is not read again. */
    MODULE_CHECK(module_equation_answers(&top, &scratch, "(dep-f)",
                                         "top lib a d"));
    MODULE_CHECK(module_match_answers(&top, &scratch, "(dep-fact $x)",
                                      "(dep-fact top) (dep-fact a) "
                                      "(dep-fact d)"));
    /* One parse, so both conjuncts share $x. */
    BindingSet conjunction;
    Atom *conjunct = module_atom(&scratch, "(, (dep-fact $x) (dep-fact $x))");
    Atom *patterns[2] = {conjunct->expr.elems[1], conjunct->expr.elems[2]};
    space_query_conjunction(&top, &scratch, patterns, 2u, NULL, &conjunction);
    MODULE_CHECK(conjunction.len == 3u);
    binding_set_free(&conjunction);
    MODULE_CHECK(module_types_are(&top, &scratch, "dep-g",
                                  "(-> Lib Lib) (-> A A)"));
    SymbolId f_head = symbol_intern_cstr(g_symbols, "dep-f");
    SpaceEquationCursor cursor;
    SpaceEquationOccurrenceId occurrence;
    SpaceEquationOccurrence resolved;
    const char *cursor_order[4] = {"top", "lib", "a", "d"};
    MODULE_CHECK(space_equation_cursor_init(&top, f_head, &cursor));
    for (int i = 0; i < 4; i++) {
        MODULE_CHECK(space_equation_cursor_next(&cursor, &occurrence) ==
                     SPACE_EQUATION_CURSOR_ITEM);
        MODULE_CHECK(space_equation_occurrence_resolve(occurrence, &resolved));
        MODULE_CHECK(atom_eq(resolved.rhs,
                             module_atom(&scratch, cursor_order[i])));
    }
    MODULE_CHECK(space_equation_cursor_next(&cursor, &occurrence) ==
                 SPACE_EQUATION_CURSOR_END);
    /* A module holding only the library, as one of directives does, adds
     * nothing to any read. */
    Space library_only;
    space_init_with_universe(&library_only, &universe);
    space_add(&library_only, module_atom(&scratch, "(= (dep-f) lib)"));
    space_add(&library_only,
              module_atom(&scratch, "(: dep-g (-> Lib Lib))"));
    MODULE_CHECK(space_mark_imported_prefix(&library_only));
    MODULE_CHECK(space_add_dependency(&top, &library_only));
    MODULE_CHECK(space_equation_cursor_init(&top, f_head, &cursor));
    for (int i = 0; i < 4; i++) {
        MODULE_CHECK(space_equation_cursor_next(&cursor, &occurrence) ==
                     SPACE_EQUATION_CURSOR_ITEM);
        MODULE_CHECK(space_equation_occurrence_resolve(occurrence, &resolved));
        MODULE_CHECK(atom_eq(resolved.rhs,
                             module_atom(&scratch, cursor_order[i])));
    }
    MODULE_CHECK(space_equation_cursor_next(&cursor, &occurrence) ==
                 SPACE_EQUATION_CURSOR_END);
    MODULE_CHECK(module_equation_answers(&top, &scratch, "(dep-f)",
                                         "top lib a d"));
    MODULE_CHECK(module_match_answers(&top, &scratch, "(: dep-g $t)",
                                      "(: dep-g (-> Lib Lib)) "
                                      "(: dep-g (-> A A))"));
    MODULE_CHECK(module_types_are(&top, &scratch, "dep-g",
                                  "(-> Lib Lib) (-> A A)"));
    space_free(&library_only);
    MODULE_CHECK(space_dependency_count(&top) == 2u);
    MODULE_CHECK(space_equations_may_match_known_head(&top, f_head));
    MODULE_CHECK(space_single_linear_equation(&top, f_head) == NULL);
    SymbolId g_head = symbol_intern_cstr(g_symbols, "dep-g");
    MODULE_CHECK(space_head_declares_type(&top, g_head));
    MODULE_CHECK(space_head_has_arrow_signature(&top, g_head, 1u));
    MODULE_CHECK(space_view_length64(&top) == 4u + 3u + 2u);
    MODULE_CHECK(atom_eq(space_view_get_at64(&top, 4u),
                         module_atom(&scratch, "(= (dep-f) a)")));
    MODULE_CHECK(atom_eq(space_view_get_at64(&top, 7u),
                         module_atom(&scratch, "(= (dep-f) d)")));
    MODULE_CHECK(space_view_get_at64(&top, 9u) == NULL);

    /* A module-only head is defined through the importer. */
    space_add(&d_mod, module_atom(&scratch, "(= (only-d) yes)"));
    SymbolId only_d = symbol_intern_cstr(g_symbols, "only-d");
    MODULE_CHECK(space_equations_may_match_known_head(&top, only_d));
    MODULE_CHECK(module_equation_answers(&top, &scratch, "(only-d)", "yes"));

    /* Listing, counting and removal see the space's own atoms. */
    MODULE_CHECK(space_length64(&top) == 4u);
    MODULE_CHECK(!space_remove(&top, module_atom(&scratch, "(dep-fact a)")));
    MODULE_CHECK(space_length64(&a_mod) == 5u);

    /* The occurrence cursor reads as match does: the space's own atoms, then
     * each dependency's own atoms past its imported prefix. */
    MODULE_CHECK(module_cursor_answers(&top, &scratch, "(dep-fact $x)",
                                       "(dep-fact top) (dep-fact a) "
                                       "(dep-fact d)"));

    /* Accelerators over one space's storage decline.  The native query
     * engine answers a space of its own atoms, and declines one with
     * dependencies. */
    uint64_t native_answers = 0u;
    MODULE_CHECK(module_native_query(&a_mod, &scratch, "(dep-fact $x)",
                                     &native_answers) ==
                     CETTA_NATIVE_QUERY_DONE &&
                 native_answers == 1u);
    MODULE_CHECK(module_native_query(&top, &scratch, "(dep-fact $x)",
                                     &native_answers) ==
                 CETTA_NATIVE_QUERY_DECLINED);
    bool applicable = true;
    (void)space_match_exists_ground_exact(
        &top, module_atom(&scratch, "(dep-fact a)"), &applicable);
    MODULE_CHECK(!applicable);
    uint64_t counted = 0u;
    MODULE_CHECK(!space_match_count_conjunction64(
        &top, &scratch, patterns, 2u, NULL, &counted));
    MODULE_CHECK(space_declaration_may_match_subject(
        &top, module_atom(&scratch, "dep-g")));

    /* A dependency's append advances the importer's revisions but keeps
     * its prefix epoch; a removal from it ends that epoch too. */
    SpaceReadToken before_append = space_read_token(&top);
    equations_before = space_equation_revision(&top);
    space_add(&d_mod, module_atom(&scratch, "(= (dep-f) d2)"));
    MODULE_CHECK(!space_read_token_is_current(before_append));
    MODULE_CHECK(space_read_token_prefix_intact(before_append));
    MODULE_CHECK(space_equation_revision(&top) != equations_before);
    MODULE_CHECK(module_equation_answers(&top, &scratch, "(dep-f)",
                                         "top lib a d d2"));
    SpaceReadToken before_removal = space_read_token(&top);
    MODULE_CHECK(space_remove(&d_mod, module_atom(&scratch, "(= (dep-f) d2)")));
    MODULE_CHECK(!space_read_token_prefix_intact(before_removal));
    MODULE_CHECK(module_equation_answers(&top, &scratch, "(dep-f)",
                                         "top lib a d"));

    /* A copy reads through the same dependencies. */
    Space *copy = space_heap_clone_shallow(&top);
    MODULE_CHECK(copy && space_dependency_count(copy) == 2u);
    MODULE_CHECK(space_imported_length(copy) == 2u);
    MODULE_CHECK(module_equation_answers(copy, &scratch, "(dep-f)",
                                         "top lib a d"));
    /* A transaction keeps the imports made inside it when committed. */
    Space extra;
    space_init_with_universe(&extra, &universe);
    space_add(&extra, module_atom(&scratch, "(= (dep-f) extra)"));
    MODULE_CHECK(space_add_dependency(copy, &extra));
    space_replace_contents(&top, copy);
    MODULE_CHECK(space_dependency_count(&top) == 3u);
    MODULE_CHECK(space_dependency_count(copy) == 0u);
    MODULE_CHECK(module_equation_answers(&top, &scratch, "(dep-f)",
                                         "top lib a d extra"));
    space_free(copy);
    free(copy);
    /* A discarded copy drops its links with it. */
    copy = space_heap_clone_shallow(&top);
    MODULE_CHECK(copy && space_dependency_count(copy) == 3u);
    space_free(copy);
    free(copy);
    MODULE_CHECK(space_dependency_count(&top) == 3u);
    space_add(&extra, module_atom(&scratch, "(= (dep-f) extra2)"));
    MODULE_CHECK(module_equation_answers(&top, &scratch, "(dep-f)",
                                         "top lib a d extra extra2"));
    /* A rebuild from a fresh copy, as a backend change or a stable removal
     * does, keeps the space's links. */
    Space fresh;
    space_init_with_universe(&fresh, &universe);
    for (CettaIndex i = 0u; i < space_length64(&top); i++)
        space_add_atom_id(&fresh, space_get_atom_id_at64(&top, i));
    space_replace_contents(&top, &fresh);
    space_free(&fresh);
    MODULE_CHECK(space_dependency_count(&top) == 3u);
    MODULE_CHECK(module_equation_answers(&top, &scratch, "(dep-f)",
                                         "top lib a d extra extra2"));

    /* An overlay reads its root's dependencies. */
    Space overlay;
    space_init_overlay(&overlay, &top);
    space_add(&overlay, module_atom(&scratch, "(= (dep-f) scratch)"));
    MODULE_CHECK(space_has_dependencies(&overlay));
    MODULE_CHECK(module_equation_answers(
        &overlay, &scratch, "(dep-f)",
        "top scratch lib a d extra extra2"));
    MODULE_CHECK(module_match_answers(
        &overlay, &scratch, "(dep-fact $x)",
        "(dep-fact top) (dep-fact a) (dep-fact d)"));
    Space nested_overlay;
    space_init_overlay(&nested_overlay, &overlay);
    MODULE_CHECK(module_match_answers(
        &nested_overlay, &scratch, "(dep-fact $x)",
        "(dep-fact top) (dep-fact a) (dep-fact d)"));
    space_add(&d_mod, module_atom(&scratch, "(= (dep-effect) 42)"));
    SpaceTheoryToken overlay_program = space_theory_token(&nested_overlay);
    SpaceEquationToken overlay_equations = space_equation_token(&nested_overlay);
    SpaceReadToken overlay_read = space_read_token(&nested_overlay);
    SymbolId effect_head = symbol_intern_cstr(g_symbols, "dep-effect");
    MODULE_CHECK(space_query_effect_for_head(&nested_overlay, effect_head,
        CETTA_RULE_SYNTAX_ORDINARY, NULL) ==
                 CETTA_GSLT_QUERY_EFFECT_PURE);
    space_add(&d_mod, module_atom(&scratch,
                       "(= (dep-effect) (match &self (dep-fact $x) $x))"));
    MODULE_CHECK(!space_theory_token_is_current(overlay_program));
    MODULE_CHECK(!space_equation_token_is_current(overlay_equations));
    MODULE_CHECK(!space_read_token_is_current(overlay_read));
    MODULE_CHECK(!space_read_token_matches_live_space(overlay_read,
                                                      &nested_overlay));
    MODULE_CHECK(space_read_token_prefix_intact(overlay_read));
    MODULE_CHECK(space_query_effect_for_head(&nested_overlay, effect_head,
        CETTA_RULE_SYNTAX_ORDINARY, NULL) !=
                 CETTA_GSLT_QUERY_EFFECT_PURE);
    MODULE_CHECK(space_remove(&d_mod, module_atom(&scratch,
                       "(= (dep-effect) (match &self (dep-fact $x) $x))")));
    MODULE_CHECK(space_remove(&d_mod,
                              module_atom(&scratch, "(= (dep-effect) 42)")));
    MODULE_CHECK(!space_read_token_prefix_intact(overlay_read));
    space_free(&nested_overlay);
    space_free(&overlay);

    /* A join may use a different module for each conjunct. Duplicate
     * occurrences contribute independently, rather than being coalesced. */
    Space join_top, join_left, join_right;
    space_init_with_universe(&join_top, &universe);
    space_init_with_universe(&join_left, &universe);
    space_init_with_universe(&join_right, &universe);
    space_add(&join_left, module_atom(&scratch, "(dep-left shared)"));
    space_add(&join_left, module_atom(&scratch, "(dep-left shared)"));
    space_add(&join_right, module_atom(&scratch, "(dep-right shared)"));
    space_add(&join_right, module_atom(&scratch, "(dep-right shared)"));
    MODULE_CHECK(space_add_dependency(&join_top, &join_left));
    MODULE_CHECK(space_add_dependency(&join_top, &join_right));
    conjunct = module_atom(&scratch, "(, (dep-left $x) (dep-right $x))");
    patterns[0] = conjunct->expr.elems[1];
    patterns[1] = conjunct->expr.elems[2];
    space_query_conjunction(&join_top, &scratch, patterns, 2u, NULL,
                             &conjunction);
    MODULE_CHECK(conjunction.len == 4u);
    binding_set_free(&conjunction);
    MODULE_CHECK(space_remove(&join_right,
                              module_atom(&scratch, "(dep-right shared)")));
    MODULE_CHECK(space_remove(&join_right,
                              module_atom(&scratch, "(dep-right shared)")));
    space_add(&join_right, module_atom(&scratch, "(dep-right other)"));
    space_query_conjunction(&join_top, &scratch, patterns, 2u, NULL,
                             &conjunction);
    MODULE_CHECK(conjunction.len == 0u);
    binding_set_free(&conjunction);
    space_free(&join_top);
    space_free(&join_left);
    space_free(&join_right);

    /* Freeing a dependency first ends its link and advances the importer. */
    SpaceReadToken before_free = space_read_token(&top);
    uint64_t global_before_free = space_global_mutation_epoch();
    space_free(&extra);
    MODULE_CHECK(space_dependency_count(&top) == 2u);
    MODULE_CHECK(!space_read_token_prefix_intact(before_free));
    MODULE_CHECK(space_global_mutation_epoch() != global_before_free);
    MODULE_CHECK(module_equation_answers(&top, &scratch, "(dep-f)",
                                         "top lib a d"));
    /* Freeing the importer first leaves the modules without importers. */
    space_free(&top);
    space_add(&a_mod, module_atom(&scratch, "(dep-fact a2)"));
    space_free(&a_mod);
    space_free(&d_mod);

    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    return true;
}

/* Graded execution views compose the same physical module occurrences as
 * ordinary equations. Opaque composed matching keeps its original read. */
static bool graded_module_cursor_contract(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Space top, module;
    arena_init(&persistent);
    arena_set_runtime_kind(&persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    space_init_with_universe(&top, &universe);
    space_init_with_universe(&module, &universe);
    Atom *row = module_atom(&scratch, "(=w (imported-grade) 2 3)");
    space_add(&top, row);
    space_add(&module, row);
    space_add(&top, module_atom(&scratch, "(graded-fact 2)"));
    space_add(&module, module_atom(&scratch, "(graded-fact 2)"));
    MODULE_CHECK(space_add_dependency(&top, &module));
    MODULE_CHECK(space_has_graded_equations(&top));
    SymbolId head = symbol_intern_cstr(g_symbols, "imported-grade");
    MODULE_CHECK(space_equations_may_match_known_head_view(&top, head));
    SpaceEquationCursor cursor;
    SpaceEquationOccurrenceId own, imported;
    SpaceEquationOccurrence resolved;
    MODULE_CHECK(space_equation_cursor_init_view(&top, head, true, &cursor));
    MODULE_CHECK(space_equation_cursor_next(&cursor, &own) == SPACE_EQUATION_CURSOR_ITEM);
    MODULE_CHECK(space_equation_cursor_next(&cursor, &imported) == SPACE_EQUATION_CURSOR_ITEM);
    MODULE_CHECK(own.read.space == &top && imported.read.space == &module);
    MODULE_CHECK(space_equation_occurrence_resolve_view(own, true, &resolved));
    MODULE_CHECK(atom_eq(resolved.equation, row));
    MODULE_CHECK(space_equation_occurrence_resolve_view(imported, true, &resolved));
    MODULE_CHECK(atom_eq(resolved.equation, row));
    MODULE_CHECK(space_equation_cursor_next(&cursor, &own) == SPACE_EQUATION_CURSOR_END);
    MODULE_CHECK(space_remove(&top, row));
    MODULE_CHECK(space_has_graded_equations(&top));
    MODULE_CHECK(space_remove(&module, row));
    MODULE_CHECK(!space_has_graded_equations(&top));
    space_add(&module, row);
    MODULE_CHECK(space_has_graded_equations(&top));

    SpaceReadView reads;
    MODULE_CHECK(space_read_view_capture(&top, &reads));
    MODULE_CHECK(!space_read_view_has_native_occurrences(&reads));
    Atom *pattern = module_atom(&scratch, "(graded-fact $x)");
    SpaceQueryCursor *query = space_query_cursor_new(&top, &scratch, pattern, NULL);
    MODULE_CHECK(query && !space_query_cursor_incremental(query));
    unsigned rows = 0u;
    SpaceQueryCursorStep step;
    do {
        Bindings bindings;
        bindings_init(&bindings);
        step = space_query_cursor_step(query, &bindings);
        if (step == SPACE_QUERY_CURSOR_ROW) {
            Atom *answer = bindings_apply(&bindings, &scratch, pattern);
            MODULE_CHECK(atom_eq(answer, module_atom(&scratch, "(graded-fact 2)")));
            rows++;
        }
        bindings_free(&bindings);
    } while (step == SPACE_QUERY_CURSOR_ROW || step == SPACE_QUERY_CURSOR_PROGRESS);
    MODULE_CHECK(step == SPACE_QUERY_CURSOR_END && rows == 2u);
    space_query_cursor_free(query);
    query = space_query_cursor_new(&top, &scratch,
        module_atom(&scratch, "(absent-import $x)"), NULL);
    MODULE_CHECK(query != NULL);
    space_add(&module, module_atom(&scratch, "(absent-import 8)"));
    MODULE_CHECK(!space_read_view_is_current(&reads));
    Bindings bindings;
    bindings_init(&bindings);
    MODULE_CHECK(space_query_cursor_step_with_budget(query, 0u, &bindings) ==
                 SPACE_QUERY_CURSOR_PROGRESS);
    MODULE_CHECK(space_query_cursor_step(query, &bindings) == SPACE_QUERY_CURSOR_INVALIDATED);
    MODULE_CHECK(space_query_cursor_step(query, &bindings) == SPACE_QUERY_CURSOR_INVALIDATED);
    bindings_free(&bindings);
    space_query_cursor_free(query);
    space_read_view_release(&reads);
    space_free(&top);
    space_free(&module);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    return true;
}

/* A priority space and a queue under an overlay: the overlay reads its
 * base's atoms and its own (a bag), and peeks and pops in the kind's order;
 * a pop or a removal through it changes its view alone, and the base stays
 * as it was. */
static bool ordered_overlay_contract(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    arena_init(&persistent);
    arena_set_runtime_kind(&persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);

    Space base, overlay;
    space_init_with_universe(&base, &universe);
    base.kind = SPACE_KIND_PRIORITY;
    space_set_strict(&base, true);
    MODULE_CHECK(space_match_backend_try_set(&base, SPACE_ENGINE_NATIVE));
    space_add(&base, module_atom(&scratch, "(5 e)"));
    space_add(&base, module_atom(&scratch, "(2 b)"));
    space_add(&base, module_atom(&scratch, "(9 i)"));
    space_init_overlay(&overlay, &base);
    space_add(&overlay, module_atom(&scratch, "(1 z)"));
    space_add(&overlay, module_atom(&scratch, "(7 g)"));
    Atom *least = space_peek(&overlay);
    MODULE_CHECK(least && atom_eq(least, module_atom(&scratch, "(1 z)")));
    MODULE_CHECK(module_match_bag(&overlay, &scratch, "($k $v)",
                                      "(1 z) (2 b) (5 e) (7 g) (9 i)"));
    MODULE_CHECK(module_match_bag(&overlay, &scratch, "(7 $v)", "(7 g)"));
    MODULE_CHECK(module_match_bag(&overlay, &scratch, "(2 $v)", "(2 b)"));
    Atom *popped = NULL;
    MODULE_CHECK(space_pop(&overlay, &popped) && popped &&
                 atom_eq(popped, module_atom(&scratch, "(1 z)")));
    MODULE_CHECK(space_pop(&overlay, &popped) && popped &&
                 atom_eq(popped, module_atom(&scratch, "(2 b)")));
    MODULE_CHECK(module_match_bag(&overlay, &scratch, "($k $v)",
                                      "(5 e) (7 g) (9 i)"));
    MODULE_CHECK(space_remove(&overlay, module_atom(&scratch, "(9 i)")));
    MODULE_CHECK(!space_remove(&overlay, module_atom(&scratch, "(9 i)")));
    space_add(&overlay, module_atom(&scratch, "(3 c)"));
    MODULE_CHECK(module_match_bag(&overlay, &scratch, "($k $v)",
                                      "(3 c) (5 e) (7 g)"));
    least = space_peek(&overlay);
    MODULE_CHECK(least && atom_eq(least, module_atom(&scratch, "(3 c)")));
    /* The base is as it was. */
    MODULE_CHECK(space_length64(&base) == 3u);
    MODULE_CHECK(module_match_bag(&base, &scratch, "($k $v)",
                                      "(2 b) (5 e) (9 i)"));
    space_free(&overlay);
    space_free(&base);

    Space queue, queue_overlay;
    space_init_with_universe(&queue, &universe);
    queue.kind = SPACE_KIND_QUEUE;
    space_set_strict(&queue, true);
    MODULE_CHECK(space_match_backend_try_set(&queue, SPACE_ENGINE_NATIVE));
    space_add(&queue, module_atom(&scratch, "(job a)"));
    space_add(&queue, module_atom(&scratch, "(job b)"));
    space_init_overlay(&queue_overlay, &queue);
    space_add(&queue_overlay, module_atom(&scratch, "(job c)"));
    Atom *front = space_peek(&queue_overlay);
    MODULE_CHECK(front && atom_eq(front, module_atom(&scratch, "(job a)")));
    MODULE_CHECK(space_pop(&queue_overlay, &popped) && popped &&
                 atom_eq(popped, module_atom(&scratch, "(job a)")));
    MODULE_CHECK(module_match_bag(&queue_overlay, &scratch, "(job $j)",
                                      "(job b) (job c)"));
    MODULE_CHECK(space_length64(&queue) == 2u);
    MODULE_CHECK(module_match_bag(&queue, &scratch, "(job $j)",
                                      "(job a) (job b)"));
    space_free(&queue_overlay);
    space_free(&queue);

    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    return true;
}

/* Reimport is a no-op even if the loaded module subsequently acquires a
 * new dependency. HE records the first import's flattened dependency list. */
static bool he_repeated_import_contract(void) {
    Arena persistent;
    Arena scratch;
    TermUniverse universe;
    Registry registry;
    Space top;
    Space later;
    CettaLibraryContext *ctx = calloc(1u, sizeof(*ctx));
    if (!ctx)
        return false;
    arena_init(&persistent);
    arena_set_runtime_kind(&persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    registry_init(&registry);
    space_init_with_universe(&top, &universe);
    space_init_with_universe(&later, &universe);
    registry_bind_id(&registry, g_builtin_syms.self,
                     atom_space(&persistent, &top));
    cetta_library_context_init_for_language_profile(
        ctx, CETTA_LANGUAGE_HE, cetta_profile_he_compat());
    cetta_library_context_set_script_path(
        ctx, "tests/he/module_import_v1/main.metta");
    cetta_library_set_top_module_space(ctx, &top);
    cetta_library_set_top_module_registry(ctx, &registry);
    uint64_t top_identity = space_instance_id(&top);
    Space *resolved_space = NULL;
    Registry *resolved_registry = NULL;
    bool context_ok = cetta_library_module_context(
        ctx, top_identity, &resolved_space, &resolved_registry) &&
        resolved_space == &top && resolved_registry == &registry;
    context_ok = context_ok && !cetta_library_module_context(
        ctx, UINT64_MAX, &resolved_space, &resolved_registry) &&
        !resolved_space && !resolved_registry;
    Atom *error = NULL;
    Space *module = NULL;
    bool ok = context_ok && cetta_library_import_module(
        ctx, "mi_dmod", &top, false, &scratch, &persistent, &registry,
        1000, NULL, &error);
    /* Rollback bookkeeping is allocated before module code can expose its
     * space. Retiring failed handles must not allocate after that point. */
    ok = ok && ctx->retired_module_cap >=
        ctx->retired_module_len + ctx->loaded_module_len;
    if (ok && space_dependency_count(&top) == 1u) {
        module = space_dependency_at(&top, 0u);
        ok = cetta_library_module_context(ctx, space_instance_id(module),
                                          &resolved_space, &resolved_registry) &&
            resolved_space == module && resolved_registry &&
            registry_lookup_id(resolved_registry, g_builtin_syms.self);
        space_add(&later, module_atom(&scratch, "(reimport-fact later)"));
        ok = ok && space_add_dependency(module, &later);
    } else {
        ok = false;
    }
    if (ok) {
        SpaceReadToken before = space_read_token(&top);
        uint64_t global_before = space_global_mutation_epoch();
        ok = cetta_library_import_module(
            ctx, "mi_dmod", &top, false, &scratch, &persistent, &registry,
            1000, NULL, &error) &&
            space_dependency_count(&top) == 1u &&
            space_dependency_at(&top, 0u) == module &&
            space_read_token_is_current(before) &&
            space_global_mutation_epoch() == global_before &&
            module_match_answers(&top, &scratch, "(reimport-fact $x)", "");
    }
    for (uint32_t attempt = 0u; ok && attempt < 12u; attempt++) {
        /* Each failed compatibility import retries its initializer, including
           two attempts inside one host request. Both abandoned spaces stay
           retired until the context ends, so exposed identities remain valid. */
        CettaHEModuleRunScope request = {0};
        cetta_library_he_run_begin(ctx, &request);
        uint32_t retired = ctx->retired_module_len;
        uint32_t loaded = ctx->loaded_module_len;
        error = NULL;
        ok = !cetta_library_import_module(
            ctx, "mi_badparse", &top, false, &scratch, &persistent,
            &registry, 1000, NULL, &error) && error &&
            ctx->loaded_module_len == loaded &&
            ctx->retired_module_len == retired + 1u &&
            ctx->retired_module_cap >=
                ctx->retired_module_len + ctx->loaded_module_len &&
            space_dependency_count(&top) == 1u;
        if (ok) {
            Space *failed = ctx->retired_modules[retired].space;
            ok = failed && ctx->retired_modules[retired].module_name &&
                space_length64(failed) == 0u &&
                space_dependency_count(failed) == 0u &&
                cetta_library_module_context(ctx, space_instance_id(failed),
                                             &resolved_space, &resolved_registry) &&
                resolved_space == failed && resolved_registry;
        }
        if (ok) {
            error = NULL;
            ok = !cetta_library_import_module(
                ctx, "mi_badparse", &top, false, &scratch, &persistent,
                &registry, 1000, NULL, &error) && error &&
                ctx->retired_module_len == retired + 2u &&
                ctx->loaded_module_len == loaded &&
                ctx->retired_module_cap >=
                    ctx->retired_module_len + ctx->loaded_module_len &&
                space_dependency_count(&top) == 1u;
            if (ok) {
                Space *first = ctx->retired_modules[retired].space;
                Space *second = ctx->retired_modules[retired + 1u].space;
                ok = second && first != second &&
                    space_instance_id(first) != space_instance_id(second) &&
                    space_length64(second) == 0u &&
                    space_dependency_count(second) == 0u &&
                    cetta_library_module_context(ctx, space_instance_id(first),
                                                 &resolved_space, &resolved_registry) &&
                    resolved_space == first && resolved_registry &&
                    cetta_library_module_context(ctx, space_instance_id(second),
                                                 &resolved_space, &resolved_registry) &&
                    resolved_space == second && resolved_registry;
            }
        }
        cetta_library_he_run_end(&request);
    }
    uint64_t module_identity = module ? space_instance_id(module) : 0u;
    cetta_library_context_free(ctx);
    ok = ok && !cetta_library_module_context(
        ctx, top_identity, &resolved_space, &resolved_registry) &&
        !resolved_space && !resolved_registry &&
        !cetta_library_module_context(
            ctx, module_identity, &resolved_space, &resolved_registry) &&
        !resolved_space && !resolved_registry;
    free(ctx);
    registry_free(&registry);
    space_free(&top);
    space_free(&later);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    return ok;
}

static bool he_default_failed_import_is_remembered(void) {
    Arena persistent, scratch;
    TermUniverse universe;
    Registry registry;
    Space top;
    CettaLibraryContext *ctx = calloc(1u, sizeof(*ctx));
    if (!ctx)
        return false;
    arena_init(&persistent);
    arena_set_runtime_kind(&persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&scratch);
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &persistent);
    registry_init(&registry);
    space_init_with_universe(&top, &universe);
    registry_bind_id(&registry, g_builtin_syms.self,
                     atom_space(&persistent, &top));
    cetta_library_context_init_for_language_profile(
        ctx, CETTA_LANGUAGE_HE, cetta_profile_he_formal());
    cetta_library_context_set_script_path(ctx, "tests/he/module_import_v1/main.metta");
    cetta_library_set_top_module_space(ctx, &top);
    cetta_library_set_top_module_registry(ctx, &registry);
    Atom *error = NULL;
    bool ok = !cetta_library_import_module(
        ctx, "mi_badparse", &top, false, &scratch, &persistent,
        &registry, 1000, NULL, &error) && error &&
        ctx->retired_module_len == 1u && ctx->loaded_module_len == 0u &&
        space_dependency_count(&top) == 0u;
    for (unsigned attempt = 0u; ok && attempt < 12u; attempt++) {
        CettaHEModuleRunScope request = {0};
        cetta_library_he_run_begin(ctx, &request);
        SpaceReadToken before = space_read_token(&top);
        error = NULL;
        ok = !cetta_library_import_module(
            ctx, "mi_badparse", &top, false, &scratch, &persistent,
            &registry, 1000, NULL, &error) && error &&
            ctx->retired_module_len == 1u && ctx->loaded_module_len == 0u &&
            space_dependency_count(&top) == 0u && space_read_token_is_current(before);
        cetta_library_he_run_end(&request);
    }
    cetta_library_context_free(ctx);
    free(ctx);
    registry_free(&registry);
    space_free(&top);
    term_universe_free(&universe);
    arena_free(&scratch);
    arena_free(&persistent);
    return ok;
}

/* Keep an open outcome while entering each public evaluator boundary. A
 * nested invocation must not reset its caller's variant bank, and disabling
 * further factoring must not invalidate an already factored outcome. */
static bool execution_owner_nesting_contract(void) {
    CettaLibraryContext *context = calloc(1u, sizeof(*context));
    if (!context)
        return false;
    cetta_eval_session_init(&context->session, CETTA_LANGUAGE_HE,
                            cetta_profile_he_extended());
    CettaEvalOptionEntry *sharing = &context->session.options.entries[0];
    strcpy(sharing->key, "outcome-variant-sharing");
    sharing->kind = CETTA_EVAL_OPTION_VALUE_INT;
    sharing->int_value = 1;
    context->session.options.entry_len = 1u;
    eval_set_library_context(context);

    Arena caller, source, receiver;
    arena_init_detached(&caller);
    arena_init_detached(&source);
    arena_init_detached(&receiver);
    Space space;
    space_init(&space);
    Registry registry;
    registry_init(&registry);
    Bindings empty;
    bindings_init(&empty);
    OutcomeSet suspended;
    outcome_set_init(&suspended);
    Atom *expected = module_atom(&caller, "(Held $x (Payload $x))");
    outcome_set_add(&suspended, expected, &empty);
    bool ok = suspended.len == 1u &&
        variant_instance_present(&suspended.items[0].variant);

    for (unsigned entry = 0u; ok && entry < 3u; entry++) {
        ArenaMark source_start = arena_mark(&source);
        Atom *input = module_atom(&source, "(Nested $y)");
        ResultSet results;
        result_set_init(&results);
        Atom *prefix = atom_symbol(&caller, "ExistingAnswer");
        result_set_add(&results, prefix);
        if (entry == 0u)
            eval_top(&space, &receiver, input, &results);
        else if (entry == 1u)
            eval_top_one_step(&space, &receiver, input, &results);
        else
            eval_top_with_registry(&space, &receiver, &caller,
                                    &registry, input, &results);
        ok = results.len == 2u && results.items[0] == prefix &&
            atom_graph_is_closed_for_arena(&receiver, results.items[1]);
        arena_reset(&source, source_start);
        if (ok) {
            char *text = atom_to_string(&receiver, results.items[1]);
            ok = text && strcmp(text, "(Nested $y)") == 0;
        }
        result_set_free(&results);
        if (ok) {
            Outcome *held = &suspended.items[0];
            Atom *restored = variant_instance_materialize(
                &receiver, held->atom, &held->variant);
            ok = restored && atom_eq(restored, expected);
        }
    }

    sharing->int_value = 0;
    OutcomeSet unfactored;
    outcome_set_init(&unfactored);
    outcome_set_add(&unfactored, expected, &empty);
    ok = ok && unfactored.len == 1u &&
        !variant_instance_present(&unfactored.items[0].variant);
    if (ok) {
        Outcome *held = &suspended.items[0];
        Atom *restored = variant_instance_materialize(
            &receiver, held->atom, &held->variant);
        ok = restored && atom_eq(restored, expected);
    }
    outcome_set_free(&unfactored);
    outcome_set_free(&suspended);
    bindings_free(&empty);
    eval_release_temporary_spaces();
    registry_free(&registry);
    space_free(&space);
    arena_free(&source);
    arena_free(&receiver);
    arena_free(&caller);
    eval_set_library_context(NULL);
    free(context);
    return ok;
}

static unsigned byte_payload_released;
static const char *byte_payload_kind = "test.immutable-byte-payload";

static void byte_payload_release(void *payload) {
    byte_payload_released++;
    free(payload);
}

/* A capture is an owned input plus a checked span. Its syntax is just test
 * data: neither matching nor publication needs a regex or tensor backend. */
static const unsigned char *byte_view_read(CettaLibraryContext *context,
                                          Atom *view, size_t size) {
    uint64_t id;
    if (!view || view->kind != ATOM_EXPR || view->expr.len != 4u ||
        !cetta_native_handle_arg(view->expr.elems[1], byte_payload_kind, &id))
        return NULL;
    Atom *offset = view->expr.elems[2], *length = view->expr.elems[3];
    if (offset->kind != ATOM_GROUNDED || offset->ground.gkind != GV_INT ||
        length->kind != ATOM_GROUNDED || length->ground.gkind != GV_INT ||
        offset->ground.ival < 0 || length->ground.ival < 0 ||
        (uint64_t)offset->ground.ival > size ||
        (uint64_t)length->ground.ival > size - (uint64_t)offset->ground.ival)
        return NULL;
    const unsigned char *bytes = cetta_native_handle_get(context, byte_payload_kind, id);
    return bytes ? bytes + offset->ground.ival : NULL;
}

static bool match_owned_byte_view_contract(void) {
    const size_t size = 65536u;
    const unsigned char expected[] = {'a', 0, 'b', 'c', 'd'};
    for (unsigned language = 0u; language < 2u; language++) {
        CettaLibraryContext *context = calloc(1u, sizeof(*context));
        if (!context)
            return false;
        cetta_eval_session_init(&context->session,
            language ? CETTA_LANGUAGE_PETTA : CETTA_LANGUAGE_HE,
            language ? cetta_profile_petta_extended() : cetta_profile_he_extended());
        context->native_handle_next_id = 1u;
        eval_set_library_context(context);
        Arena source, receiver, sibling;
        arena_init_detached(&source);
        arena_init_detached(&receiver);
        arena_init_detached(&sibling);
        ArenaMark source_start = arena_mark(&source);
        ArenaMark receiver_start = arena_mark(&receiver);
        ArenaMark sibling_start = arena_mark(&sibling);
        bool ok = true;
        /* A fixed live frontier must not retain abandoned payloads across
         * successive queries. Different offsets alias one large buffer. */
        for (unsigned iteration = 0u; ok && iteration < 32u; iteration++) {
            Space space;
            TermUniverse stored;
            term_universe_init(&stored);
            term_universe_set_persistent_arena(&stored, &source);
            space_init_with_universe(&space, &stored);
            unsigned char *bytes = malloc(size);
            if (!bytes)
                abort();
            memset(bytes, 'x', size);
            memcpy(bytes + 17u, expected, sizeof(expected));
            uint64_t id;
            if (!cetta_native_handle_alloc(context, byte_payload_kind, bytes,
                                           byte_payload_release, &id))
                abort();
            Atom *handle = cetta_native_handle_owned_atom(
                context, &source, byte_payload_kind, id);
            Atom *view = atom_expr(&source, (Atom *[]){
                atom_symbol(&source, "ByteSpan"), handle,
                atom_int(&source, 17), atom_int(&source, sizeof(expected))}, 4u);
            Atom *shifted = atom_expr(&source, (Atom *[]){
                view->expr.elems[0], handle, atom_int(&source, 18),
                view->expr.elems[3]}, 4u);
            Atom *tag = atom_symbol(&source, "capture-view");
            Atom *key = atom_symbol(&source, "input");
            Atom *fact = atom_expr(&source, (Atom *[]){tag, key, view, view}, 4u);
            space_add(&space, fact);
            space_add(&space, fact);
            space_add(&space, atom_expr(&source,
                (Atom *[]){tag, key, view, shifted}, 4u));
            space_add(&space, module_atom(&source, "(request input)"));
            Atom *query = module_atom(&source,
                "(match &self (request $key) "
                "(match &self (capture-view $key $v $v) (Pair $v $v)))");
            ResultSet results;
            result_set_init(&results);
            unsigned before_release = byte_payload_released;
            eval_top(&space, &receiver, query, &results);
            ok = results.len == 2u;
            if (!ok)
                fprintf(stderr, "byte-view answers: %" PRIu64 "\n", results.len);
            Atom *saved = ok ? atom_deep_copy(&sibling, results.items[0]) : NULL;
            space_free(&space);
            term_universe_free(&stored);
            arena_reset(&source, source_start);
            ok = ok && byte_payload_released == before_release;
            for (CettaCount i = 0u; ok && i < results.len; i++) {
                Atom *pair = results.items[i];
                ok = pair->kind == ATOM_EXPR && pair->expr.len == 3u;
                for (unsigned side = 1u; ok && side <= 2u; side++) {
                    const unsigned char *span = byte_view_read(
                        context, pair->expr.elems[side], size);
                    ok = span == bytes + 17u &&
                        memcmp(span, expected, sizeof(expected)) == 0;
                    if (!ok) {
                        fprintf(stderr, "byte-view result %" PRIu64 " side %u: ", i, side);
                        atom_print(pair->expr.elems[side], stderr);
                        fputc('\n', stderr);
                    }
                }
            }
            result_set_free(&results);
            arena_reset(&receiver, receiver_start);
            ok = ok && byte_payload_released == before_release;
            if (ok) {
                const unsigned char *span = byte_view_read(
                    context, saved->expr.elems[1], size);
                ok = span == bytes + 17u &&
                    memcmp(span, expected, sizeof(expected)) == 0;
            }
            arena_reset(&sibling, sibling_start);
            if (ok && byte_payload_released == before_release)
                fprintf(stderr, "byte-view retained after all three arenas reset\n");
            ok = ok && byte_payload_released == before_release + 1u &&
                !cetta_native_handle_get(context, byte_payload_kind, id);
            if (!ok)
                fprintf(stderr, "byte-view failure: language %u iteration %u releases %u -> %u\n",
                        language, iteration, before_release, byte_payload_released);
        }
        eval_release_temporary_spaces();
        arena_free(&source);
        arena_free(&receiver);
        arena_free(&sibling);
        cetta_native_handle_cleanup_all(context);
        cetta_library_context_free(context);
        eval_set_library_context(NULL);
        free(context);
        if (!ok)
            return false;
    }
    return true;
}

/* Relocating a completed producer must move every outcome field through one
 * graph session. Repeated pointers remain aliases, equal separate values stay
 * separate, and a captured byte owner survives destruction of the source. */
static bool completed_outcome_relocation_contract(void) {
    const size_t size = 65536u;
    for (unsigned language = 0u; language < 2u; language++) {
        CettaLibraryContext *context = calloc(1u, sizeof(*context));
        if (!context)
            return false;
        cetta_eval_session_init(&context->session,
            language ? CETTA_LANGUAGE_PETTA : CETTA_LANGUAGE_HE,
            language ? cetta_profile_petta_extended() : cetta_profile_he_extended());
        context->native_handle_next_id = 1u;
        eval_set_library_context(context);
        Arena source, receiver;
        arena_init_detached(&source);
        arena_init_detached(&receiver);
        unsigned char *bytes = malloc(size);
        if (!bytes)
            abort();
        memset(bytes, 'r', size);
        bytes[17] = 0;
        uint64_t id;
        if (!cetta_native_handle_alloc(context, byte_payload_kind, bytes,
                                      byte_payload_release, &id))
            abort();
        Atom *handle = cetta_native_handle_owned_atom(
            context, &source, byte_payload_kind, id);
        Atom *parts[] = {atom_symbol(&source, "ByteSpan"), handle,
                        atom_int(&source, 17), atom_int(&source, 5)};
        Atom *shared = atom_expr(&source, parts, 4u);
        Atom *equal = atom_expr(&source, parts, 4u);
        Atom *value = atom_expr(&source, (Atom *[]){
            atom_symbol(&source, "Held"), shared, shared, equal}, 4u);
        Atom *variable = module_atom(&source, "$held");
        VarId variable_id = variable->var_id;
        Bindings env;
        bindings_init(&env);
        bool ok = shared != equal && atom_eq(shared, equal) &&
            bindings_add_var(&env, variable, shared);
        OutcomeSet original, relocated;
        outcome_set_init(&original);
        outcome_set_init(&relocated);
        outcome_set_add(&original, value, &env);
        outcome_set_add(&original, value, &env);
        for (CettaCount i = 0u; i < original.len; i++) {
            original.items[i].materialized_atom = value;
            original.items[i].delayed = equal;
        }
        unsigned before_release = byte_payload_released;
        AtomDeepCopySession *copy = atom_deep_copy_session_new(&receiver);
        ok = ok && copy && outcome_set_relocate_clone(
            &relocated, &original, &receiver, copy);
        atom_deep_copy_session_free(copy);
        outcome_set_free(&original);
        bindings_free(&env);
        arena_free(&source);
        ok = ok && relocated.len == 2u &&
            byte_payload_released == before_release;
        for (CettaCount i = 0u; ok && i < relocated.len; i++) {
            Outcome *outcome = &relocated.items[i];
            Atom *saved = outcome->atom;
            ok = saved && saved->kind == ATOM_EXPR && saved->expr.len == 4u &&
                saved == outcome->materialized_atom &&
                saved == relocated.items[0].atom;
            if (!ok)
                break;
            BindingValue bound = bindings_lookup_value_id(&outcome->env, variable_id);
            ok = saved->expr.elems[1] == saved->expr.elems[2] &&
                saved->expr.elems[1] != saved->expr.elems[3] &&
                atom_eq(saved->expr.elems[1], saved->expr.elems[3]) &&
                outcome->delayed == saved->expr.elems[3] &&
                bound.skeleton == saved->expr.elems[1] &&
                byte_view_read(context, saved->expr.elems[1], size) == bytes + 17u;
        }
        outcome_set_free(&relocated);
        arena_free(&receiver);
        ok = ok && byte_payload_released == before_release + 1u;
        cetta_native_handle_cleanup_all(context);
        cetta_library_context_free(context);
        eval_set_library_context(NULL);
        free(context);
        if (!ok)
            return false;
    }
    return true;
}

typedef struct {
    unsigned holds;
    bool armed;
    bool entered;
    bool ok;
    Space *space;
} ReentrantHold;

static void reentrant_hold_retain(void *owner) {
    ReentrantHold *hold = owner;
    hold->holds++;
    if (!hold->armed || hold->entered)
        return;
    hold->entered = true;
    Arena scratch;
    arena_init_detached(&scratch);
    Bindings empty;
    bindings_init(&empty);
    OutcomeSet suspended;
    outcome_set_init(&suspended);
    Atom *original = module_atom(&scratch, "(CallbackHeld $x $x)");
    outcome_set_add(&suspended, original, &empty);
    hold->ok = suspended.len == 1u &&
        variant_instance_present(&suspended.items[0].variant);
    ResultSet child;
    result_set_init(&child);
    eval_top(hold->space, &scratch, atom_int(&scratch, 7), &child);
    /* Import and Python callbacks perform this cleanup after nested entry. */
    eval_release_temporary_spaces();
    hold->ok = hold->ok && child.len == 1u &&
        atom_eq(child.items[0], atom_int(&scratch, 7));
    if (hold->ok) {
        Outcome *pending = &suspended.items[0];
        Atom *restored = variant_instance_materialize(
            &scratch, pending->atom, &pending->variant);
        hold->ok = restored && atom_eq(restored, original);
    }
    result_set_free(&child);
    outcome_set_free(&suspended);
    bindings_free(&empty);
    arena_free(&scratch);
}

static void reentrant_hold_release(void *owner) {
    ReentrantHold *hold = owner;
    if (hold->holds == 0u)
        abort();
    hold->holds--;
}

static bool execution_owner_callback_contract(void) {
    CettaLibraryContext *context = calloc(1u, sizeof(*context));
    if (!context)
        return false;
    cetta_eval_session_init(&context->session, CETTA_LANGUAGE_HE,
                            cetta_profile_he_extended());
    CettaEvalOptionEntry *sharing = &context->session.options.entries[0];
    strcpy(sharing->key, "outcome-variant-sharing");
    sharing->kind = CETTA_EVAL_OPTION_VALUE_INT;
    sharing->int_value = 1;
    context->session.options.entry_len = 1u;
    eval_set_library_context(context);
    Arena source, receiver;
    arena_init_detached(&source);
    arena_init_detached(&receiver);
    Space space;
    space_init(&space);
    ReentrantHold hold = {.space = &space};
    Atom *value = atom_native_handle_identifier(
        &source, 42, &hold, reentrant_hold_retain, reentrant_hold_release);
    hold.armed = true;
    ResultSet results;
    result_set_init(&results);
    eval_top(&space, &receiver, value, &results);
    bool ok = hold.entered && hold.ok && results.len == 1u &&
        atom_eq(results.items[0], value);
    result_set_free(&results);
    arena_free(&source);
    ok = ok && hold.holds > 0u;
    arena_free(&receiver);
    ok = ok && hold.holds == 0u;
    eval_release_temporary_spaces();
    space_free(&space);
    eval_set_library_context(NULL);
    free(context);
    return ok;
}

static bool registry_read_id_contract(void) {
    const struct { const char *source; const char *expected; } cases[] = {
        {"&reader-value", "7"},
        {"(reader-holder &reader-value)", "(reader-holder 7)"},
        {"(reader-holder (nested &reader-value))", "(reader-holder (nested 7))"},
        {"(reader-holder \"&reader-value\" $reader-value &unknown)",
         "(reader-holder \"&reader-value\" $reader-value &unknown)"},
    };
    for (unsigned wide = 0u; wide < 2u; wide++) {
        Arena persistent, scratch;
        arena_init(&persistent);
        arena_init(&scratch);
        TermUniverse universe;
        if (!term_universe_init_with_store_format(&universe, wide
                ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1
                : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1))
            abort();
        term_universe_set_persistent_arena(&universe, &persistent);
        Registry registry;
        registry_init(&registry);
        registry_bind(&registry, "&reader-value", atom_int(&scratch, 7));
        bool ok = true;
        for (size_t i = 0u; i < sizeof(cases) / sizeof(cases[0]); i++) {
            Atom *source = module_atom(&scratch, cases[i].source);
            Atom *expected = module_atom(&scratch, cases[i].expected);
            AtomId written = term_universe_store_atom_id(&universe, NULL, source);
            AtomId read = eval_read_registry_words_id(&registry, NULL, &universe,
                &scratch, &persistent, written);
            Atom *actual = term_universe_get_atom(&universe, read);
            ok = ok && actual && atom_alpha_eq(expected, actual);
        }
        /* A registered replacement is already a value. Reading the original
         * word beside it must not also read inside the replacement. */
        registry_bind(&registry, "&reader-value", atom_symbol(&scratch, "reader-word"));
        registry_bind(&registry, "reader-word", atom_int(&scratch, 9));
        Atom *source = module_atom(&scratch,
            "(reader-holder &reader-value reader-word)");
        Atom *expected = module_atom(&scratch, "(reader-holder reader-word 9)");
        AtomId written = term_universe_store_atom_id(&universe, NULL, source);
        AtomId read = eval_read_registry_words_id(&registry, NULL, &universe,
            &scratch, &persistent, written);
        Atom *actual = term_universe_get_atom(&universe, read);
        ok = ok && actual && atom_alpha_eq(expected, actual);
        registry_free(&registry);
        term_universe_free(&universe);
        arena_free(&scratch);
        arena_free(&persistent);
        if (!ok)
            return false;
    }
    return true;
}

/* Removal keeps the complement of a full canonical-matcher scan. The
 * reference does not inspect candidate coordinates or the removal mask. */
static void test_petta_removal_candidates(void) {
    static const char *patterns[] = {
        "(atom $x 7)", "(atom 2 7)", "(atom $same $same)",
        "(atom 2 7.0)", "(atom $x (nested 7))", "((key nested) 7)",
        "(atom \"seven\" $x)", "($a $b $c)", "(absent 123)",
        "(atom 1000 1001)", "(= (removal-definition $x) $rhs)",
        "(: removal-definition $type)"
    };
    static const char *extra[] = {
        "(atom 2 7)", "(atom 2 7)", "(atom $same $same)",
        "(atom 2 $free)", "$whole", "(atom 2 7.0)",
        "(atom 2 7 extra)", "(atom 2 (nested 7))", "((key nested) 7)",
        "(atom \"seven\" 7)", "(atom True 7)", "(other 2 7)",
        "(atom 1000 1001)", "(= (removal-definition $x) (value $x))",
        "(: removal-definition (-> Atom Atom))"
    };
    for (unsigned format = 0u; format < 2u; format++) {
        for (unsigned warm = 0u; warm < 2u; warm++) {
            for (size_t query = 0u; query < sizeof(patterns) / sizeof(*patterns); query++) {
                CettaLibraryContext *context = calloc(1u, sizeof(*context));
                assert(context);
                cetta_eval_session_init(&context->session, CETTA_LANGUAGE_PETTA,
                                        cetta_profile_petta_extended());
                eval_set_library_context(context);
                Arena persistent, scratch, receiver;
                arena_init(&persistent);
                arena_set_runtime_kind(&persistent, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
                arena_init(&scratch);
                arena_init(&receiver);
                TermUniverse universe;
                assert(term_universe_init_with_store_format(&universe, format
                    ? TERM_UNIVERSE_STORE_FORMAT_WIDE64_V1
                    : TERM_UNIVERSE_STORE_FORMAT_COMPACT32_V1));
                term_universe_set_persistent_arena(&universe, &persistent);
                Space space;
                space_init_with_universe(&space, &universe);
                Registry registry;
                registry_init(&registry);
                registry_bind_id(&registry, g_builtin_syms.self,
                                 atom_space(&persistent, &space));
                for (int index = 0; index < 32; index++) {
                    Atom *parts[] = {atom_symbol(&persistent, "atom"),
                        atom_int(&persistent, index), atom_int(&persistent, index % 5)};
                    space_add(&space, atom_expr(&persistent, parts, 3u));
                }
                for (size_t index = 0u; index < sizeof(extra) / sizeof(*extra); index++)
                    space_add(&space, module_atom(&persistent, extra[index]));
                if (warm)
                    space_match_native_ensure_trie(&space);
                Atom *pattern = module_atom(&persistent, patterns[query]);
                /* Repeat after contraction, then after an append: a retired
                 * candidate index must never conceal a new matching atom. */
                for (unsigned phase = 0u; phase < 3u; phase++) {
                    if (phase == 2u)
                        space_add(&space, module_atom(&persistent, "(atom 2 7)"));
                    AtomId retained[64];
                    CettaCount count = 0u;
                    CettaCount original = space_length64(&space);
                    ArenaMark mark = arena_mark(&scratch);
                    for (CettaIndex index = 0u; index < original; index++) {
                        CETTA_FRAME_IDENTITY_SCOPE(identities);
                        CettaFrameIdentity epoch;
                        assert(cetta_frame_identity_scope_try(&identities, &epoch));
                        AtomId id = space_get_atom_id_at64(&space, index);
                        Bindings bindings;
                        bindings_init(&bindings);
                        bool matched = match_atoms_atom_id_epoch(
                            pattern, &universe, id, &bindings, &scratch, epoch);
                        bindings_free(&bindings);
                        arena_reset(&scratch, mark);
                        if (!matched)
                            retained[count++] = id;
                    }
                    Atom *call_parts[] = {atom_symbol(&persistent, "remove-atom"),
                        atom_space(&persistent, &space), pattern};
                    ResultSet results;
                    result_set_init(&results);
                    eval_top_with_registry(&space, &receiver, &persistent, &registry,
                        atom_expr(&persistent, call_parts, 3u), &results);
                    assert(results.len == 1u);
                    assert(space_length64(&space) == count);
                    for (CettaIndex index = 0u; index < count; index++)
                        assert(space_get_atom_id_at64(&space, index) == retained[index]);
                    result_set_free(&results);
                }
                eval_release_temporary_spaces();
                registry_free(&registry);
                space_free(&space);
                term_universe_free(&universe);
                arena_free(&receiver);
                arena_free(&scratch);
                arena_free(&persistent);
                cetta_library_context_free(context);
                eval_set_library_context(NULL);
                free(context);
            }
        }
    }
}

int main(void) {
    int rc = 1;
    Arena arena;
    Arena eval_arena;
    TermUniverse universe;
    Space space;
    SymbolTable symbols;
    VarInternTable var_intern;
    ResultSet rs;
    Atom *expr = NULL;
    size_t pos = 0;

    arena_init(&arena);
    arena_set_runtime_kind(&arena, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_init(&eval_arena);
    arena_set_runtime_kind(&eval_arena, CETTA_ARENA_RUNTIME_KIND_EVAL);
    term_universe_init(&universe);
    space_init_with_universe(&space, &universe);
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    var_intern_init(&var_intern);
    g_symbols = &symbols;
    g_var_intern = &var_intern;
    eval_set_library_context(NULL);

    test_petta_removal_candidates();
    if (!registry_read_id_contract()) {
        fprintf(stderr, "stored registry reader contract failure\n");
        goto cleanup;
    }
    if (!grounded_profile_contract()) {
        fprintf(stderr, "grounded operator profile contract failure\n");
        goto cleanup;
    }
    if (!he_grounded_type_session_contract(&space, &arena)) {
        fprintf(stderr, "HE grounded type session contract failure\n");
        goto cleanup;
    }
    if (!module_source_image_contract()) {
        fprintf(stderr, "retained module source image contract failure\n");
        goto cleanup;
    }
    if (!space_module_dependency_contract()) {
        fprintf(stderr, "space module dependency contract failure\n");
        goto cleanup;
    }
    if (!graded_module_cursor_contract()) {
        fprintf(stderr, "graded module cursor contract failure\n");
        goto cleanup;
    }
    if (!ordered_overlay_contract()) {
        fprintf(stderr, "ordered space overlay contract failure\n");
        goto cleanup;
    }
    if (!he_repeated_import_contract()) {
        fprintf(stderr, "HE repeated import contract failure\n");
        goto cleanup;
    }
    if (!he_default_failed_import_is_remembered()) {
        fprintf(stderr, "HE default failed import cache contract failure\n");
        goto cleanup;
    }
    if (!execution_owner_nesting_contract()) {
        fprintf(stderr, "nested execution ownership contract failure\n");
        goto cleanup;
    }
    if (!match_owned_byte_view_contract()) {
        fprintf(stderr, "owned byte-view publication contract failure\n");
        goto cleanup;
    }
    if (!completed_outcome_relocation_contract()) {
        fprintf(stderr, "completed outcome relocation contract failure\n");
        goto cleanup;
    }
    if (!execution_owner_callback_contract()) {
        fprintf(stderr, "reentrant execution cleanup contract failure\n");
        goto cleanup;
    }

    expr = parse_sexpr(&arena, "(once (superpose (1 2)))", &pos);
    if (!expr) {
        fprintf(stderr, "parse failure\n");
        goto cleanup;
    }

    result_set_init(&rs);
    eval_top(&space, &eval_arena, expr, &rs);
    if (rs.len != 2) {
        fprintf(stderr, "unexpected result count: %" PRIu64 "\n", rs.len);
        result_set_free(&rs);
        goto cleanup;
    }

    char *rendered = atom_to_string(&arena, rs.items[0]);
    char *rendered2 = atom_to_string(&arena, rs.items[1]);
    if (!rendered || !rendered2) {
        fprintf(stderr, "render failure\n");
        result_set_free(&rs);
        goto cleanup;
    }
    if (!((strcmp(rendered, "(once 1)") == 0 &&
           strcmp(rendered2, "(once 2)") == 0) ||
          (strcmp(rendered, "(once 2)") == 0 &&
           strcmp(rendered2, "(once 1)") == 0))) {
        fprintf(stderr, "unexpected fallback results: [%s, %s]\n",
                rendered, rendered2);
        result_set_free(&rs);
        goto cleanup;
    }

    printf("[%s, %s]", rendered, rendered2);
    result_set_free(&rs);
    rc = 0;

cleanup:
    g_var_intern = NULL;
    g_symbols = NULL;
    var_intern_free(&var_intern);
    symbol_table_free(&symbols);
    space_free(&space);
    term_universe_free(&universe);
    arena_free(&eval_arena);
    arena_free(&arena);
    return rc;
}
