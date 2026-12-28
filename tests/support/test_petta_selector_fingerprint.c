#include "../../src/petta_specializer.c"
#include "library.h"
#include <assert.h>

static unsigned checks;

static void check_route(Arena *arena, Atom *first, Atom *wanted,
                        size_t expected) {
    Space space;
    space_init(&space);
    PettaSpecializerContext context = {.space = &space};
    Atom *head = atom_symbol(arena, "selector-route");
    Atom *base = atom_symbol(arena, "selector-callee");
    Atom *values[3] = {
        petta_semantics_partial_value(arena, base, &first, 1u),
        petta_semantics_partial_value(arena, base, &wanted, 1u),
        petta_semantics_partial_value(arena, base, &wanted, 1u),
    };
    CettaExprIndex path[] = {1u};
    PettaSpecializationBinding selectors[3] = {0};
    PettaSpecializationRecord records[3] = {0};
    for (size_t index = 0u; index < 3u; index++) {
        selectors[index] = (PettaSpecializationBinding){
            .value = values[index], .path = path, .path_len = 1u,
            .positional = true,
        };
        selectors[index].fingerprint_known = petta_selector_fingerprint(
            values[index], &selectors[index].fingerprint);
        records[index] = (PettaSpecializationRecord){
            .space = &space, .space_instance = space_instance_id(&space),
            .source = atom_symbol_current_id(head), .selectors = &selectors[index],
            .selector_len = 1u,
        };
    }
    PettaSpecializationRecords saved = g_petta_specializations;
    g_petta_specializations = (PettaSpecializationRecords){records, 3u, 3u};
    Atom *call = atom_expr2(arena, head, values[2]);
    assert(petta_find_record_for_call(&context, atom_symbol_current_id(head), call) ==
           &records[expected]);
    /* A collided selector must not win; duplicate exact selectors retain
     * their original order, and an obsolete space identity is skipped. */
    records[expected].space_instance++;
    assert(petta_find_record_for_call(&context, atom_symbol_current_id(head), call) ==
           &records[expected + 1u]);
    assert(!petta_find_record_for_call(
        &context, atom_symbol_current_id(base), call));
    g_petta_specializations = saved;
    space_free(&space);
    checks += 3u;
}

static void compare(Atom *left, Atom *right) {
    uint64_t first, second;
    bool first_known = petta_selector_fingerprint(left, &first);
    bool second_known = petta_selector_fingerprint(right, &second);
    bool exact = atom_eq(left, right);
    if (exact && first_known && second_known)
        assert(first == second);
    PettaSpecializationBinding selector = {
        .value = right, .fingerprint_known = second_known,
        .fingerprint = second_known ? second : 0u,
    };
    PettaSelectorObservation observations[8];
    size_t count = 0u;
    bool possible = petta_selector_may_equal(&selector, left, observations, &count);
    assert(!exact || possible);
    assert((possible && atom_eq(left, right)) == exact);
    assert(petta_selector_may_equal(&selector, left, observations, &count) == possible);
    checks++;
}


static void check_artifact_catalog(Arena *arena) {
    Space space, other;
    space_init(&space);
    space_init(&other);
    assert(g_petta_specializations.len == 0u);
    PettaSpecializerContext context = {.space = &space, .persistent = arena};
    CettaExprIndex path[] = {1u};
    PettaSpecializationBinding binding = {.value = atom_symbol(arena, "artifact-value"),
        .path = path, .path_len = 1u, .positional = true};
    PettaSpecializationBindings selected = {&binding, 1u, 1u};
    Atom *source = atom_symbol(arena, "artifact-source");
    Atom *head[18], *equation[18];
    PettaSpecializerPatternNode *pattern[18];
    PettaPlanNode plan = {.role = PETTA_PLAN_VALUE};
    for (unsigned index = 0u; index < 18u; index++) {
        char value[48];
        snprintf(value, sizeof(value), "artifact-value-%u", index);
        binding.value = atom_symbol(arena, value);
        SymbolId name = petta_derived_name(
            &context, atom_symbol_current_id(source), &selected, false, 1u);
        head[index] = atom_symbol_id(arena, name);
        Atom *variable = atom_var_with_id(arena, "$value", fresh_var_id());
        equation[index] = atom_expr3(arena,
            atom_symbol_id(arena, g_builtin_syms.equals),
            atom_expr2(arena, head[index], variable), variable);
        pattern[index] = calloc(1u, sizeof(*pattern[index]));
        assert(pattern[index]);
        if (index == 17u) {
            assert(!petta_artifact_head_possible(
                atom_symbol_current_id(head[index])));
            assert(!petta_specializer_pattern_root(&space, equation[index]));
        }
        PettaSpecializationRecord *record = petta_create_record(&context, name);
        assert(record && !context.capacity);
        if (index == 17u)
            assert(g_petta_artifact_heads_attempted && g_petta_artifact_heads_complete);
        assert(petta_record_add(record, equation[index], pattern[index], NULL));
        assert(petta_record_add(record, equation[index], NULL, &plan));
        if (index >= 16u) {
            assert(petta_artifact_head_possible(
                atom_symbol_current_id(head[index])));
            assert(petta_specializer_pattern_root(&space, equation[index]) == pattern[index]);
            assert(petta_specializer_equation_plan(&space, equation[index]) == &plan);
        }
    }
    Atom *renamed = atom_var_with_id(arena, "$renamed", fresh_var_id());
    Atom *query = atom_expr3(arena, atom_symbol_id(arena, g_builtin_syms.equals),
        atom_expr2(arena, head[17], renamed), renamed);
    assert(petta_specializer_pattern_root(&space, query) == pattern[17]);
    assert(!petta_specializer_pattern_root(&other, query));
    petta_remove_record_at(17u);
    assert(!petta_artifact_head_possible(
        atom_symbol_current_id(head[17])));
    assert(!petta_specializer_pattern_root(&space, query));
    petta_remove_record_at(0u);
    assert(petta_specializer_pattern_root(&space, equation[16]) == pattern[16]);
    assert(!petta_artifact_head_possible(
        atom_symbol_current_id(head[0])));
    /* Incomplete construction must permit the authoritative traversal. */
    g_petta_artifact_heads_complete = false;
    assert(petta_artifact_head_possible(
        atom_symbol_current_id(head[0])));
    assert(!petta_specializer_pattern_root(&space, equation[0]));
    petta_specializer_reset_thread();
    assert(!g_petta_artifact_heads_attempted);
    space_free(&other);
    space_free(&space);
    checks += 20u;
}

static void check_publication_watch(Arena *arena) {
    Space spaces[3];
    space_init(&spaces[0]);
    space_init(&spaces[1]);
    space_init(&spaces[2]);
    PettaProgram *program = petta_program_new();
    PettaProgram *other = petta_program_new();
    assert(program && other);
    assert(g_petta_specializations.len == 0u);
    CettaExprIndex path[] = {1u};
    PettaSpecializationBinding binding = {.value = atom_symbol(arena, "watch-value"),
        .path = path, .path_len = 1u, .positional = true};
    PettaSpecializationBindings selected = {&binding, 1u, 1u};
    SymbolId source = atom_symbol_current_id(atom_symbol(arena, "watch-source"));
    for (unsigned i = 0u; i < 3u; i++) {
        PettaSpecializerContext context = {.space = &spaces[i == 2u], .persistent = arena,
            .program = i == 2u ? other : program};
        char value[48];
        snprintf(value, sizeof(value), "watch-value-%u", i);
        binding.value = atom_symbol(arena, value);
        SymbolId name = petta_derived_name(&context, source, &selected, false, 1u);
        Atom *head = atom_symbol_id(arena, name);
        Atom *equation = atom_expr3(arena,
            atom_symbol_id(arena, g_builtin_syms.equals), atom_expr(arena, &head, 1u),
            atom_int(arena, i));
        PettaSpecializationRecord *record = petta_create_record(&context, name);
        assert(record && petta_record_add(record, equation, NULL, NULL));
        space_add(context.space, equation);
        assert(petta_program_synchronize_space(context.program, context.space));
    }
    assert(petta_program_synchronize_space(program, &spaces[2]));
    PettaSpecializerPublicationWatch watch = {0};
    assert(petta_specializer_capture_publications(program, &watch) && watch.len == 2u);
    space_add(&spaces[0], atom_expr2(arena, atom_symbol(arena, "watch-data"), atom_int(arena, 1)));
    petta_specializer_finish_publications(&watch);
    assert(g_petta_specializations.len == 3u && !watch.reads && !watch.len);
    assert(petta_specializer_capture_publications(program, &watch));
    /* A different registered Space changes global callability while the
     * cached source Space stays unchanged. Another program is unaffected. */
    Atom *source_head = atom_symbol_id(arena, source);
    space_add(&spaces[2], atom_expr3(arena,
        atom_symbol_id(arena, g_builtin_syms.equals),
        atom_expr(arena, &source_head, 1u), atom_int(arena, 9)));
    petta_specializer_finish_publications(&watch);
    assert(g_petta_specializations.len == 1u &&
           g_petta_specializations.items[0].space == &spaces[1]);
    assert(space_length64(&spaces[0]) == 1u && space_length64(&spaces[1]) == 1u &&
           space_length64(&spaces[2]) == 1u);
    Atom **equations = NULL;
    size_t count = 0u;
    assert(petta_program_equation_snapshot(program, &spaces[0], &equations, &count));
    assert(count == 0u);
    free(equations);
    petta_specializer_finish_publications(&watch);
    assert(g_petta_specializations.len == 1u);
    petta_specializer_reset_thread();
    petta_program_free(program);
    petta_program_free(other);
    space_free(&spaces[0]);
    space_free(&spaces[1]);
    space_free(&spaces[2]);
    checks += 11u;
}

/* One name, one selection, for good; and from a call under the name back to
 * the source's. */
static void check_derived_names(Arena *arena) {
    PettaSpecializerContext context = {.persistent = arena};
    Atom *source = atom_symbol(arena, "named-source"), *value = atom_symbol(arena, "named-value");
    SymbolId id = atom_symbol_current_id(source);
    CettaExprIndex first[] = {1u}, second[] = {2u};
    PettaSpecializationBinding binding = {
        .value = value, .path = first, .path_len = 1u, .positional = true};
    PettaSpecializationBindings selected = {&binding, 1u, 1u};
    SymbolId name = petta_derived_name(&context, id, &selected, false, 2u);
    assert(name != SYMBOL_ID_NONE && symbol_names_derived_relation(name));
    assert(petta_derived_name(&context, id, &selected, false, 2u) == name);
    assert(!symbol_names_derived_relation(id));
    /* The same value at another position prints the same text. */
    binding.path = second;
    SymbolId other = petta_derived_name(&context, id, &selected, false, 2u);
    assert(other != SYMBOL_ID_NONE && other != name);
    assert(petta_derived_name(&context, id, &selected, false, 2u) == other);
    binding.path = first;
    assert(petta_derived_name(&context, id, &selected, false, 2u) == name);
    Atom *three = atom_int(arena, 3), *four = atom_int(arena, 4);
    Atom *call = petta_specializer_source_call(arena,
        atom_expr3(arena, atom_symbol_id(arena, name), value, three));
    assert(call && atom_eq(call, atom_expr3(arena, source, value, three)));
    assert(!petta_specializer_source_call(arena, atom_expr2(arena, source, three)));
    /* A closure taken apart, two of its parts data: (partial f (_ g _)). */
    Atom *partial = atom_symbol(arena, "partial"), *f = atom_symbol(arena, "named-f");
    Atom *shape = atom_expr3(arena, partial, f, atom_expr3(arena,
        atom_var(arena, "part"), value, atom_var(arena, "part-too")));
    binding = (PettaSpecializationBinding){
        .value = shape, .path = second, .path_len = 1u, .positional = true};
    SymbolId lifted = petta_derived_name(&context, id, &selected, true, 3u);
    assert(lifted != SYMBOL_ID_NONE && lifted != name && lifted != other);
    /* Lifting the same closure from a source with another arity must
     * preserve both inverse maps, including after reuse. */
    SymbolId short_lift = petta_derived_name(&context, id, &selected, true, 2u);
    assert(short_lift != SYMBOL_ID_NONE && short_lift != lifted);
    assert(petta_derived_name(&context, id, &selected, true, 3u) == lifted);
    Atom *closure = atom_expr3(arena, partial, f, atom_expr3(arena, three, value, four));
    Atom *whole[] = {source, four, closure, three}, *apart[] = {
        atom_symbol_id(arena, lifted), four, three, four, three};
    Atom *written = atom_expr(arena, whole, 4u), *taken = atom_expr(arena, apart, 5u);
    assert(atom_eq(petta_lifted_call(arena, written, lifted, &binding, 1u, false), taken));
    assert(atom_eq(petta_specializer_source_call(arena, taken), written));
    Atom *short_written = atom_expr(arena, whole, 3u);
    Atom *short_taken = petta_lifted_call(arena, short_written, short_lift, &binding, 1u, false);
    assert(short_taken && atom_eq(petta_specializer_source_call(arena, short_taken), short_written));
    /* Too few arguments make no call of the source. */
    assert(!petta_specializer_source_call(arena, atom_expr(arena, apart, 3u)));
    checks += 13u;
}

static void check_admission_cache_invalidation(Arena *arena) {
    Space space;
    space_init(&space);
    PettaRelevanceProgram program = petta_relevance_program(&space);
    SymbolId source = atom_symbol_current_id(atom_symbol(arena, "cache-generation-source"));
    Atom *head = atom_symbol_id(arena, source);
    Atom *equation = atom_expr3(
        arena, atom_symbol_id(arena, g_builtin_syms.equals),
        atom_expr2(arena, head, atom_var(arena, "cache-argument")),
        atom_int(arena, 7));
    Atom *declaration = atom_expr3(
        arena, atom_symbol(arena, ":"), head, atom_symbol(arena, "Atom"));
    Atom *open_equation = atom_expr3(
        arena, atom_symbol_id(arena, g_builtin_syms.equals),
        atom_var(arena, "cache-open-head"), atom_int(arena, 9));
    uint64_t instance = space_instance_id(&space);
    for (unsigned transition = 0u; transition < 6u; transition++) {
        PettaRelationRelevance relevance = PETTA_RELATION_RELEVANCE_UNKNOWN;
        uint8_t result = 0u;
        petta_relation_relevance_cache_store(
            program, source, PETTA_RELATION_RELEVANCE_IRRELEVANT);
        petta_query_forest_cache_store(&space, instance, 13u, 17u,
                                      source, 1u, 3u);
        assert(petta_relation_relevance_cache_lookup(program, source,
                                                     &relevance));
        assert(relevance == PETTA_RELATION_RELEVANCE_IRRELEVANT);
        assert(petta_query_forest_cache_lookup(&space, instance, 13u, 17u,
                                              source, 1u, &result));
        assert(result == 3u);
        assert(!petta_query_forest_cache_lookup(&space, instance, 14u, 17u,
                                               source, 1u, &result));
        uint64_t generation = g_petta_admission_cache_generation;
        petta_specializer_note_mutation(&space, atom_int(arena, 11));
        assert(g_petta_admission_cache_generation == generation);
        assert(petta_relation_relevance_cache_lookup(program, source,
                                                     &relevance));
        assert(petta_query_forest_cache_lookup(&space, instance, 13u, 17u,
                                              source, 1u, &result));
        switch (transition) {
        case 0u: petta_specializer_note_mutation(&space, equation); break;
        case 1u: petta_specializer_note_mutation(&space, declaration); break;
        case 2u: petta_specializer_note_mutation(&space, open_equation); break;
        case 3u: petta_specializer_note_import(&space); break;
        case 4u: petta_specializer_reset_thread(); break;
        default: petta_relation_relevance_cache_clear(); break;
        }
        assert(g_petta_admission_cache_generation != generation);
        /* Even the old complete inquiry must miss after invalidation. */
        assert(!petta_relation_relevance_cache_lookup(program, source,
                                                      &relevance));
        assert(!petta_query_forest_cache_lookup(&space, instance, 13u, 17u,
                                               source, 1u, &result));
        checks += 11u;
    }
    /* Generation one can still occupy any slot when the counter reaches its
     * last value. Reuse must erase both tables, including unqueried slots. */
    for (size_t index = 0u; index < PETTA_RELATION_RELEVANCE_CACHE_SLOTS; index++)
        g_petta_relation_relevance_cache[index].generation = 1u;
    for (size_t index = 0u; index < PETTA_QUERY_FOREST_CACHE_SLOTS; index++)
        g_petta_query_forest_cache[index].generation = 1u;
    g_petta_admission_cache_generation = UINT64_MAX;
    petta_relation_relevance_cache_clear();
    assert(g_petta_admission_cache_generation == 1u);
    for (size_t index = 0u; index < PETTA_RELATION_RELEVANCE_CACHE_SLOTS; index++) {
        assert(g_petta_relation_relevance_cache[index].generation == 0u);
        checks++;
    }
    for (size_t index = 0u; index < PETTA_QUERY_FOREST_CACHE_SLOTS; index++) {
        assert(g_petta_query_forest_cache[index].generation == 0u);
        checks++;
    }
    PettaRelationRelevance relevance;
    uint8_t result;
    assert(!petta_relation_relevance_cache_lookup(program, source, &relevance));
    assert(!petta_query_forest_cache_lookup(&space, instance, 13u, 17u,
                                           source, 1u, &result));
    petta_relation_relevance_cache_store(
        program, source, PETTA_RELATION_RELEVANCE_CERTAIN);
    petta_query_forest_cache_store(&space, instance, 13u, 17u, source, 1u, 5u);
    assert(petta_relation_relevance_cache_lookup(program, source, &relevance));
    assert(relevance == PETTA_RELATION_RELEVANCE_CERTAIN);
    assert(petta_query_forest_cache_lookup(&space, instance, 13u, 17u,
                                          source, 1u, &result) && result == 5u);
    petta_specializer_reset_thread();
    space_free(&space);
    checks += 6u;
}

int main(void) {
    SymbolTable symbols;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    Arena source, copies;
    arena_init_detached(&source);
    arena_init_detached(&copies);
    CettaLibraryContext library;
    cetta_library_context_init_for_language_profile(&library, CETTA_LANGUAGE_PETTA, NULL);
    CettaLibraryContext *previous = eval_current_library_context();
    eval_set_library_context(&library);
    assert(petta_selector_fingerprint_enabled());
    check_artifact_catalog(&source);
    check_derived_names(&source);
    check_publication_watch(&source);
    check_admission_cache_invalidation(&source);

    Atom *a = atom_symbol(&source, "selector-a");
    Atom *b = atom_symbol(&source, "selector-b");
    Atom *pool[512] = {a, b, atom_int(&source, 1), atom_int(&source, 2),
        atom_float(&source, 0.0), atom_float(&source, -0.0),
        atom_string(&source, "abcdefghijklmnop-one"),
        atom_string(&source, "abcdefghijklmnop-two")};
    uint32_t random = 119u;
    for (unsigned index = 8u; index < 512u; index++) {
        random = random * 1664525u + 1013904223u;
        Atom *children[4] = {index & 1u ? a : b,
            pool[(random >> 4u) % index], pool[(random >> 13u) % index],
            pool[(random >> 22u) % index]};
        pool[index] = atom_expr(&source, children, 2u + index % 3u);
        compare(pool[index], atom_deep_copy(&copies, pool[index]));
        for (unsigned other = 0u; other < 64u; other++)
            compare(pool[index], pool[(other * 7u) % index]);
    }

    /* The omitted string suffix deliberately collides. Exact equality must
     * still reject it; a fingerprint never establishes a match. */
    uint64_t first, second;
    assert(petta_selector_fingerprint(pool[6], &first));
    assert(petta_selector_fingerprint(pool[7], &second));
    assert(first == second && !atom_eq(pool[6], pool[7]));
    compare(pool[6], pool[7]);
    check_route(&source, pool[6], pool[7], 1u);

    PettaSelectorObservation observations[8];
    size_t count = 0u;
    PettaSpecializationBinding selector = {.value = pool[2]};
    selector.fingerprint_known = petta_selector_fingerprint(
        selector.value, &selector.fingerprint);
    for (int value = 10; value < 18; value++)
        assert(!petta_selector_may_equal(&selector, atom_int(&source, value),
                                        observations, &count));
    assert(count == 8u);
    assert(petta_selector_may_equal(&selector, atom_int(&source, 18),
                                    observations, &count));
    assert(count == 8u);
    checks += 11u;

    Atom *deep_a = a, *deep_b = b;
    for (unsigned depth = 0u; depth < 128u; depth++) {
        deep_a = atom_expr2(&source, a, deep_a);
        deep_b = atom_expr2(&source, a, deep_b);
    }
    assert(petta_selector_fingerprint(deep_a, &first));
    assert(petta_selector_fingerprint(deep_b, &second));
    assert(first == second && !atom_eq(deep_a, deep_b));
    compare(deep_a, deep_b);
    Atom *wide_fields[1024];
    for (unsigned index = 0u; index < 1024u; index++) wide_fields[index] = a;
    Atom *wide_a = atom_expr(&source, wide_fields, 1024u);
    wide_fields[1023] = b;
    Atom *wide_b = atom_expr(&source, wide_fields, 1024u);
    assert(petta_selector_fingerprint(wide_a, &first));
    assert(petta_selector_fingerprint(wide_b, &second));
    assert(first == second);
    compare(wide_a, wide_b);

    /* Opaque mutable contents are absent from the stored observation. */
    StateCell cell = {.value = a}, other = {.value = a};
    Atom *left = atom_expr2(&source, a, atom_state(&source, &cell));
    Atom *right = atom_expr2(&source, a, atom_state(&source, &other));
    assert(petta_selector_fingerprint(left, &first));
    compare(left, right);
    cell.value = b;
    assert(petta_selector_fingerprint(left, &second) && first == second);
    compare(left, right);

    /* A header whose structural facts are unknown, then one with a rational. */
    AtomExprBorrowedView unknown_view;
    bool viewed = atom_expr_borrowed_view_init(&unknown_view, wide_fields, 1u);
    assert(viewed);
    (void)viewed;
    Atom *unknown = &unknown_view.root;
    unknown->structural_facts = 0u;
    assert(!petta_selector_fingerprint(unknown, &first));
    unknown->structural_facts = ATOM_STRUCTURAL_FACTS_VALID | ATOM_STRUCTURAL_HAS_RATIONAL;
    assert(!petta_selector_fingerprint(unknown, &first));

    /* Each lookup observes a new arena epoch; the tiny local memo is not
     * carried across a call or a reset. */
    ArenaMark mark = arena_mark(&copies);
    Atom *ephemeral = atom_expr2(&copies, a, atom_int(&copies, 7));
    compare(ephemeral, atom_expr2(&source, a, atom_int(&source, 7)));
    arena_reset(&copies, mark);
    ephemeral = atom_expr2(&copies, a, atom_int(&copies, 9));
    compare(ephemeral, atom_expr2(&source, a, atom_int(&source, 7)));

    CettaLibraryContext he;
    cetta_library_context_init_for_language_profile(&he, CETTA_LANGUAGE_HE, NULL);
    eval_set_library_context(&he);
    assert(!petta_selector_fingerprint_enabled());
    left = atom_expr2(&source, a, atom_int(&source, 1));
    right = atom_expr2(&source, a, atom_float(&source, 1.0));
    assert(atom_eq(left, right));
    assert(petta_selector_fingerprint(left, &first));
    assert(petta_selector_fingerprint(right, &second) && first != second);
    check_route(&source, atom_int(&source, 1), atom_float(&source, 1.0), 0u);
    eval_set_library_context(previous);
    cetta_library_context_free(&he);
    cetta_library_context_free(&library);
    arena_free(&copies);
    arena_free(&source);
    symbol_table_free(&symbols);
    g_symbols = NULL;
    printf("PASS: %u selector/index controls; collisions, bounded depth/width, mutable payloads, reset, HE refusal and artifact invalidation\n", checks);
    return 0;
}
