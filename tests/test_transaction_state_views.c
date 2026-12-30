#include "eval.h"
#include "symbol.h"
#include "state_cell.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

/* Private adapter, available only in the evaluator's test-hook build. */
extern bool cetta_test_transaction_state_views(Space *, Arena *, int64_t[8]);
#include "proof_atom.h"
#include "fallible_alloc.h"

bool cetta_test_refuse_proof_materialization;
unsigned cetta_test_refused_proof_materializations;
CettaProofAtomStatus __real_cetta_proof_atom_materialize(TermUniverse *, const CettaProofAtomLayout *,
    const CettaProofWord *, CettaProofAtomRetain, void *, AtomId *, CettaProofAtomWork *);
CettaProofAtomStatus __wrap_cetta_proof_atom_materialize(TermUniverse *u, const CettaProofAtomLayout *layout,
    const CettaProofWord *word, CettaProofAtomRetain retain, void *ctx, AtomId *out, CettaProofAtomWork *work) {
    if (cetta_test_refuse_proof_materialization) {
        ++cetta_test_refused_proof_materializations;
        return CETTA_PROOF_ATOM_CAPACITY;
    }
    return __real_cetta_proof_atom_materialize(u, layout, word, retain, ctx, out, work);
}
#include "name_key.h"

/* A receiver of names prepares them in a table of its own. */
bool cetta_test_refuse_name_table;
unsigned cetta_test_refused_name_tables;
NameKeyTable *__real_name_key_table_new(size_t bucket_count);
NameKeyTable *__wrap_name_key_table_new(size_t bucket_count) {
    if (cetta_test_refuse_name_table) {
        ++cetta_test_refused_name_tables;
        return NULL;
    }
    return __real_name_key_table_new(bucket_count);
}
#include "seal.h"
#include "library.h"

static bool refuse_authority_table, refuse_seal_storage;
static unsigned realloc_until_refusal;
void *cetta_test_refuse_realloc_target;
unsigned cetta_test_refused_link_reserves;
void *__real_cetta_fallible_calloc(size_t count, size_t width);
void *__wrap_cetta_fallible_calloc(size_t count, size_t width) {
    return refuse_authority_table ? NULL : __real_cetta_fallible_calloc(count, width);
}
void *__real_cetta_fallible_realloc(void *old, size_t size);
void *__wrap_cetta_fallible_realloc(void *old, size_t size) {
    if (realloc_until_refusal && !--realloc_until_refusal)
        return NULL;
    if (cetta_test_refuse_realloc_target && cetta_test_refuse_realloc_target == old) {
        ++cetta_test_refused_link_reserves;
        return NULL;
    }
    return refuse_seal_storage ? NULL : __real_cetta_fallible_realloc(old, size);
}

static void checked_removal_reservation(TermUniverse *u, Arena *arena) {
    Space s;
    space_init_with_universe(&s, u);
    for (int i = 0; i < 160; ++i)
        space_add(&s, atom_int(arena, i));
    bool rebuild = getenv("CETTA_SPACE_STABLE_OCCURRENCE_TRANSPORT_REFERENCE") != NULL;
    SpaceReadToken initial = space_read_token(&s);
    bool marked = space_remove_logical_positions(&s, (CettaIndex[]){1}, 1);
    assert(marked == !rebuild);
    if (rebuild) {
        /* Marks are disabled on this route. A declined reservation
         * must leave every occurrence available to the copying removal. */
        assert(space_read_token_matches_live_space(initial, &s));
        assert(space_erase_position(&s, 1));
    }
    SpaceReadToken before = space_read_token(&s);
    CettaIndex positions[] = {4, 149};
    for (unsigned fail = 1; fail <= 2; ++fail) {
        realloc_until_refusal = fail;
        assert(!space_remove_logical_positions(&s, positions, 2));
        realloc_until_refusal = 0;
        assert(space_read_token_prefix_intact(before) && space_length64(&s) == 159);
        for (int i = 0; i < 159; ++i)
            assert(space_get_at64(&s, i)->ground.ival == i + (i > 0));
    }
    if (rebuild) {
        uint8_t mask[159] = {[4] = 1, [149] = 1};
        CettaCount removed = 0;
        assert(space_remove_occurrence_mask_stable(&s, mask, 159, &removed) && removed == 2);
    } else {
        assert(space_remove_logical_positions(&s, positions, 2));
    }
    assert(space_length64(&s) == 157);
    for (int i = 0; i < 157; ++i)
        assert(space_get_at64(&s, i)->ground.ival == i + (i > 0) + (i >= 4) + (i >= 148));
    space_free(&s);
}

static void checked_authority_paths(TermUniverse *u, Arena *arena) {
    enum { COUNT = 35 };
    Space modules[COUNT], overlay;
    for (size_t i = 0; i < COUNT; ++i) space_init_with_universe(&modules[i], u);
    CettaSealStatus status;
    CettaSealObject *brand = cetta_seal_brand_new("deep-authority", &status);
    Atom *symbol = atom_symbol(arena, "deep-authority");
    Atom *atom = atom_expr2(arena, symbol, atom_int(arena, 7));
    Space *owner = &modules[COUNT-1];
    SpaceView before_sealing = space_view(owner);
    assert(brand && space_theory_head_attach_write_seal(
        owner, atom_symbol_register_id(symbol), brand, NULL));
    assert(!space_view_current(&before_sealing));
    SpaceTheoryReads reads = {0};
    space_theory_reads_note(&reads, atom_symbol_register_id(symbol));
    space_theory_reads_capture(&reads, space_view(owner));
    Atom *declaration = atom_expr3(
        arena, atom_symbol_id(arena, g_builtin_syms.colon), symbol,
        atom_symbol(arena, "FreshType"));
    assert(!space_theory_atom_check_head_seal(owner, declaration, NULL, NULL));
    assert(space_theory_reads_current(&reads, owner));
    assert(space_theory_atom_check_head_seal(owner, declaration, brand, NULL));
    space_add(owner, declaration);
    assert(!space_theory_reads_current(&reads, owner));
    assert(space_theory_head_is_authority_sealed(owner, atom_symbol_register_id(symbol)));
    Atom **types = NULL;
    assert(space_declared_types(owner, SPACE_TYPES_SCHEMATIC_IN_ORDER, arena, symbol, &types) == 1u);
    assert(atom_eq(types[0], declaration->expr.elems[2]));
    free(types);
    refuse_seal_storage = true;
    assert(!space_heap_clone_shallow(&modules[COUNT-1]));
    refuse_seal_storage = false;
    for (size_t i = 1; i < COUNT-1; ++i) assert(space_add_dependency(&modules[i-1], &modules[i]));
    assert(space_add_dependency(&modules[COUNT-2], &modules[0]));
    assert(space_add_dependency(&modules[COUNT-2], &modules[COUNT-1]));
    assert(!space_theory_atom_check_head_seal(&modules[0], atom, NULL, NULL));
    assert(space_theory_atom_check_head_seal(&modules[0], atom, brand, NULL));
    const char *reason = NULL;
    refuse_authority_table = true;
    assert(!space_theory_atom_check_head_seal(&modules[0], atom, brand, &reason));
    assert(reason && strcmp(reason, "no-memory") == 0);
    refuse_authority_table = false;
    Atom *expr = symbol;
    for (size_t i = 0; i < 300; ++i) expr = atom_expr(arena, &expr, 1);
    Atom *equation = atom_expr3(arena, atom_symbol(arena, "=e"), expr, atom_int(arena, 7));
    assert(!space_theory_atom_check_head_seal(&modules[0], equation, NULL, NULL));
    assert(space_theory_atom_check_head_seal(&modules[0], equation, brand, NULL));
    space_init_overlay(&overlay, &modules[COUNT-1]);
    Space *copy = space_heap_clone_shallow(&overlay);
    assert(copy);
    space_free(&overlay);
    for (size_t i = 0; i < COUNT; ++i) space_free(&modules[i]);
    assert(!space_theory_atom_check_head_seal(copy, atom, NULL, NULL));
    assert(space_theory_atom_check_head_seal(copy, atom, brand, NULL));
    cetta_seal_release(brand);
    space_free(copy);
    free(copy);
}

static void checked_renamed_authority(TermUniverse *u, Arena *arena) {
    Space view, instance;
    space_init_with_universe(&view, u);
    space_init_with_universe(&instance, u);
    Atom *own = atom_symbol(arena, "module-local-seal");
    Atom *alias = atom_symbol(arena, "prefix:module-local-seal");
    Atom *hidden = atom_symbol(arena, "unexposed-seal");
    SymbolId own_id = atom_symbol_register_id(own);
    SymbolId alias_id = atom_symbol_register_id(alias);
    CettaImportAsView entry = {.space = &view, .names_len = 1,
        .given_from = &alias_id, .given_to = &own_id,
        .names_from = &own_id, .names_to = &alias_id};
    CettaLoadedModule module = {.space = &instance, .import_as_views = &entry, .import_as_view_len = 1};
    view.renamed_view = &module;
    space_theory_set_renamed_view_instance(cetta_library_import_as_view_instance);
    CettaSealStatus status;
    CettaSealObject *a = cetta_seal_brand_new("visible", &status), *b = cetta_seal_brand_new("hidden", &status);
    assert(a && b && space_theory_head_attach_write_seal(&instance, atom_symbol_register_id(own), a, NULL));
    assert(space_theory_head_attach_write_seal(&instance, atom_symbol_register_id(hidden), b, NULL));
    Space *copy = space_heap_clone_shallow(&view);
    assert(copy);
    Space *images[] = {&view, copy};
    Atom *v = atom_var(arena, "seal-wildcard");
    for (size_t i = 0; i < 2; ++i) {
        assert(!space_theory_atom_check_head_seal(images[i], alias, b, NULL));
        assert(space_theory_atom_check_head_seal(images[i], alias, a, NULL));
        assert(space_theory_atom_check_head_seal(images[i], hidden, NULL, NULL));
        assert(space_theory_atom_check_head_seal(images[i], own, NULL, NULL));
        assert(!space_theory_atom_check_head_seal(images[i], v, a, NULL));
    }
    space_free(&view);
    space_free(&instance);
    assert(!space_theory_atom_check_head_seal(copy, alias, NULL, NULL));
    assert(!space_theory_atom_check_head_seal(copy, v, b, NULL));
    space_free(copy);
    free(copy);
    cetta_seal_release(a);
    cetta_seal_release(b);
}

static void stable_erasure_authority(TermUniverse *u, Arena *a) {
    Space s, module;
    space_init_with_universe(&s, u);
    space_init_with_universe(&module, u);
    assert(space_add_dependency(&s, &module));
    Atom *f = atom_symbol(a, "kept-function"), *g = atom_symbol(a, "removed-function");
    Atom *call = atom_expr2(a, f, atom_int(a, 2));
    Atom *eq = atom_symbol_id(a, g_builtin_syms.equals);
    space_add(&s, atom_expr3(a, eq, atom_expr2(a, g, atom_int(a, 1)), atom_int(a, 2)));
    space_add(&s, atom_expr3(a, eq, call, atom_int(a, 3)));
    CettaSealStatus status;
    CettaSealObject *brand = cetta_seal_brand_new("erasure", &status);
    assert(brand && space_theory_head_attach_write_seal(&s, atom_symbol_current_id(f), brand, NULL));
    SpaceTheoryReads reads = {0};
    space_theory_reads_note(&reads, atom_symbol_current_id(f));
    SpaceRuleGuard *rules = space_rule_guard_capture(a, &s, space_theory_token(&s), &reads);
    uint64_t links = space_module_dependency_epoch(&s);
    CettaCount removed = 0;
    assert(space_remove_occurrence_mask_stable(&s, (uint8_t[]){1,0}, 2, &removed));
    assert(removed == 1 && space_module_dependency_epoch(&s) == links);
    assert(space_rule_guard_current(rules, &s));
    assert(!space_theory_atom_check_head_seal(&s, call, NULL, NULL));
    assert(space_theory_atom_check_head_seal(&s, call, brand, NULL));
    assert(space_remove_occurrence_mask_stable(&s, (uint8_t[]){1}, 1, &removed));
    assert(removed == 1 && !space_rule_guard_current(rules, &s));
    assert(!space_theory_atom_check_head_seal(&s, call, NULL, NULL));
    assert(space_theory_atom_check_head_seal(&s, call, brand, NULL));
    space_free(&s);
    space_free(&module);
    cetta_seal_release(brand);
}

static void checked_swap_authority(TermUniverse *u, Arena *arena) {
    Space target[2], candidate[2];
    Space *dst[] = {&target[0], &target[1]}, *src[] = {&candidate[0], &candidate[1]};
    SpaceReadToken version[2];
    CettaSealStatus status;
    CettaSealObject *old_brand = cetta_seal_brand_new("swap-original", &status);
    CettaSealObject *added_brand = cetta_seal_brand_new("swap-added", &status);
    assert(old_brand && added_brand);
    Atom *old = atom_symbol(arena, "saved-authority"), *added = atom_symbol(arena, "added-authority");
    Atom *one = atom_int(arena, 1), *two = atom_int(arena, 2);
    Atom *old_atom = atom_expr2(arena, old, one), *added_atom = atom_expr2(arena, added, two);
    for (size_t i = 0; i < 2; ++i) {
        space_init_with_universe(dst[i], u);
        space_init_with_universe(src[i], u);
        space_add(dst[i], one);
        space_add(src[i], two);
        assert(space_theory_head_attach_write_seal(dst[i], atom_symbol_register_id(old), old_brand, NULL));
        version[i] = space_read_token(dst[i]);
    }
    assert(space_theory_head_attach_write_seal(src[0], atom_symbol_register_id(added), added_brand, NULL));
    assert(space_theory_head_attach_write_seal(src[1], atom_symbol_register_id(old), added_brand, NULL));
    SpaceReadToken private_version = space_read_token(src[0]);
    assert(!space_publish_native_replacements(dst, src, version, 2));
    assert(space_read_token_matches_live_space(private_version, src[0]));
    for (size_t i = 0; i < 2; ++i) {
        assert(space_read_token_matches_live_space(version[i], dst[i]));
        assert(space_contains_exact(dst[i], one) && space_contains_exact(src[i], two));
        assert(space_theory_atom_check_head_seal(dst[i], old_atom, old_brand, NULL));
        assert(!space_theory_atom_check_head_seal(dst[i], old_atom, added_brand, NULL));
    }
    space_free(src[1]);
    space_init_with_universe(src[1], u);
    space_add(src[1], two);
    assert(space_publish_native_replacements(dst, src, version, 2));
    assert(!space_read_token_matches_live_space(private_version, src[0]));
    for (size_t i = 0; i < 2; ++i) {
        assert(space_contains_exact(dst[i], two) && space_contains_exact(src[i], one));
        assert(!space_theory_atom_check_head_seal(dst[i], old_atom, NULL, NULL));
        assert(!space_theory_atom_check_head_seal(src[i], old_atom, NULL, NULL));
        assert(space_theory_atom_check_head_seal(dst[i], old_atom, old_brand, NULL));
        if (i == 0) {
            assert(!space_theory_atom_check_head_seal(dst[i], added_atom, old_brand, NULL));
            assert(!space_theory_atom_check_head_seal(src[i], added_atom, old_brand, NULL));
            assert(space_theory_atom_check_head_seal(dst[i], added_atom, added_brand, NULL));
        }
        space_free(src[i]);
        space_free(dst[i]);
    }
    cetta_seal_release(old_brand);
    cetta_seal_release(added_brand);
}

extern void cetta_test_transaction_space_publication(Space *, Arena *);
extern void cetta_test_transaction_dependency_reservation(TermUniverse *, Arena *);
extern void cetta_test_transaction_registry_publication(Space *, Arena *);
extern bool cetta_test_transaction_capture_context(Space *, Arena *);
extern bool cetta_test_worker_resource_leases(Space *, Arena *);
extern bool cetta_test_worker_storage_owner_lifetime(Space *, Arena *);
extern bool cetta_test_foreign_state_update_lifetime(Space *, Arena *);
extern bool cetta_test_worker_private_collection(Space *);
extern bool cetta_test_worker_machine_scope_lifetime(Space *);
extern bool cetta_test_foreign_snapshot_universe(Space *, bool, unsigned);
extern bool cetta_test_worker_state_receipt_lifetime(Space *, unsigned, bool);

static size_t context_provider_count(const TermUniverse *universe,
                                     const Space *context) {
    size_t count = 0u;
    for (size_t i = 0u; i < universe->root_provider_len; i++)
        count += universe->root_providers[i].resource_owner == context;
    return count;
}

static void capture_context_lifetime(void) {
    Arena storage, explicit_space, captured, copied;
    arena_init_detached(&storage);
    arena_init_detached(&explicit_space);
    arena_init_detached(&captured);
    arena_init_detached(&copied);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &storage);
    term_universe_set_collection_mode(&universe,
                                      TERM_UNIVERSE_COLLECTION_RECLAIM);
    Space root;
    space_init_with_universe(&root, &universe);
    size_t baseline = universe.root_provider_len;
    Atom *request[] = {atom_symbol_id(&explicit_space,
                                      g_builtin_syms.new_space)};
    ResultSet created;
    result_set_init(&created);
    eval_top(&root, &explicit_space,
             atom_expr(&explicit_space, request, 1u), &created);
    assert(created.len == 1u && created.items[0]->kind == ATOM_GROUNDED &&
           created.items[0]->ground.gkind == GV_SPACE);
    Space *context = created.items[0]->ground.ptr;
    assert(context && context->arena_hold &&
           context->native.universe == &universe);
    assert(context_provider_count(&universe, context) == 2u);
    Atom *fact = atom_expr2(&storage,
        atom_symbol(&storage, "capture-context-value"), atom_int(&storage, 23));
    assert(space_admit_atom(context, &storage, fact));

    Atom *empty = atom_capture(&captured, NULL);
    assert(empty && empty->ground.gkind == GV_CAPTURE && !empty->ground.ptr);
    assert(captured.retained_resource_bytes == 0u);
    /* The wrapper owns the context lease. The closure descriptor itself
     * stays live here, independently of both wrapper arenas. */
    CaptureClosure closure = {.space_ptr = context};
    Atom *capture = atom_capture(&captured, &closure);
    Atom *copy = atom_deep_copy(&copied, capture);
    assert(copy && copy->kind == ATOM_GROUNDED &&
           copy->ground.gkind == GV_CAPTURE && copy->ground.ptr == &closure);
    result_set_free(&created);
    arena_free(&explicit_space);

    assert(space_reclaim_unheld());
    /* Check registration before dereferencing the context: the old
     * constructor retires it at this exact boundary. */
    assert(context_provider_count(&universe, context) == 2u);
    assert(captured.retained_resource_bytes == sizeof(Space));
    assert(copied.retained_resource_bytes == sizeof(Space));
    assert(term_universe_collect(&universe, NULL));
    assert(space_length64(context) == 1u &&
           atom_eq(space_get_at64(context, 0u), fact));

    arena_free(&captured);
    assert(space_reclaim_unheld());
    assert(context_provider_count(&universe, context) == 2u);
    assert(term_universe_collect(&universe, NULL));
    assert(space_length64(context) == 1u &&
           atom_eq(space_get_at64(context, 0u), fact));

    arena_free(&copied);
    assert(space_reclaim_unheld());
    assert(context_provider_count(&universe, context) == 0u);
    assert(universe.root_provider_len == baseline);
    space_free(&root);
    term_universe_free(&universe);
    arena_free(&storage);
    puts("PASS: capture and generic copies lease managed contexts through source release and collection, then release the final context");
}

int main(void) {
    SymbolTable symbols;
    VarInternTable variables;
    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    var_intern_init(&variables);
    g_var_intern = &variables;
    eval_set_library_context(NULL);
    for (unsigned pass = 0u; pass < 64u && state_cell_reclamation_due(); pass++)
        (void)state_cell_reclaim_bounded(64u);
    assert(!state_cell_reclamation_due());
    StateCellDiagnostics states_before = state_cell_diagnostics();
    capture_context_lifetime();
    Arena arena;
    arena_init_detached(&arena);
    TermUniverse universe;
    term_universe_init(&universe);
    term_universe_set_persistent_arena(&universe, &arena);
    Space root;
    space_init_with_universe(&root, &universe);
    int64_t observed[8] = {0};
    const int64_t expected[8] = {18, 17, 19, 17, 23, 32, 1, 31};
    assert(cetta_test_transaction_state_views(&root, &arena, observed));
    for (size_t i = 0u; i < 8u; i++) {
        if (observed[i] != expected[i])
            fprintf(stderr, "native StateCell observation %zu: got %lld, expected %lld\n",
                i, (long long)observed[i], (long long)expected[i]);
        assert(observed[i] == expected[i]);
    }
    Space registry_root;
    space_init_with_universe(&registry_root, &universe);
    cetta_test_transaction_registry_publication(&registry_root, &arena);
    cetta_test_transaction_space_publication(&registry_root, &arena);
    cetta_test_transaction_dependency_reservation(&universe, &arena);
    puts("PASS: failed reverse-link reservation leaves two dirty spaces and their binding unchanged; retry registers both importers");
    stable_erasure_authority(&universe, &arena);
    checked_swap_authority(&universe, &arena);
    checked_authority_paths(&universe, &arena);
    checked_removal_reservation(&universe, &arena);
    checked_renamed_authority(&universe, &arena);
    puts("PASS: deep cyclic imports, copied overlays, nested equation symbols and allocation refusal preserve write authority");
    puts("PASS: native batch refuses conflicting authority before any swap; successful swaps preserve both brands");
    space_free(&registry_root);
    puts("PASS: materialization refusal keeps two spaces and registry intact; retry publishes atoms, seals and live dependencies");
    puts("PASS: registry refusal leaves earlier bindings and dirty space private; retry publishes both");
    assert(cetta_test_transaction_capture_context(&root, &arena));
    assert(cetta_test_worker_resource_leases(&root, &arena));
    assert(cetta_test_worker_storage_owner_lifetime(&root, &arena));
    assert(cetta_test_foreign_state_update_lifetime(&root, &arena));
    for (unsigned route = 0u; route < 3u; route++) {
        assert(cetta_test_worker_state_receipt_lifetime(&root, route, false));
        assert(cetta_test_worker_state_receipt_lifetime(&root, route, true));
    }
    puts("PASS: state receipt append and both promotion routes retain cell identity until the final receipt arena retires");
    assert(cetta_test_worker_private_collection(&root));
    assert(cetta_test_worker_machine_scope_lifetime(&root));
    puts("PASS: worker scheduler collects its private records and unobserved cycles while retaining scoped readers and leaving the shared universe untouched");
    for (unsigned persistent = 0u; persistent < 2u; persistent++) {
        assert(cetta_test_foreign_snapshot_universe(&root, false, persistent));
        assert(cetta_test_foreign_snapshot_universe(&root, true, persistent));
    }
    assert(cetta_test_foreign_snapshot_universe(&root, true, 2u));
    puts("PASS: snapshots, persistent copies and real bind publication retain foreign term storage through copied wrappers and final atom teardown");
    puts("PASS: publication preserves Space/capture owners and independent State identities through the final reader release");
    space_free(&root);
    term_universe_free(&universe);
    arena_free(&arena);
    for (unsigned pass = 0u; pass < 64u && state_cell_reclamation_due(); pass++)
        (void)state_cell_reclaim_bounded(64u);
    StateCellDiagnostics states_after = state_cell_diagnostics();
    assert(!state_cell_reclamation_due() &&
           states_after.nodes == states_before.nodes &&
           states_after.images == states_before.images &&
           states_after.image_bytes == states_before.image_bytes);
    symbol_table_free(&symbols);
    var_intern_free(&variables);
    g_symbols = NULL;
    g_var_intern = NULL;
    puts("PASS: native StateCell views inherit parent writes, preserve outer rollback, and export live canonical owners");
    return 0;
}
