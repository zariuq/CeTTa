#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "abt.h"
#include "abt_places.h"
#include "atom.h"
#include "atom_blob.h"
#include "abt_default_signatures_blob.h"
#include "symbol.h"

#ifndef CETTA_ABT_MUTATION
#define CETTA_ABT_MUTATION 0
#endif

enum {
    LAWS = 19,
    ABT_DEEP_TERM_DEPTH = CETTA_ABT_MUTATION == 0 ? 100000 : 1000,
    MEMORY_USERS = 28,
    /* The mutations change binders, not the use of memory. */
    ABT_EXPECTED_CHECKS = 117 + 45 + 22 + 6 + 10 + 10 + 15 + 8 + 50 + 6 + 13 + 3 + LAWS +
        (CETTA_ABT_MUTATION == 0 ? 1 + MEMORY_USERS : 0),
};

static unsigned failures = 0;
static unsigned checks = 0;

#define CHECK(condition, label)                                                \
    do {                                                                       \
        checks++;                                                              \
        if (!(condition)) {                                                    \
            fprintf(stderr, "FAIL: %s\n", (label));                           \
            failures++;                                                       \
        }                                                                      \
    } while (0)

/* The memory requests of an operation, by number. While some are refused,
 * the program goes on as it does under a memory limit. */
void *__real_malloc(size_t size);
void *__real_calloc(size_t count, size_t size);
void *__real_realloc(void *pointer, size_t size);
void __real_free(void *pointer);
void *__wrap_malloc(size_t size);
void *__wrap_calloc(size_t count, size_t size);
void *__wrap_realloc(void *pointer, size_t size);
void __wrap_free(void *pointer);

static size_t requests = 0u, refused_from = 1u, refused_to = 0u;
static size_t held = 0u;  /* allocations that were not freed */
static bool memory_failed = false;

static bool refused(void) {
    size_t request = requests++;
    return request >= refused_from && request <= refused_to;
}

bool cetta_native_memory_recover(void) {
    if (refused_from > refused_to) return false;
    memory_failed = true;
    return true;
}

bool cetta_native_memory_failed(void) {
    return memory_failed;
}

static void *taken(void *pointer) {
    if (pointer) held++;
    return pointer;
}

void *__wrap_malloc(size_t size) {
    return refused() ? NULL : taken(__real_malloc(size));
}

void *__wrap_calloc(size_t count, size_t size) {
    return refused() ? NULL : taken(__real_calloc(count, size));
}

void *__wrap_realloc(void *pointer, size_t size) {
    if (refused()) return NULL;
    void *moved = __real_realloc(pointer, size);
    return pointer ? moved : taken(moved);
}

void __wrap_free(void *pointer) {
    if (pointer) held--;
    __real_free(pointer);
}

static Atom *node1(Arena *arena, const char *head, Atom *a) {
    return atom_expr2(arena, atom_symbol(arena, head), a);
}

static Atom *node2(Arena *arena, const char *head, Atom *a, Atom *b) {
    return atom_expr3(arena, atom_symbol(arena, head), a, b);
}

static Atom *node3(Arena *arena, const char *head,
                   Atom *a, Atom *b, Atom *c) {
    Atom *elems[] = {atom_symbol(arena, head), a, b, c};
    return atom_expr(arena, elems, 4u);
}

static Atom *node4(Arena *arena, const char *head,
                   Atom *a, Atom *b, Atom *c, Atom *d) {
    Atom *elems[] = {atom_symbol(arena, head), a, b, c, d};
    return atom_expr(arena, elems, 5u);
}

static Atom *var(Arena *arena, int64_t index) {
    return node1(arena, "idx", atom_int(arena, index));
}

static void test_parameter_span(Arena *arena, const AbtSignature *signature) {
    Atom *parameters[257];
    for (unsigned index = 0u; index < 257u; index++)
        parameters[index] = atom_var_with_id(arena, "$parameter",
            var_id_from_base(10001u + index));
    const unsigned widths[] = {0u, 1u, 2u, 3u, 17u, 65u, 257u};
    for (unsigned trial = 0u; trial < sizeof(widths) / sizeof(*widths); trial++) {
        unsigned count = widths[trial];
        Atom *body = node3(arena, "SpanBody", var(arena, 0),
            node2(arena, "Pair", var(arena, count), var(arena, count + 3u)),
            node2(arena, "Lam", atom_symbol(arena, "T"),
                node2(arena, "Pair", var(arena, 0), var(arena, count + 1u))));
        Atom *reference = body;
        for (unsigned index = 0u; index < count; index++)
            reference = node2(arena, "Lam", atom_symbol(arena, "T"), reference);
        for (unsigned index = 0u; reference && index < count; index++)
            reference = abt_subst(signature, arena, 0u, parameters[index],
                reference->expr.elems[2]);
        Atom *actual = abt_subst_vars(signature, arena, parameters, count, body);
        CHECK(actual && reference && atom_eq(actual, reference),
              "parameter span agrees with successive binder elimination");
        /* Pop the same arguments from a borrowed application stack. The
         * free index in each image must survive all the other binders. */
        CettaMamPlace slots[257];
        Atom *nested = node2(arena, "Lam", var(arena, count),
            node3(arena, "Positions", var(arena, 0), var(arena, 1),
                  var(arena, count ? count : 1)));
        reference = nested;
        for (unsigned j = 0; j < count; ++j) {
            Atom *value = node2(arena, "Pair", parameters[j], var(arena, j));
            slots[count - j - 1] = (CettaMamPlace){(uintptr_t)value, 0};
            reference = node2(arena, "Lam", atom_symbol(arena, "T"), reference);
        }
        for (unsigned j = count; reference && j; --j)
            reference = abt_subst(signature, arena, 0, (Atom *)(uintptr_t)slots[j-1].syntax,
                                  reference->expr.elems[2]);
        actual = abt_instantiate_places(signature, arena, slots, count, nested);
        CHECK(actual && reference && atom_eq(actual, reference),
              "delayed arguments agree under a binder with successive substitution");
        if (count) {
            slots[0].context = 1;
            CHECK(!abt_instantiate_places(signature, arena, slots, count, nested),
                  "a place in another context cannot be read as a caller term");
        }
    }
    Atom *body = node3(arena, "Positions", var(arena, 0), var(arena, 1), var(arena, 2));
    CHECK(atom_eq(abt_subst_vars(signature, arena, parameters, 3u, body),
          node3(arena, "Positions", parameters[2], parameters[1], parameters[0])),
          "parameter span preserves outer-to-inner argument order");
    body = node2(arena, "Lam", atom_symbol(arena, "T"),
        node3(arena, "Positions", var(arena, 0), var(arena, 1), var(arena, 3)));
    CHECK(atom_eq(abt_subst_vars(signature, arena, parameters, 3u, body),
          node2(arena, "Lam", atom_symbol(arena, "T"),
            node3(arena, "Positions", var(arena, 0), parameters[2], parameters[0]))),
          "parameter span protects inner binders and lifts its position");
    CHECK(atom_eq(abt_subst_vars(signature, arena, parameters, 3u, var(arena, 5)),
          var(arena, 2)), "parameter span lowers outer indices by its full width");
    CHECK(atom_eq(abt_subst_vars(signature, arena, parameters, 2u,
          node1(arena, "quote", var(arena, 1))), node1(arena, "quote", parameters[0])),
          "parameter span retains lexical scope inside quotation");
    Atom *aliases[] = {parameters[0], parameters[0]};
    CHECK(atom_eq(abt_subst_vars(signature, arena, aliases, 2u,
          node2(arena, "Pair", var(arena, 0), var(arena, 1))),
          node2(arena, "Pair", parameters[0], parameters[0])),
          "parameter span preserves shared replacement variables");
    Atom *shared = node2(arena, "Pair", var(arena, 0), var(arena, 1));
    body = node3(arena, "Shared", shared, shared,
        node2(arena, "Lam", atom_symbol(arena, "T"), shared));
    Atom *actual = abt_subst_vars(signature, arena, parameters, 2u, body);
    CHECK(actual && actual->expr.elems[1] == actual->expr.elems[2] &&
          atom_eq(actual->expr.elems[3]->expr.elems[2],
              node2(arena, "Pair", var(arena, 0), parameters[1])),
          "parameter span shares one depth and separates another");
    CHECK(abt_subst_vars(signature, arena, NULL, 0u, body) == body,
          "empty parameter span leaves its body unchanged");
    CHECK(abt_subst_vars(signature, arena, NULL, 2u, body) == NULL,
          "parameter span rejects a missing vector");
    CHECK(abt_subst_vars(signature, arena, parameters, UINT64_C(1) << 63, body) == NULL,
          "parameter span rejects an unrepresentable binder count");
    Atom *invalid[] = {parameters[0], NULL};
    CHECK(abt_subst_vars(signature, arena, invalid, 2u, body) == NULL,
          "parameter span rejects a missing variable");
    invalid[1] = node1(arena, "readln!", atom_int(arena, 7));
    CHECK(abt_subst_vars(signature, arena, invalid, 2u, body) == NULL,
          "parameter span rejects argument data as a parameter variable");
    CHECK(abt_subst_vars(signature, arena, parameters, 2u, var(arena, -1)) == NULL,
          "parameter span rejects a negative index");
    CHECK(abt_subst_vars(signature, arena, parameters, 2u,
          node2(arena, "idx", atom_int(arena, 0), atom_int(arena, 1))) == NULL,
          "parameter span rejects a malformed index");
    Atom *cycle = node1(arena, "Cycle", atom_int(arena, 0));
    cycle->expr.elems[1] = cycle;
    cycle->structural_facts = 0u; /* changed by hand */
    CHECK(abt_subst_vars(signature, arena, parameters, 2u, cycle) == NULL,
          "parameter span rejects a cyclic body");
    AbtSignature unavailable = *signature;
    unavailable.in_term_binders = 1u;
    CHECK(abt_subst_vars(&unavailable, arena, parameters, 2u, body) == NULL,
          "parameter span keeps canonical signature admission");
}

static void test_default_signature_blob(Arena *arena) {
    AtomBlobStatus status = ATOM_BLOB_OK;
    Atom *equation = atom_blob_decode_single_ground(
        arena, ABT_DEFAULT_SIGNATURES_BLOB,
        ABT_DEFAULT_SIGNATURES_BLOB_LEN, &status);
    CHECK(status == ATOM_BLOB_OK && equation &&
              equation->kind == ATOM_EXPR && equation->expr.len == 3u &&
              atom_is_symbol(equation->expr.elems[0], "="),
          "default signature source decodes as one equation");

    Atom *decoded_set = equation && equation->kind == ATOM_EXPR &&
                        equation->expr.len == 3u
        ? equation->expr.elems[2] : NULL;
    Atom *native_set = abt_default_signature_set(arena);
    CHECK(decoded_set && native_set && atom_eq(decoded_set, native_set),
          "native default signature set is the decoded source atom");

    Atom *head = atom_symbol(arena, "__cetta_abt_default_signatures");
    Atom *capability = atom_symbol(arena, "AbtDefaultsV1");
    Atom *args[] = {capability};
    Atom *dispatched = abt_grounded_dispatch(arena, head, args, 1u);
    CHECK(dispatched && native_set && atom_eq(dispatched, native_set),
          "versioned native capability returns the decoded source atom");

    Atom *bad_capability = atom_symbol(arena, "AbtDefaultsV2");
    Atom *bad_args[] = {bad_capability};
    Atom *bad_call = atom_expr2(arena, head, bad_capability);
    Atom *bad_result = abt_grounded_dispatch(arena, head, bad_args, 1u);
    CHECK(bad_result && bad_result->kind == ATOM_EXPR &&
              bad_result->expr.len == 3u &&
              atom_is_symbol(bad_result->expr.elems[0], "Error") &&
              atom_eq(bad_result->expr.elems[1], bad_call) &&
              atom_is_symbol(bad_result->expr.elems[2],
                             "ABTInvalidDefaultSignatureCapability"),
          "wrong default-signature capability preserves culprit and context");

    Atom *arity_result = abt_grounded_dispatch(arena, head, NULL, 0u);
    Atom *arity_elems[] = {head};
    Atom *arity_call = atom_expr(arena, arity_elems, 1u);
    CHECK(arity_result && arity_result->kind == ATOM_EXPR &&
              arity_result->expr.len == 3u &&
              atom_is_symbol(arity_result->expr.elems[0], "Error") &&
              atom_eq(arity_result->expr.elems[1], arity_call) &&
              atom_is_symbol(arity_result->expr.elems[2],
                             "ABTIncorrectArity"),
          "default-signature arity error preserves culprit and context");

    unsigned char *corrupt = cetta_malloc(
        (size_t)ABT_DEFAULT_SIGNATURES_BLOB_LEN);
    memcpy(corrupt, ABT_DEFAULT_SIGNATURES_BLOB,
           (size_t)ABT_DEFAULT_SIGNATURES_BLOB_LEN);
    corrupt[0] ^= 0xffu;
    CHECK(atom_blob_decode_single_ground(
              arena, corrupt, ABT_DEFAULT_SIGNATURES_BLOB_LEN, &status) ==
              NULL && status == ATOM_BLOB_BAD_MAGIC,
          "corrupt default signature blob magic fails closed");
    free(corrupt);

    CHECK(atom_blob_decode_single_ground(
              arena, ABT_DEFAULT_SIGNATURES_BLOB,
              ABT_DEFAULT_SIGNATURES_BLOB_LEN - 1u, &status) == NULL &&
              status == ATOM_BLOB_TRUNCATED,
          "truncated default signature blob fails closed");
}

static void check_atom_eq(const char *label, Atom *actual, Atom *expected) {
    checks++;
    if (!actual || !expected || !atom_eq(actual, expected)) {
        fprintf(stderr, "FAIL: %s\n", label);
        if (actual) {
            fputs("  actual:   ", stderr);
            atom_print(actual, stderr);
            fputc('\n', stderr);
        }
        failures++;
    }
}

static Atom *make_signature_decl(Arena *arena, const char *head,
                                 Atom *fields, Atom *binding_decl) {
    return node3(arena, "AbtSignature", atom_symbol(arena, head),
                 fields, binding_decl);
}

static void test_signature_admission(Arena *arena) {
    AbtSignature signature;
    abt_signature_init(&signature);
    CHECK(abt_signature_add_defaults(&signature, arena),
          "default ABT signature admitted");

    const AbtSignatureEntry *pi = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "Pi"), 2u);
    const AbtSignatureEntry *lam = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "Lam"), 2u);
    const AbtSignatureEntry *intrinsic_lam = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "Lam"), 1u);
    const AbtSignatureEntry *sigma = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "Sigma"), 2u);
    const AbtSignatureEntry *app = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "App"), 2u);
    const AbtSignatureEntry *chain = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "ABTChainV1"), 2u);
    const AbtSignatureEntry *pattern_var = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "ABTPatternVarV1"), 1u);
    const AbtSignatureEntry *let_scope = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "ABTLetScopeV1"), 1u);
    const AbtSignatureEntry *let_term = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "ABTLetV1"), 3u);
    CHECK(pi && pi->depths[0] == 0u && pi->depths[1] == 1u,
          "Pi codomain binds once");
    CHECK(lam && lam->depths[0] == 0u && lam->depths[1] == 1u,
          "Lam body binds once");
    CHECK(intrinsic_lam && intrinsic_lam->depths[0] == 1u,
          "intrinsic Lam body binds once");
    CHECK(sigma && sigma->depths[0] == 0u && sigma->depths[1] == 1u,
          "Sigma codomain binds once");
    CHECK(app && app->depths[0] == 0u && app->depths[1] == 0u,
          "App fields do not bind");
    CHECK(chain && chain->depths[0] == 0u && chain->depths[1] == 1u,
          "Prime canonical chain body binds once");
    CHECK(pattern_var && pattern_var->depths[0] == 0u,
          "Prime canonical let pattern slots do not bind");
    CHECK(let_scope && let_scope->depths[0] == 1u,
          "Prime canonical let scope binds once");
    CHECK(let_term && let_term->depths[0] == 0u &&
              let_term->depths[1] == 0u && let_term->depths[2] == 0u,
          "Prime canonical let delegates binding to unary scope nodes");

    Atom *canonical_let = node3(
        arena, "ABTLetV1",
        node1(arena, "ABTPatternVarV1", atom_int(arena, 0)),
        atom_symbol(arena, "source"),
        node1(arena, "ABTLetScopeV1", var(arena, 0)));
    CHECK(abt_scope_check(&signature, 0u, canonical_let),
          "Prime canonical let is closed through its declared unary scope");
    abt_signature_free(&signature);

    Atom *fields = node2(arena, "Fields", atom_symbol(arena, "type"),
                         atom_symbol(arena, "body"));
    Atom *dependent_decl = make_signature_decl(
        arena, "Dependent", fields,
        node2(arena, "BindPi", atom_symbol(arena, "type"),
              atom_symbol(arena, "body")));
    abt_signature_init(&signature);
    CHECK(abt_signature_add_decl(&signature, dependent_decl),
          "package BindPi signature admitted");
    const AbtSignatureEntry *dependent = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "Dependent"), 2u);
    CHECK(dependent && dependent->depths[0] == 0u &&
              dependent->depths[1] == 1u,
          "package BindPi preserves domain and codomain depths");
    abt_signature_free(&signature);

    Atom *unknown_bind1_decl = make_signature_decl(
        arena, "BadBind1", fields,
        node1(arena, "Bind1", atom_symbol(arena, "missing")));
    abt_signature_init(&signature);
    CHECK(!abt_signature_add_decl(&signature, unknown_bind1_decl) &&
              signature.len == 0u,
          "Bind1 undeclared field fails closed");
    abt_signature_free(&signature);

    Atom *decl = make_signature_decl(
        arena, "Forall", fields,
        node1(arena, "Bind1", atom_symbol(arena, "body")));
    Atom *set = node1(arena, "AbtSignatures", decl);
    abt_signature_init(&signature);
    CHECK(abt_signature_add_set(&signature, set),
          "package Bind1 signature admitted");
    const AbtSignatureEntry *forall_entry = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "Forall"), 2u);
    CHECK(forall_entry && forall_entry->depths[0] == 0u &&
              forall_entry->depths[1] == 1u,
          "package Bind1 has declared depth");
    abt_signature_free(&signature);

    Atom *generated_field0 = node1(arena, "Hole", atom_int(arena, 0));
    Atom *generated_field1 = node1(arena, "Hole", atom_int(arena, 1));
    Atom *generated_fields = node2(
        arena, "Fields", generated_field0, generated_field1);
    Atom *generated_bfield0 = node2(
        arena, "BField", generated_field0, atom_int(arena, 0));
    Atom *generated_bfield1 = node2(
        arena, "BField", generated_field1, atom_int(arena, 2));
    Atom *generated_bfields = node2(
        arena, "BCons", generated_bfield0,
        node2(arena, "BCons", generated_bfield1,
              atom_symbol(arena, "BNil")));
    Atom *generated_decl = make_signature_decl(
        arena, "ScopedPair", generated_fields,
        node1(arena, "BindFields", generated_bfields));
    abt_signature_init(&signature);
    CHECK(abt_signature_add_decl(&signature, generated_decl),
          "structured generated fields admitted");
    const AbtSignatureEntry *scoped_pair = abt_signature_lookup(
        &signature, symbol_intern_cstr(g_symbols, "ScopedPair"), 2u);
    CHECK(scoped_pair && scoped_pair->depths[0] == 0u &&
              scoped_pair->depths[1] == 2u,
          "structured fields preserve generated depths without invented names");
    abt_signature_free(&signature);

    Atom *bad_generated_bfield = node2(
        arena, "BField", generated_field0, atom_int(arena, -1));
    Atom *bad_generated_bfields = node2(
        arena, "BCons", bad_generated_bfield, atom_symbol(arena, "BNil"));
    Atom *bad_generated_decl = make_signature_decl(
        arena, "BadDepth", node1(arena, "Fields", generated_field0),
        node1(arena, "BindFields", bad_generated_bfields));
    abt_signature_init(&signature);
    CHECK(!abt_signature_add_decl(&signature, bad_generated_decl) &&
              signature.len == 0u,
          "negative generated field depth fails closed");
    abt_signature_free(&signature);

    Atom *duplicate_fields = node2(
        arena, "Fields", atom_symbol(arena, "body"),
        atom_symbol(arena, "body"));
    Atom *duplicate_decl = make_signature_decl(
        arena, "BadDuplicate", duplicate_fields, atom_symbol(arena, "Bind0"));
    abt_signature_init(&signature);
    CHECK(!abt_signature_add_decl(&signature, duplicate_decl) &&
              signature.len == 0u,
          "duplicate fields fail closed");
    abt_signature_free(&signature);

    Atom *bfield = node2(arena, "BField", atom_symbol(arena, "type"),
                         atom_int(arena, 0));
    Atom *blist = node2(arena, "BCons", bfield, atom_symbol(arena, "BNil"));
    Atom *incomplete_decl = make_signature_decl(
        arena, "BadIncomplete", fields, node1(arena, "BindFields", blist));
    abt_signature_init(&signature);
    CHECK(!abt_signature_add_decl(&signature, incomplete_decl) &&
              signature.len == 0u,
          "incomplete BindFields fails closed");
    abt_signature_free(&signature);

    Atom *decl_a = make_signature_decl(
        arena, "DuplicateHead", fields, atom_symbol(arena, "Bind0"));
    Atom *decl_b = make_signature_decl(
        arena, "DuplicateHead", fields, atom_symbol(arena, "Bind0"));
    Atom *duplicate_set = node2(arena, "AbtSignatures", decl_a, decl_b);
    abt_signature_init(&signature);
    CHECK(!abt_signature_add_set(&signature, duplicate_set) &&
              signature.len == 0u,
          "signature-set failure rolls back all declarations");
    abt_signature_free(&signature);
}

static void test_shift_and_substitution(Arena *arena,
                                        const AbtSignature *signature) {
    Atom *type = atom_symbol(arena, "A");

    check_atom_eq(
        "shift at cutoff",
        abt_shift(signature, arena, 1, 0u, var(arena, 0)),
        var(arena, 1));

    Atom *lam_term = node2(
        arena, "Lam", type,
        node2(arena, "App", var(arena, 1), var(arena, 0)));
    Atom *lam_shifted = node2(
        arena, "Lam", type,
        node2(arena, "App", var(arena, 2), var(arena, 0)));
    check_atom_eq("shift respects Lam binder",
                  abt_shift(signature, arena, 1, 0u, lam_term), lam_shifted);

    Atom *pi_term = node2(arena, "Pi", type, var(arena, 0));
    check_atom_eq("shift respects Pi binder",
                  abt_shift(signature, arena, 1, 0u, pi_term), pi_term);
    CHECK(abt_shift(signature, arena, 1, 0u, pi_term) == pi_term,
          "no-op shift preserves the original closed term pointer");

    Atom *below_cutoff = var(arena, 0);
    CHECK(abt_shift(signature, arena, 1, 1u, below_cutoff) == below_cutoff,
          "shift below cutoff preserves the original variable pointer");
    CHECK(abt_shift(signature, arena, 0, 0u, lam_term) == lam_term,
          "zero shift preserves the original term pointer");

    check_atom_eq(
        "negative shift removes one unused outer level",
        abt_shift(signature, arena, -1, 0u, var(arena, 1)),
        var(arena, 0));
    CHECK(abt_shift(signature, arena, -1, 0u, var(arena, 0)) == NULL,
          "negative shift rejects a referenced removed level");
    CHECK(abt_shift(
              signature, arena, -1, 0u,
              node2(arena, "Lam", type, var(arena, 1))) == NULL,
          "negative shift rejects capture beneath a binder");
    check_atom_eq(
        "negative shift preserves a remaining outer level beneath a binder",
        abt_shift(
            signature, arena, -1, 0u,
            node2(arena, "Lam", type, var(arena, 2))),
        node2(arena, "Lam", type, var(arena, 1)));

    Atom *app_term = node2(
        arena, "App", atom_symbol(arena, "f"), var(arena, 0));
    Atom *app_shifted = node2(
        arena, "App", atom_symbol(arena, "f"), var(arena, 1));
    check_atom_eq("App argument remains nonbinding",
                  abt_shift(signature, arena, 1, 0u, app_term), app_shifted);

    Atom *args_term = node2(
        arena, "ArgsCons", var(arena, 0), atom_symbol(arena, "ArgsNil"));
    Atom *args_shifted = node2(
        arena, "ArgsCons", var(arena, 1), atom_symbol(arena, "ArgsNil"));
    check_atom_eq("ArgsCons child remains nonbinding",
                  abt_shift(signature, arena, 1, 0u, args_term), args_shifted);

    Atom *case_term = node2(
        arena, "Case", atom_symbol(arena, "C"), var(arena, 0));
    Atom *case_shifted = node2(
        arena, "Case", atom_symbol(arena, "C"), var(arena, 1));
    check_atom_eq("Case body follows waist depth zero",
                  abt_shift(signature, arena, 1, 0u, case_term), case_shifted);

    Atom *subst_capture_probe = node2(
        arena, "Lam", type,
        node2(arena, "App", var(arena, 1), var(arena, 0)));
    check_atom_eq(
        "substitution lifts replacement under binder",
        abt_subst(signature, arena, 0u, var(arena, 0), subst_capture_probe),
        subst_capture_probe);

    check_atom_eq(
        "substitution decrements higher indices",
        abt_subst(signature, arena, 0u, atom_symbol(arena, "z"),
                  var(arena, 2)),
        var(arena, 1));

    Atom *shared = node2(
        arena, "App", var(arena, 0), atom_symbol(arena, "tail"));
    Atom *shared_twice = node2(arena, "App", shared, shared);
    Atom *shared_result = abt_subst(
        signature, arena, 0u, atom_symbol(arena, "z"), shared_twice);
    CHECK(shared_result && shared_result->kind == ATOM_EXPR &&
              shared_result->expr.elems[1] == shared_result->expr.elems[2],
          "changed shared subterms are rebuilt once per depth");

    Atom *depth_shared = var(arena, 0);
    Atom *depth_sensitive = node2(
        arena, "App", depth_shared,
        node2(arena, "Lam", type, depth_shared));
    Atom *depth_expected = node2(
        arena, "App", var(arena, 1),
        node2(arena, "Lam", type, var(arena, 0)));
    check_atom_eq(
        "shared subterms at different binder depths are not conflated",
        abt_shift(signature, arena, 1, 0u, depth_sensitive),
        depth_expected);

    /* Revisit both depths after both the traversal and overflow tables
     * have grown. Each copy of the input DAG uses the very same nodes. */
    Atom *row = depth_shared;
    Atom *z = atom_symbol(arena, "z");
    Atom *sealed = node1(arena, "quote", depth_shared);
    Atom *drop = node1(arena, "unquote", sealed);
    Atom *mixed = node4(arena, "Rows", sealed, drop, sealed, drop);
    Atom *opened = node1(arena, "unquote", node1(arena, "quote", z));
    check_atom_eq("shared quotations stay sealed except at a dropped reference",
        abt_subst_sealed(signature, arena, 0, z, mixed),
        node4(arena, "Rows", sealed, opened, sealed, opened));

    Atom *replaced = z;
    for (unsigned i = 0; i < 80; ++i) {
        row = node2(arena, "Pair", depth_shared, row);
        replaced = node2(arena, "Pair", z, replaced);
    }
    Atom *many = node4(arena, "Rows", row, node2(arena, "Lam", type, row),
                       row, node2(arena, "Lam", type, row));
    Atom *edited = abt_subst(signature, arena, 0, z, many);
    CHECK(edited && atom_eq(edited->expr.elems[1], replaced) &&
          edited->expr.elems[1] == edited->expr.elems[3],
          "the first depth still shares its changed image after visiting a second depth");
    CHECK(edited && edited->expr.elems[2]->expr.elems[2] == row &&
          edited->expr.elems[4]->expr.elems[2] == row,
          "the nested occurrences stay bound after both revisits");
}

static void test_locally_nameless_seams(Arena *arena,
                                        const AbtSignature *signature) {
    Atom *type = atom_symbol(arena, "A");
    Atom *x = atom_symbol(arena, "x");
    Atom *y = atom_symbol(arena, "y");
    Atom *x_body = node2(
        arena, "App", x, node2(arena, "Lam", type, x));
    Atom *y_body = node2(
        arena, "App", y, node2(arena, "Lam", type, y));
    Atom *closed = node2(
        arena, "App", var(arena, 0),
        node2(arena, "Lam", type, var(arena, 1)));

    Atom *closed_x = abt_close(signature, arena, x, x_body);
    Atom *closed_y = abt_close(signature, arena, y, y_body);
    check_atom_eq("close accounts for nested binders", closed_x, closed);
    CHECK(abt_alpha_eq(closed_x, closed_y),
          "alpha-renamed named syntax forms close identically");
    check_atom_eq("open inverts close on locally closed body",
                  abt_open(signature, arena, x, closed_x), x_body);
    CHECK(abt_open(signature, arena, x, x_body) == x_body,
          "open without a matching index preserves the original pointer");
    CHECK(abt_open(
              signature, arena, var(arena, 0),
              node2(arena, "Lam", type, var(arena, 1))) == NULL,
          "open rejects a loose replacement that would be captured");
    CHECK(abt_close(signature, arena, var(arena, 0), x_body) == NULL,
          "close rejects a loose canonical name");

    Atom *free_x = node1(arena, "Free", x);
    Atom *free_body = node2(
        arena, "App", free_x, node2(arena, "Lam", type, free_x));
    Atom *structured_closed = abt_close(
        signature, arena, free_x, free_body);
    check_atom_eq("close accepts a structured free-name wrapper",
                  structured_closed, closed);
    check_atom_eq("open restores a structured free-name wrapper",
                  abt_open(signature, arena, free_x, structured_closed),
                  free_body);

    Atom *named_x = node1(arena, "quote", atom_string(arena, "x"));
    Atom *named_y = node1(arena, "quote", atom_string(arena, "y"));
    Atom *named_body = node2(
        arena, "App", named_x, node2(arena, "Lam", type, named_x));
    check_atom_eq("bind admits an explicit quoted-string name",
                  abt_bind(signature, arena, named_x, named_body), closed);
    check_atom_eq("open restores an explicit quoted-string name",
                  abt_open(signature, arena, named_x, closed), named_body);
    check_atom_eq("generated name spellings erase alpha-invariantly",
                  abt_bind(signature, arena, named_y,
                           node2(arena, "App", named_y,
                                 node2(arena, "Lam", type, named_y))),
                  closed);
    check_atom_eq("bind shifts pre-existing loose indices before closing",
                  abt_bind(signature, arena, named_x,
                           node2(arena, "App", var(arena, 0), named_x)),
                  node2(arena, "App", var(arena, 1), var(arena, 0)));
    check_atom_eq("bind preserves a different generated syntax name",
                  abt_bind(signature, arena, named_x,
                           node2(arena, "App", named_y, named_x)),
                  node2(arena, "App", named_y, var(arena, 0)));

    Atom *mm_ph = node1(arena, "quote",
                        node1(arena, "mm-var", atom_string(arena, "ph")));
    Atom *quoted_body = node2(
        arena, "App", mm_ph, node2(arena, "Lam", type, mm_ph));
    check_atom_eq("bind admits an explicit quoted structural name",
                  abt_bind(signature, arena, mm_ph, quoted_body), closed);
    check_atom_eq("open restores an explicit quoted structural name",
                  abt_open(signature, arena, mm_ph, closed), quoted_body);

    Atom *quoted_loose = node1(arena, "quote", var(arena, 99));
    check_atom_eq("shift traverses quotation without adding a binder",
                  abt_shift(signature, arena, 1, 0u, quoted_loose),
                  node1(arena, "quote", var(arena, 100)));
    check_atom_eq("substitution traverses quoted templates",
                  abt_subst(signature, arena, 0u, atom_symbol(arena, "z"),
                            node1(arena, "quote", var(arena, 0))),
                  node1(arena, "quote", atom_symbol(arena, "z")));
    CHECK(!abt_scope_check(signature, 0u, quoted_loose),
          "quotation cannot hide a loose object variable");
    CHECK(abt_scope_check(signature, 100u, quoted_loose),
          "a quoted variable can refer to its surrounding context");
    Atom *quoted_matcher_var = node1(arena, "quote", atom_var(arena, "x"));
    CHECK(abt_shift(signature, arena, 1, 0u, quoted_matcher_var) ==
              quoted_matcher_var,
          "matcher metavariables are distinct from object indices during shifting");
    CHECK(abt_scope_check(signature, 0u, quoted_matcher_var),
          "matcher variables inside ordinary quoted code do not become object indices");
    CHECK(abt_alpha_eq(quoted_matcher_var, quoted_matcher_var),
          "ordinary open quoted code remains structurally comparable");
    CHECK(abt_bind(signature, arena, quoted_matcher_var, x_body) == NULL,
          "an open quote remains inadmissible as a persistent binder key");
    CHECK(abt_scope_check(signature, 0u, named_x),
          "quoted-string data is closed canonical ABT");
    CHECK(abt_bind(signature, arena, var(arena, 0), x_body) == NULL,
          "bind rejects a loose canonical index as a name");

    Atom *open_key = node1(arena, "G", var(arena, 0));
    Atom *under = node2(arena, "Lam", open_key,
        node2(arena, "Pair", open_key, node1(arena, "G", var(arena, 1))));
    Atom *abstracted = abt_abstract_at(signature, arena, 1, open_key, under);
    check_atom_eq("the same syntax below a binder can denote a different subterm",
                  abstracted, node2(arena, "Lam", var(arena, 0),
                      node2(arena, "Pair", open_key, var(arena, 1))));
    check_atom_eq("instantiating the lifted occurrence restores the source",
                  abt_subst(signature, arena, 0, open_key, abstracted), under);
    check_atom_eq("a variable key cannot capture a local index",
                  abt_abstract_at(signature, arena, 2, var(arena, 0),
                      node2(arena, "Lam", var(arena, 1), var(arena, 0))),
                  node2(arena, "Lam", var(arena, 2), var(arena, 0)));
    check_atom_eq("abstraction keeps a constructor label in operator position",
                  abt_abstract_at(signature, arena, 1, atom_symbol(arena, "G"), open_key),
                  node1(arena, "G", var(arena, 1)));
    CHECK(!abt_abstract_at(signature, arena, 0, open_key, type) &&
          !abt_abstract_at(signature, arena, 0, type, open_key),
          "both operands of abstraction must fit the ambient context");

    Atom *mixed = node2(arena, "App", x, var(arena, 0));
    Atom *mixed_closed = node2(arena, "App", var(arena, 0), var(arena, 0));
    check_atom_eq("close distinguishes a free spelling from a bound index",
                  abt_close(signature, arena, x, mixed), mixed_closed);

    CHECK(abt_scope_check(
              signature, 0u, node2(arena, "Lam", type, var(arena, 0))),
          "scope check accepts a bound variable");
    CHECK(!abt_scope_check(
              signature, 0u, node2(arena, "Lam", type, var(arena, 1))),
          "scope check rejects a loose variable");
    CHECK(!abt_scope_check(signature, 0u,
                           node1(arena, "idx", atom_symbol(arena, "bad"))),
          "scope check rejects malformed idx syntax");
    CHECK(!abt_alpha_eq(
              node1(arena, "idx", atom_symbol(arena, "bad")),
              node1(arena, "idx", atom_symbol(arena, "bad"))),
          "alpha equality rejects malformed idx syntax");

    /* Canonical counterpart of rho capture avoidance: substituting an outer
       receive variable beneath an inner receive must not capture a free name
       carried by the payload.  The nameful rho implementation remains
       independently covered by its reduction golden. */
    AbtSignature rho_signature;
    abt_signature_init(&rho_signature);
    Atom *rho_fields = node2(
        arena, "Fields", atom_symbol(arena, "channel"),
        atom_symbol(arena, "body"));
    Atom *rho_decl = make_signature_decl(
        arena, "RhoRecv", rho_fields,
        node1(arena, "Bind1", atom_symbol(arena, "body")));
    CHECK(abt_signature_add_decl(&rho_signature, rho_decl),
          "rho receive binding signature admitted");
    Atom *channel = node1(arena, "RhoQuote", atom_symbol(arena, "RhoNil"));
    Atom *rho_body = node2(
        arena, "RhoRecv", channel, node1(arena, "RhoDrop", var(arena, 1)));
    Atom *free_payload = node1(arena, "Free", atom_symbol(arena, "x"));
    Atom *rho_expected = node2(
        arena, "RhoRecv", channel, node1(
            arena, "RhoDrop", node1(arena, "Free", atom_symbol(arena, "x"))));
    check_atom_eq(
        "rho canonical substitution preserves a free same-spelling name",
        abt_subst(&rho_signature, arena, 0u, free_payload, rho_body),
        rho_expected);
    abt_signature_free(&rho_signature);
}

static void test_named_readback(Arena *arena,
                                const AbtSignature *signature) {
    Atom *type = atom_symbol(arena, "A");
    Atom *a0 = atom_symbol(arena, "a0");
    Atom *a1 = atom_symbol(arena, "a1");
    Atom *simple = node2(arena, "Lam", type, var(arena, 0));
    Atom *simple_syntax = node4(
        arena, "ABTBind", atom_symbol(arena, "Lam"),
        node1(arena, "Binders", a0), type, a0);
    check_atom_eq("named readback prints a canonical lambda",
                  abt_print(signature, arena, simple), simple_syntax);
    check_atom_eq("named parsing inverts a canonical lambda readback",
                  abt_parse(signature, arena, simple_syntax), simple);

    Atom *nested = node2(
        arena, "Lam", type,
        node2(arena, "Lam", type,
              node2(arena, "App", var(arena, 1), var(arena, 0))));
    Atom *nested_syntax = node4(
        arena, "ABTBind", atom_symbol(arena, "Lam"),
        node1(arena, "Binders", a0), type,
        node4(arena, "ABTBind", atom_symbol(arena, "Lam"),
              node1(arena, "Binders", a1), type,
              node2(arena, "App", a0, a1)));
    check_atom_eq("named readback converts indices to absolute levels",
                  abt_print(signature, arena, nested), nested_syntax);
    check_atom_eq("nested named readback round-trips",
                  abt_parse(signature, arena, nested_syntax), nested);

    Atom *collision = node2(
        arena, "Lam", type, node2(arena, "App", var(arena, 0), a0));
    Atom *collision_syntax = node4(
        arena, "ABTBind", atom_symbol(arena, "Lam"),
        node1(arena, "Binders", a1), type,
        node2(arena, "App", a1, a0));
    check_atom_eq("named readback avoids capturing a free generated name",
                  abt_print(signature, arena, collision), collision_syntax);
    check_atom_eq("capture-free generated names round-trip",
                  abt_parse(signature, arena, collision_syntax), collision);

    Atom *x = atom_symbol(arena, "x");
    Atom *y = atom_symbol(arena, "y");
    Atom *alpha_syntax = node4(
        arena, "ABTBind", atom_symbol(arena, "Lam"),
        node1(arena, "Binders", x), type, x);
    check_atom_eq("named parsing quotients alpha-renamed binders",
                  abt_parse(signature, arena, alpha_syntax), simple);
    Atom *shadow_syntax = node4(
        arena, "ABTBind", atom_symbol(arena, "Lam"),
        node1(arena, "Binders", x), type,
        node4(arena, "ABTBind", atom_symbol(arena, "Lam"),
              node1(arena, "Binders", y), type,
              node2(arena, "App", x, y)));
    check_atom_eq("named parsing resolves lexical scope innermost-first",
                  abt_parse(signature, arena, shadow_syntax), nested);

    Atom *named_x = node1(arena, "quote", atom_string(arena, "arg-1"));
    Atom *named_syntax = node4(
        arena, "ABTBind", atom_symbol(arena, "Lam"),
        node1(arena, "Binders", named_x), type, named_x);
    check_atom_eq("named parsing accepts quoted-string identities",
                  abt_parse(signature, arena, named_syntax), simple);

    Atom *mm_ph = node1(arena, "quote",
                        node1(arena, "mm-var", atom_string(arena, "ph")));
    Atom *quoted_syntax = node4(
        arena, "ABTBind", atom_symbol(arena, "Lam"),
        node1(arena, "Binders", mm_ph), type, mm_ph);
    check_atom_eq("named parsing accepts quoted structural identities",
                  abt_parse(signature, arena, quoted_syntax), simple);
    Atom *mm_ps = node1(arena, "quote",
                        node1(arena, "mm-var", atom_string(arena, "ps")));
    Atom *quoted_distinct = node4(
        arena, "ABTBind", atom_symbol(arena, "Lam"),
        node1(arena, "Binders", mm_ph), type, mm_ps);
    check_atom_eq("distinct quoted names remain distinct constants",
                  abt_parse(signature, arena, quoted_distinct),
                  node2(arena, "Lam", type, mm_ps));
    Atom *raw_compound = node1(
        arena, "mm-var", atom_string(arena, "ph"));
    CHECK(abt_parse(
              signature, arena,
              node4(arena, "ABTBind", atom_symbol(arena, "Lam"),
                    node1(arena, "Binders", raw_compound), type,
                    raw_compound)) == NULL,
          "unquoted compound binder names fail closed");
    check_atom_eq("unbound quoted-string data crosses canonicalization unchanged",
                  abt_parse(signature, arena, named_x), named_x);

    AbtSignature scoped_signature;
    abt_signature_init(&scoped_signature);
    CHECK(abt_signature_add_defaults(&scoped_signature, arena),
          "readback test defaults admitted");
    Atom *field0 = node1(arena, "Hole", atom_int(arena, 0));
    Atom *field1 = node1(arena, "Hole", atom_int(arena, 1));
    Atom *fields = node2(arena, "Fields", field0, field1);
    Atom *bindings = node2(
        arena, "BCons", node2(arena, "BField", field0, atom_int(arena, 0)),
        node2(arena, "BCons",
              node2(arena, "BField", field1, atom_int(arena, 2)),
              atom_symbol(arena, "BNil")));
    CHECK(abt_signature_add_decl(
              &scoped_signature,
              make_signature_decl(
                  arena, "ScopedPair", fields,
                  node1(arena, "BindFields", bindings))),
          "depth-two readback signature admitted");
    Atom *scoped = node2(
        arena, "ScopedPair", atom_symbol(arena, "payload"),
        node2(arena, "App", var(arena, 1), var(arena, 0)));
    Atom *scoped_syntax = node4(
        arena, "ABTBind", atom_symbol(arena, "ScopedPair"),
        node2(arena, "Binders", a0, a1),
        atom_symbol(arena, "payload"), node2(arena, "App", a0, a1));
    check_atom_eq("named readback preserves arbitrary declared depths",
                  abt_print(&scoped_signature, arena, scoped), scoped_syntax);
    check_atom_eq("depth-two named readback round-trips",
                  abt_parse(&scoped_signature, arena, scoped_syntax), scoped);
    Atom *duplicate_syntax = node4(
        arena, "ABTBind", atom_symbol(arena, "ScopedPair"),
        node2(arena, "Binders", x, x), atom_symbol(arena, "payload"),
        node2(arena, "App", x, x));
    CHECK(abt_parse(&scoped_signature, arena, duplicate_syntax) == NULL,
          "duplicate binders fail closed");
    Atom *duplicate_quoted_syntax = node4(
        arena, "ABTBind", atom_symbol(arena, "ScopedPair"),
        node2(arena, "Binders", mm_ph, mm_ph),
        atom_symbol(arena, "payload"), node2(arena, "App", mm_ph, mm_ph));
    CHECK(abt_parse(
              &scoped_signature, arena, duplicate_quoted_syntax) == NULL,
          "structurally duplicate quoted binders fail closed");
    abt_signature_free(&scoped_signature);

    CHECK(abt_parse(signature, arena, node2(arena, "Lam", type, x)) == NULL,
          "known binding constructors require an explicit syntax binder");
    CHECK(abt_parse(signature, arena, var(arena, 0)) == NULL,
          "named parsing rejects embedded canonical indices");
    Atom *plain = node2(
        arena, "App", atom_symbol(arena, "f"), atom_symbol(arena, "z"));
    CHECK(abt_print(signature, arena, plain) == plain,
          "readback preserves an unchanged nonbinding pointer");
    CHECK(abt_parse(signature, arena, plain) == plain,
          "named parsing preserves an unchanged nonbinding pointer");
    CHECK(abt_print(signature, arena, var(arena, 0)) == NULL,
          "readback rejects a loose canonical variable");
    CHECK(abt_parse(
              signature, arena,
              node3(arena, "ABTBind", atom_symbol(arena, "Missing"),
                    node1(arena, "Binders", x), x)) == NULL,
          "unknown binding presentations fail closed");
    CHECK(abt_print(
              signature, arena,
              node3(arena, "ABTBind", atom_symbol(arena, "Missing"),
                    node1(arena, "Binders", x), x)) == NULL,
          "readback rejects its reserved presentation marker");
    Atom *cycle = node1(arena, "Loop", atom_symbol(arena, "seed"));
    cycle->expr.elems[1] = cycle;
    cycle->structural_facts = 0u; /* changed by hand */
    CHECK(abt_parse(signature, arena, cycle) == NULL,
          "named parsing rejects a cyclic atom graph");
    size_t before = arena->live_bytes;
    CHECK(abt_parse_or_scoped(signature, arena, plain, NULL) == plain &&
          arena->live_bytes == before,
          "matching plain data allocates no new syntax in the caller arena");
    CHECK(abt_parse_or_scoped(signature, arena, nested, NULL) == nested &&
          arena->live_bytes == before,
          "matching a canonical nested binder retains the same term");
    CHECK(abt_alpha_eq(abt_parse_or_scoped(signature, arena, nested_syntax, NULL), nested),
          "matching named syntax opens the binder before the scope fallback");
    Atom *hidden = node2(arena, "Pair", x, simple_syntax);
    CHECK(abt_alpha_eq(abt_parse_or_scoped(signature, arena, hidden, NULL),
                       node2(arena, "Pair", x, simple)),
          "matching resolves notation below an ordinary constructor");
    CHECK(!abt_parse_or_scoped(signature, arena, node1(arena, "Body", var(arena, 0)), NULL),
          "matching rejects a free index in an ordinary constructor");
    CHECK(!abt_parse_or_scoped(signature, arena, cycle, NULL),
          "matching rejects cycles under either reading");
}

static void test_operator_position(Arena *arena, const AbtSignature *signature) {
    Atom *a = atom_symbol(arena, "A");
    Atom *x = atom_symbol(arena, "x");
    Atom *arg = atom_symbol(arena, "arg");
    Atom *use = atom_expr2(arena, var(arena, 0), arg);
    Atom *body = node2(arena, "Lam", a, use);
    Atom *named = node4(arena, "ABTBind", atom_symbol(arena, "Lam"),
                        node1(arena, "Binders", x), a, atom_expr2(arena, x, arg));
    check_atom_eq("the head is a bound occurrence", abt_parse(signature, arena, named), body);
    check_atom_eq("a printed operator keeps its binder",
                  abt_parse(signature, arena, abt_print(signature, arena, body)), body);
    Atom *free_head = node2(arena, "Lam", a, node1(arena, "a0", var(arena, 0)));
    check_atom_eq("a free operator is not captured",
                  abt_parse(signature, arena, abt_print(signature, arena, free_head)), free_head);
    check_atom_eq("substitution reaches operator position",
                  abt_subst(signature, arena, 0, x, use), atom_expr2(arena, x, arg));

    check_atom_eq("closing reaches operator position",
                  abt_close(signature, arena, x, node2(arena, "Lam", a, atom_expr2(arena, x, arg))),
                  node2(arena, "Lam", a, atom_expr2(arena, var(arena, 1), arg)));
    /* As a use of the name, the head would lose what it binds. */
    Atom *lam = atom_symbol(arena, "Lam"), *identity = node2(arena, "Lam", a, var(arena, 0));
    check_atom_eq("a declared binder is no use of its name",
                  abt_bind(signature, arena, lam, node2(arena, "Pair", lam, identity)),
                  node2(arena, "Pair", var(arena, 0), identity));

    /* Nest applications on the left. Checking just the operands misses
     * the loose variable; visiting the operator twice doubles each level. */
    Atom *spine = use;
    for (unsigned i = 0; i < 128; i++) spine = atom_expr2(arena, spine, arg);
    CHECK(!abt_scope_check(signature, 0, spine), "loose index under a compound head");
    Atom *closed = node2(arena, "Lam", a, spine);
    CHECK(abt_scope_check(signature, 0, closed), "compound head under a binder");
    CHECK(abt_shift(signature, arena, 1, 0, closed) == closed, "closed head shift is unchanged");
    CHECK(abt_alpha_eq(abt_parse(signature, arena, abt_print(signature, arena, closed)), closed),
          "compound head is preserved by named readback");
    Atom *cycle = atom_expr2(arena, x, arg);
    cycle->expr.elems[0] = cycle;
    cycle->structural_facts = 0u; /* changed by hand */
    CHECK(!abt_scope_check(signature, 0, cycle), "cyclic operator is not a finite term");
    CHECK(!abt_parse(signature, arena, cycle), "cyclic operator has no named parse");
}

/* Whether a term is in scope depends on the term and the signature alone:
 * not on an earlier question, nor on what its storage held before, nor on
 * how it was put together. */
static void test_scope_dependencies(Arena *arena, const AbtSignature *signature) {
    AbtSignature other;
    abt_signature_init(&other);
    abt_signature_add_fixed(&other, symbol_intern_cstr(g_symbols, "Lam"), 2u,
                            (const uint32_t[]){0u, 2u});
    Atom *y = atom_symbol(arena, "y"), *loose = var(arena, 1);
    Atom *term = node2(arena, "Lam", y, loose);
    CHECK(!abt_scope_check(signature, 0u, term) && abt_scope_check(&other, 0u, term) &&
          !abt_parse_or_scoped(signature, arena, term, NULL) &&
          abt_parse_or_scoped(&other, arena, term, NULL) == term &&
          !abt_scope_check(signature, 0u, term),
          "one term asked below two signatures");
    abt_signature_free(&other);

    Atom *parts[] = {node2(arena, "Lam", y, var(arena, 0)), loose, y};
    Atom *before = NULL;
    bool right = true;
    for (unsigned i = 0u; i < 9u; i++) {
        ArenaMark mark = arena_mark(arena);
        Atom *reused = node2(arena, "Pair", y, parts[i % 3u]);
        bool scoped = parts[i % 3u] != loose;
        right = right && (!before || reused == before) &&
            abt_scope_check(signature, 0u, reused) == scoped &&
            (abt_parse_or_scoped(signature, arena, reused, NULL) == reused) == scoped &&
            (abt_shift(signature, arena, 1, 0u, reused) == reused) == scoped;
        before = reused;
        arena_reset(arena, mark);
    }
    CHECK(right, "a term in storage that held another");

    Atom *list = node3(arena, "Pair", loose, y, y);
    Atom *suffix = atom_expr_suffix(arena, list, 2u);
    Atom *number = atom_int(arena, 1);
    Atom *index = atom_expr_prepend(arena, atom_symbol(arena, "idx"),
                                    atom_expr(arena, &number, 1u));
    Atom *built = atom_expr_builder_begin(arena, 2u);
    built->expr.elems[0] = y;
    built->expr.elems[1] = loose;
    built = atom_expr_builder_finish(arena, built);
    HashConsTable interned;
    hashcons_init(&interned);
    Arena interning;
    arena_init(&interning);
    arena_set_hashcons(&interning, &interned);
    Atom *shared = node2(&interning, "Pair", atom_symbol(&interning, "y"), var(&interning, 1));
    CHECK(!abt_scope_check(signature, 0u, list) && abt_scope_check(signature, 0u, suffix) &&
          !atom_may_mention_binder(suffix) &&
          !abt_scope_check(signature, 1u, index) && abt_scope_check(signature, 2u, index) &&
          !abt_scope_check(signature, 0u, built) &&
          !abt_scope_check(signature, 0u, shared) &&
          !abt_scope_check(signature, 0u, atom_deep_copy(arena, shared)),
          "a term made by every constructor");
    arena_free(&interning);
    hashcons_free(&interned);

    Atom *changed = node2(arena, "Pair", y, y);
    changed->expr.elems[2] = loose;
    changed->structural_facts = 0u;
    CHECK(!abt_scope_check(signature, 0u, changed), "a term changed by hand");
}

/* `period` applications of Loop, the innermost to `end`, or without an end
 * to the outermost. */
static Atom *loop(Arena *arena, unsigned period, Atom *end) {
    Atom *first = node1(arena, "Loop", end ? end : atom_symbol(arena, "x")), *term = first;
    for (unsigned i = 1u; i < period; i++) term = node1(arena, "Loop", term);
    if (!end) {
        first->expr.elems[1] = term;
        for (Atom *at = term; at->structural_facts; at = at->expr.elems[1])
            at->structural_facts = 0u; /* changed by hand */
    }
    return term;
}

/* A cyclic graph is no term, so nothing equals it. */
static void test_cyclic_equality(Arena *arena) {
    Atom *x = atom_symbol(arena, "x"), *finite = loop(arena, 64u, x);
    CHECK(abt_alpha_eq(finite, loop(arena, 64u, x)) && !abt_alpha_eq(finite, loop(arena, 63u, x)),
          "finite terms of one form are equal");
    bool finite_left = true, finite_right = true, cyclic = true;
    for (unsigned period = 1u; period <= 6u; period++) {
        Atom *cycle = loop(arena, period, NULL);
        finite_left = finite_left && !abt_alpha_eq(finite, cycle);
        finite_right = finite_right && !abt_alpha_eq(cycle, finite);
        for (unsigned other = 1u; other <= 6u; other++)
            cyclic = cyclic && !abt_alpha_eq(cycle, loop(arena, other, NULL));
        cyclic = cyclic && !abt_alpha_eq(cycle, cycle);
    }
    CHECK(finite_left, "a finite term equals no cyclic graph");
    CHECK(finite_right, "a cyclic graph equals no finite term");
    CHECK(cyclic, "cyclic graphs of every two periods are unequal");
}

/* Every level uses the one below it twice, once below a binder. */
static Atom *shared_levels(Arena *arena, Atom *term) {
    for (unsigned i = 0u; i < 64u; i++)
        term = node2(arena, "Pair",
                     node2(arena, "Lam", atom_symbol(arena, "T"), term), term);
    return term;
}

/* 64 levels are 2^64 paths. A walk of each path would not end. */
static void test_shared_terms(Arena *arena, const AbtSignature *signature) {
    Atom *x = atom_symbol(arena, "x"), *type = atom_symbol(arena, "T");
    Atom *open = shared_levels(arena, node2(arena, "Pair", var(arena, 0), x));
    Atom *closed = node2(arena, "Lam", type, open);
    Atom *twin = node2(arena, "Lam", type,
        shared_levels(arena, node2(arena, "Pair", var(arena, 0), x)));
    CHECK(abt_scope_check(signature, 0u, closed) && !abt_scope_check(signature, 0u, open),
          "scope check of a term with 2^64 paths");
    CHECK(abt_alpha_eq(closed, twin), "equality of terms with 2^64 paths");
    Atom *printed = abt_print(signature, arena, closed);
    CHECK(printed && abt_alpha_eq(abt_parse(signature, arena, printed), closed) &&
          abt_alpha_eq(abt_parse_or_scoped(signature, arena, printed, NULL), closed),
          "a term with 2^64 paths is printed and parsed");
    CHECK(abt_alpha_eq(closed, abt_subst(signature, arena, 0u, x,
              abt_bind(signature, arena, x, abt_shift(signature, arena, 1, 0u, closed)))),
          "a term with 2^64 paths is shifted, bound and substituted");
    Atom *name = node1(arena, "quote", closed);
    CHECK(abt_alpha_eq(abt_close(signature, arena, name, abt_open(signature, arena, name, open)), open),
          "a name with 2^64 paths");
    Atom *argument = var(arena, 0);
    Atom *motive = abt_abstract_at(signature, arena, 1, argument, open);
    CHECK(motive && abt_scope_check(signature, 2, motive) &&
          abt_alpha_eq(open, abt_subst(signature, arena, 0, argument, motive)),
          "an open argument at different depths in a shared term");
}

static Atom *make_deep_lam(Arena *arena, Atom *type) {
    Atom *term = var(arena, 0);
    for (uint32_t i = 0; i < ABT_DEEP_TERM_DEPTH; i++)
        term = node2(arena, "Lam", type, term);
    return term;
}

static bool deep_lam_has_depth(Atom *term) {
    uint32_t depth = 0;
    while (term && term->kind == ATOM_EXPR && term->expr.len == 3u &&
           atom_is_symbol(term->expr.elems[0], "Lam")) {
        depth++;
        term = term->expr.elems[2];
    }
    return depth == ABT_DEEP_TERM_DEPTH && term && term->kind == ATOM_EXPR &&
           term->expr.len == 2u && atom_is_symbol(term->expr.elems[0], "idx") &&
           term->expr.elems[1]->kind == ATOM_GROUNDED &&
           term->expr.elems[1]->ground.gkind == GV_INT &&
           term->expr.elems[1]->ground.ival == 0;
}

static bool deep_named_lam_has_depth(Atom *term) {
    uint32_t depth = 0u;
    while (term && term->kind == ATOM_EXPR && term->expr.len == 5u &&
           atom_is_symbol(term->expr.elems[0], "ABTBind") &&
           atom_is_symbol(term->expr.elems[1], "Lam")) {
        depth++;
        term = term->expr.elems[4];
    }
    if (depth != ABT_DEEP_TERM_DEPTH || !term ||
        term->kind != ATOM_SYMBOL)
        return false;
    char expected[32];
    int written = snprintf(expected, sizeof(expected), "a%u",
                           ABT_DEEP_TERM_DEPTH - 1u);
    return written > 0 && (size_t)written < sizeof(expected) &&
           atom_is_symbol(term, expected);
}

static void test_deep_and_cyclic_inputs(Arena *arena,
                                        const AbtSignature *signature) {
    Atom *shared = node1(arena, "Box", var(arena, 0));
    for (size_t i = 0; i < 50; i++)
        shared = node2(arena, "App", shared, shared);
    CHECK(abt_scope_check(signature, 1u, shared),
          "scope check visits a shared binary DAG without expanding its tree");
    CHECK(!abt_scope_check(signature, 0u, shared),
          "scope results do not escape their invocation");
    Atom *shared_copy = node1(arena, "Box", var(arena, 0));
    Atom *different_shared = node1(arena, "Box", var(arena, 1));
    for (size_t i = 0; i < 50; i++) {
        shared_copy = node2(arena, "App", shared_copy, shared_copy);
        different_shared = node2(arena, "App", different_shared, different_shared);
    }
    CHECK(abt_alpha_eq(shared, shared_copy),
          "alpha equality reuses completed pairs of independently allocated DAGs");
    CHECK(!abt_alpha_eq(shared, different_shared),
          "shared alpha equality still distinguishes different free indices");
    Atom *mixed_left = node2(arena, "App", shared, shared);
    Atom *mixed_right = node2(arena, "App", shared_copy, different_shared);
    CHECK(!abt_alpha_eq(mixed_left, mixed_right),
          "alpha equality memo is keyed by both terms");
    Atom *shared_substituted = abt_subst(signature, arena, 0u, shared, var(arena, 0));
    CHECK(shared_substituted && abt_alpha_eq(shared_substituted, shared_copy),
          "substitution validates a shared replacement without unfolding its tree");
    Atom *body = node1(arena, "Box", var(arena, 0));
    Atom *mixed_depths = node2(arena, "App",
        node2(arena, "Lam", atom_symbol(arena, "A"), body), body);
    CHECK(!abt_scope_check(signature, 0u, mixed_depths),
          "a subtree accepted beneath a binder is still checked outside it");
    Atom *binding_cycle = node2(arena, "Lam", atom_symbol(arena, "A"), body);
    binding_cycle->expr.elems[2] = binding_cycle;
    CHECK(!abt_scope_check(signature, 0u, binding_cycle),
          "scope memoization cannot hide a cycle with increasing binder depth");

    Atom *deep = make_deep_lam(arena, atom_symbol(arena, "A"));
    CHECK(abt_scope_check(signature, 0u, deep),
          "scope traversal is iterative at depth 100000");
    Atom *deep_shifted = abt_shift(signature, arena, 1, 0u, deep);
    CHECK(deep_lam_has_depth(deep_shifted),
          "shift traversal is iterative at depth 100000");
    CHECK(abt_alpha_eq(deep, deep_shifted),
          "alpha equality is iterative at depth 100000");
    Atom *deep_syntax = abt_print(signature, arena, deep);
    CHECK(deep_named_lam_has_depth(deep_syntax),
          "named readback is iterative at depth 100000");
    CHECK(abt_alpha_eq(abt_parse(signature, arena, deep_syntax), deep),
          "named parsing is iterative and round-trips at depth 100000");

    Atom *cycle = node1(arena, "Loop", atom_symbol(arena, "seed"));
    cycle->expr.elems[1] = cycle;
    cycle->structural_facts = 0u; /* changed by hand */
    CHECK(abt_shift(signature, arena, 1, 0u, cycle) == NULL,
          "shift rejects a cyclic atom graph");
    CHECK(!abt_scope_check(signature, 0u, cycle),
          "scope check rejects a cyclic atom graph");
    CHECK(!abt_alpha_eq(cycle, cycle),
          "alpha equality rejects a cyclic atom graph");
    CHECK(abt_subst(signature, arena, 0u, cycle, var(arena, 0)) == NULL,
          "substitution rejects a cyclic replacement");
    CHECK(abt_open(signature, arena, cycle, var(arena, 0)) == NULL,
          "open rejects a cyclic replacement");
}

/* A small reader for test terms: symbols, "strings", integers and lists. */
static Atom *sx_read(Arena *arena, const char **cursor) {
    const char *p = *cursor;
    while (*p == ' ' || *p == '\n') p++;
    if (*p == '(') {
        Atom *items[64];
        CettaExprLen len = 0u;
        p++;
        for (;;) {
            while (*p == ' ' || *p == '\n') p++;
            if (*p == ')') {
                p++;
                break;
            }
            if (!*p || len == 64u) return NULL;
            *cursor = p;
            items[len++] = sx_read(arena, cursor);
            p = *cursor;
            if (!items[len - 1u]) return NULL;
        }
        *cursor = p;
        return atom_expr(arena, items, len);
    }
    char token[128];
    size_t n = 0u;
    if (*p == '"') {
        p++;
        while (*p && *p != '"' && n + 1u < sizeof(token)) token[n++] = *p++;
        if (*p != '"') return NULL;
        p++;
        token[n] = '\0';
        *cursor = p;
        return atom_string(arena, token);
    }
    while (*p && *p != ' ' && *p != '\n' && *p != '(' && *p != ')' &&
           n + 1u < sizeof(token))
        token[n++] = *p++;
    token[n] = '\0';
    *cursor = p;
    if (n == 0u) return NULL;
    char *end = NULL;
    long long value = strtoll(token, &end, 10);
    if (end && *end == '\0' && (token[0] == '-' || (token[0] >= '0' && token[0] <= '9')))
        return atom_int(arena, (int64_t)value);
    return atom_symbol(arena, token);
}

static Atom *sx(Arena *arena, const char *text) {
    const char *cursor = text;
    return sx_read(arena, &cursor);
}

/* The laws of binders. They are stated by the named form of a term, in which
 * the name of its binder stands for each index. A name is never shifted, so
 * the named form cannot repeat a mistake made in counting binders. [E]t is
 * the named form of t below the names E, the innermost first.
 *
 *   scope         t is in scope at depth d   iff  [E]t exists for d names E
 *   equality      t equals u                 iff  [E]t = [E]u
 *   shifting      [E] (shift a at c of t)     =   [E without its places c .. c+a-1] t
 *   substitution  [E] (u for k in t)          =   [E with [E]u put in at place k] t
 *   opening       [E] (open t by x)           =   [E with x for its place 0] t
 *   closing       [x E] (close t over x)      =   [x E] t, and x is gone
 *   binding       [x E] (bind x in t)         =   [E] t, and x is gone
 *   notation      a printed or parsed term has the named form it was given
 */
typedef struct Names Names;
struct Names {
    Atom *name;          /* what an index to this place says, */
    Atom *spelling;      /* the name that notation binds here, or NULL */
    Atom *term;          /* or, not NULL, a term put in at this place */
    const Names *below;  /* and the names that it is below */
    const Names *outer;
};

static const struct { const char *head; uint32_t arity, depths[3]; } LAW_BINDERS[] = {
    {"Lam", 1u, {1u}}, {"Lam", 2u, {0u, 1u}}, {"Two", 2u, {0u, 2u}}, {"Mix", 3u, {1u, 0u, 3u}},
};

static uint32_t declared_depth(Atom *head, CettaExprIndex arity, CettaExprIndex field) {
    for (size_t i = 0u; i < sizeof(LAW_BINDERS) / sizeof(*LAW_BINDERS); i++)
        if (LAW_BINDERS[i].arity == arity && atom_is_symbol(head, LAW_BINDERS[i].head))
            return LAW_BINDERS[i].depths[field];
    return 0u;
}

/* The named form, or NULL when an index refers to no name. `level` binders
 * are above the term, which gives each binder on a path its own name. */
static Atom *named_form(Arena *arena, Atom *term, const Names *names, uint64_t level) {
    if (!term) return NULL;
    bool expression = term->kind == ATOM_EXPR;
    CettaExprLen len = expression ? term->expr.len : 0u;
    Atom **elems = expression ? term->expr.elems : NULL;
    const Names *found = names;
    if (len == 2u && atom_is_symbol(elems[0], "idx")) {
        for (int64_t k = elems[1]->ground.ival; found && k > 0; k--) found = found->outer;
        if (!found) return NULL;
    } else {
        while (found && !(found->spelling && atom_eq(found->spelling, term)))
            found = found->outer;
    }
    if (found)
        return found->term ? named_form(arena, found->term, found->below, level) : found->name;
    if (!expression) return term;

    Atom *fields[8];
    bool notation = len > 2u && atom_is_symbol(elems[0], "ABTBind");
    CettaExprIndex first = notation ? 3u : 1u;
    if (!len) return term;
    fields[0] = notation ? elems[1] : named_form(arena, elems[0], names, level);
    /* A bound name in operator position is no declared binder. */
    bool constructor = fields[0] == elems[notation ? 1u : 0u];
    for (CettaExprIndex i = first; i < len; i++) {
        uint32_t depth = constructor
            ? declared_depth(fields[0], len - first, i - first) : 0u;
        Names inner[3];
        for (uint32_t b = 0u; b < depth; b++)
            inner[b] = (Names){
                .name = node1(arena, "Binder", atom_int(arena, (int64_t)(level + b))),
                .spelling = notation ? elems[2]->expr.elems[b + 1u] : NULL,
                .outer = b ? &inner[b - 1u] : names};
        fields[i - first + 1u] = named_form(arena, elems[i],
            depth ? &inner[depth - 1u] : names, level + depth);
        if (!fields[i - first + 1u]) return NULL;
    }
    return fields[0] ? atom_expr(arena, fields, len - first + 1u) : NULL;
}

static bool mentions(Atom *term, Atom *part) {
    if (atom_eq(term, part)) return true;
    for (CettaExprIndex i = 0u; term->kind == ATOM_EXPR && i < term->expr.len; i++)
        if (mentions(term->expr.elems[i], part)) return true;
    return false;
}

static bool same_form(Atom *left, Atom *right) {
    return left && right && atom_eq(left, right);
}

enum { FREE_PLACES = 12 };
static const char *const LAW_NAMES[LAWS] = {
    "scope check agrees with the named form",
    "alpha equality agrees with the named form",
    "a shift skips the places it makes room for",
    "a negative shift undoes a shift and refuses a use of what it removes",
    "substitution puts the term in at its place",
    "a parameter span puts its variables in at the innermost places",
    "opening gives the innermost place a name",
    "closing gives the name the innermost place",
    "binding gives the name a new innermost place",
    "a printed term has the same named form",
    "a parsed term has the same named form",
    "an operand is read as its notation or as it stands",
    "shifting twice is shifting by the sum",
    "substitutions commute",
    "closing undoes opening by a fresh name",
    "substitution undoes binding",
    "a term mentions a binder exactly when one occurs in it",
    "a demanded term is asked for once, and only when its place is used",
    "a reading that remembers terms is the reading that does not",
};
static unsigned long law_cases[LAWS], law_broken[LAWS];

static void law(unsigned which, bool holds, Atom *term) {
    law_cases[which]++;
    if (holds || law_broken[which]++) return;
    fprintf(stderr, "  %s, broken by ", LAW_NAMES[which]);
    atom_print(term, stderr);
    fputc('\n', stderr);
}

/* Lists of free names. */
static const Names *listed(Names *room, unsigned count) {
    for (unsigned i = 0u; i < count; i++) room[i].outer = i + 1u < count ? &room[i + 1u] : NULL;
    return count ? room : NULL;
}

static void check_mention(Atom *idx, Atom *bind, Atom *term) {
    if (term) law(16u, atom_may_mention_binder(term) == (mentions(term, idx) || mentions(term, bind)), term);
}

typedef struct { Atom *term; unsigned asked; } Demanded;
static Atom *give(void *raw) {
    Demanded *demanded = raw;
    demanded->asked++;
    return demanded->term;
}

/* The terms that a scan has reported as closed and without notation. */
typedef struct { Atom *term[256]; unsigned count; } ReadTerms;

static bool read_before(void *context, const Atom *term) {
    const ReadTerms *read = context;
    for (unsigned i = 0u; i < read->count; i++)
        if (read->term[i] == term) return true;
    return false;
}

static void note_read(void *context, const Atom *term) {
    ReadTerms *read = context;
    if (read->count < sizeof(read->term) / sizeof(*read->term)) read->term[read->count++] = (Atom *)term;
}

/* t, and terms made from it and u, outside and below a binder, all read twice with one memory. Each remembered term
 * reads as itself. */
static bool same_with_memory(const AbtSignature *signature, Arena *arena, Atom *t, Atom *u) {
    Atom *terms[] = {t, node2(arena, "Pair", u, t), node2(arena, "Lam", t, u), node2(arena, "Lam", u, t)};
    ReadTerms read = {.count = 0u};
    const AbtScopeMemo memo = {read_before, note_read, &read};
    for (unsigned i = 0u; i < 2u * sizeof(terms) / sizeof(*terms); i++) {
        Atom *term = terms[i / 2u];
        Atom *plain = abt_parse_or_scoped(signature, arena, term, NULL);
        Atom *again = abt_parse_or_scoped(signature, arena, term, &memo);
        if (plain ? !again || !abt_alpha_eq(plain, again) : again != NULL) return false;
    }
    for (unsigned i = 0u; i < read.count; i++)
        if (abt_parse_or_scoped(signature, arena, read.term[i], NULL) != read.term[i]) return false;
    return true;
}

/* Every law at a canonical term t, with u and the name x as further operands. */
static void check_laws(Arena *arena, const AbtSignature *signature, Atom *t, Atom *u, Atom *x) {
    Atom *idx = atom_symbol(arena, "idx"), *bind = atom_symbol(arena, "ABTBind");
    Names free[FREE_PLACES] = {{0}}, room[FREE_PLACES + 4] = {{0}};
    for (unsigned i = 0u; i < FREE_PLACES; i++)
        free[i].name = node1(arena, "Free", atom_int(arena, (int64_t)i));
    const Names *all = listed(free, FREE_PLACES);
    Atom *form = named_form(arena, t, all, 0u);
    check_mention(idx, bind, t);

    for (unsigned depth = 0u; depth < 4u; depth++) {
        memcpy(room, free, sizeof(free));
        law(0u, abt_scope_check(signature, depth, t) ==
                (named_form(arena, t, listed(room, depth), 0u) != NULL), t);
    }
    Atom *raised = abt_shift(signature, arena, 1, 0u, t);
    Atom *others[] = {u, atom_deep_copy(arena, t), raised};
    for (unsigned i = 0u; i < 3u; i++)
        law(1u, abt_alpha_eq(t, others[i]) ==
                same_form(form, named_form(arena, others[i], all, 0u)), t);

    for (unsigned at = 0u; at < 3u; at++) {
        for (unsigned amount = 0u; amount < 3u; amount++) {
            Atom *shifted = abt_shift(signature, arena, amount, at, t);
            memcpy(room, free, sizeof(*free) * at);
            memcpy(room + at, free + at + amount, sizeof(*free) * (FREE_PLACES - at - amount));
            law(2u, same_form(named_form(arena, shifted, all, 0u),
                    named_form(arena, t, listed(room, FREE_PLACES - amount), 0u)), t);
            check_mention(idx, bind, shifted);
            law(12u, abt_alpha_eq(abt_shift(signature, arena, 2, at, shifted),
                    abt_shift(signature, arena, amount + 2, at, t)), t);

            memcpy(room, free, sizeof(*free) * at);
            memset(room + at, 0, sizeof(*free) * amount);     /* removed */
            memcpy(room + at + amount, free + at, sizeof(*free) * (FREE_PLACES - at));
            Atom *lowered = abt_shift(signature, arena, -(int64_t)amount, at, t);
            Atom *expected = named_form(arena, t, listed(room, FREE_PLACES + amount), 0u);
            law(3u, expected ? same_form(named_form(arena, lowered, all, 0u), expected) : !lowered, t);
        }
        Atom *put = abt_subst(signature, arena, at, u, t);
        memcpy(room, free, sizeof(*free) * at);
        room[at] = (Names){.term = u, .below = all};
        memcpy(room + at + 1u, free + at, sizeof(*free) * (FREE_PLACES - at));
        law(4u, same_form(named_form(arena, put, all, 0u),
                named_form(arena, t, listed(room, FREE_PLACES + 1u), 0u)), t);
        check_mention(idx, bind, put);
        Demanded demanded = {u, 0u};
        Atom *late = abt_subst_demand(signature, arena, at, give, &demanded, t);
        room[at] = (Names){0};     /* no name: a term that uses this place has no named form */
        bool used = !named_form(arena, t, listed(room, FREE_PLACES + 1u), 0u);
        law(17u, abt_alpha_eq(late, put) && demanded.asked == used, t);
    }

    Atom *span[3];
    for (unsigned i = 0u; i < 3u; i++) span[i] = atom_var_with_id(arena, "p", var_id_from_base(7001u + i));
    for (unsigned count = 0u; count <= 3u; count++) {
        memset(room, 0, sizeof(room));
        for (unsigned i = 0u; i < count; i++) room[i].name = span[count - 1u - i];
        memcpy(room + count, free, sizeof(free));
        law(5u, same_form(named_form(arena, abt_subst_vars(signature, arena, span, count, t), all, 0u),
                named_form(arena, t, listed(room, FREE_PLACES + count), 0u)), t);
    }

    memcpy(room, free, sizeof(free));
    room[0].name = x;
    const Names *opened = listed(room, FREE_PLACES);
    law(6u, same_form(named_form(arena, abt_open(signature, arena, x, t), all, 0u),
            named_form(arena, t, opened, 0u)), t);
    Atom *closed = abt_close(signature, arena, x, t);
    law(7u, same_form(named_form(arena, closed, opened, 0u), named_form(arena, t, opened, 0u)) &&
            !mentions(closed, x), t);
    check_mention(idx, bind, closed);
    Names binder[FREE_PLACES + 1] = {{.name = x}};
    memcpy(binder + 1, free, sizeof(free));
    Atom *bound = abt_bind(signature, arena, x, t);
    law(8u, same_form(named_form(arena, bound, listed(binder, FREE_PLACES + 1u), 0u), form) &&
            !mentions(bound, x), t);

    Atom *printed = abt_print(signature, arena, t);
    Atom *alone = named_form(arena, t, NULL, 0u);
    law(9u, alone ? same_form(named_form(arena, printed, NULL, 0u), alone) : !printed, t);
    law(11u, abt_parse_or_scoped(signature, arena, t, NULL) == (alone ? t : NULL), t);
    law(18u, same_with_memory(signature, arena, t, u), t);

    Atom *v = raised;
    law(13u, abt_alpha_eq(
            abt_subst(signature, arena, 0u, v, abt_subst(signature, arena, 0u, u, t)),
            abt_subst(signature, arena, 0u, abt_subst(signature, arena, 0u, v, u),
                abt_subst(signature, arena, 1u, abt_shift(signature, arena, 1, 0u, v), t))), t);
    Atom *fresh = atom_symbol(arena, "fresh");
    law(14u, abt_alpha_eq(abt_close(signature, arena, fresh, abt_open(signature, arena, fresh, t)), t), t);
    law(15u, abt_alpha_eq(abt_subst(signature, arena, 0u, x, bound), t), t);
}

/* Binder notation s, whose names may shadow one another. */
static void check_notation(Arena *arena, const AbtSignature *signature, Atom *s) {
    Atom *form = named_form(arena, s, NULL, 0u);
    law(10u, same_form(named_form(arena, abt_parse(signature, arena, s), NULL, 0u), form), s);
    law(11u, same_form(named_form(arena, abt_parse_or_scoped(signature, arena, s, NULL), NULL, 0u), form), s);
    law(18u, same_with_memory(signature, arena, s, s), s);
    check_mention(atom_symbol(arena, "idx"), atom_symbol(arena, "ABTBind"), s);
}

static uint64_t law_random = UINT64_C(88172645463325252);
static unsigned pick(unsigned count) {
    law_random ^= law_random << 13;
    law_random ^= law_random >> 7;
    law_random ^= law_random << 17;
    return (unsigned)(law_random % count);
}

/* A term over the parts made so far, which it shares. With `notation`, its
 * binders are named and it has no index. */
static Atom *random_law_term(Arena *arena, Atom **parts, unsigned count, bool notation) {
    static const char *const names[] = {"x", "y", "a0", "a1", "f", "c"};
    unsigned form = count < 3u ? 0u : pick(9u);
    if (form < 2u) {
        unsigned leaf = pick(8u);
        if (leaf == 0u) return atom_var_with_id(arena, "v", var_id_from_base(6001u + pick(2u)));
        if (leaf == 1u) return atom_int(arena, (int64_t)pick(3u));
        return leaf < 5u && !notation ? var(arena, pick(4u)) : atom_symbol(arena, names[pick(6u)]);
    }
    Atom *part[3] = {parts[pick(count)], parts[pick(count)], parts[pick(count)]};
    if (form == 2u) return atom_expr2(arena, part[0], part[1]);
    if (form == 3u) return node2(arena, "Pair", part[0], part[1]);
    if (form == 4u) return node1(arena, "quote", part[0]);
    unsigned binder = pick((unsigned)(sizeof(LAW_BINDERS) / sizeof(*LAW_BINDERS)));
    Atom *elems[6], *bound[4] = {atom_symbol(arena, "Binders")};
    CettaExprLen len = 0u;
    if (notation) {
        uint32_t widest = 0u;
        for (uint32_t i = 0u; i < LAW_BINDERS[binder].arity; i++)
            if (LAW_BINDERS[binder].depths[i] > widest) widest = LAW_BINDERS[binder].depths[i];
        unsigned from = pick(6u);
        for (uint32_t i = 0u; i < widest; i++)
            bound[i + 1u] = atom_symbol(arena, names[(from + i) % 6u]);
        elems[len++] = atom_symbol(arena, "ABTBind");
        elems[len++] = atom_symbol(arena, LAW_BINDERS[binder].head);
        elems[len++] = atom_expr(arena, bound, widest + 1u);
    } else {
        elems[len++] = atom_symbol(arena, LAW_BINDERS[binder].head);
    }
    for (uint32_t i = 0u; i < LAW_BINDERS[binder].arity; i++) elems[len++] = part[i];
    return atom_expr(arena, elems, len);
}

static size_t tree_size(Atom *term) {
    size_t size = 1u;
    for (CettaExprIndex i = 0u; term->kind == ATOM_EXPR && i < term->expr.len; i++)
        size += tree_size(term->expr.elems[i]);
    return size;
}

static void test_laws(Arena *arena) {
    AbtSignature signature;
    abt_signature_init(&signature);
    for (size_t i = 0u; i < sizeof(LAW_BINDERS) / sizeof(*LAW_BINDERS); i++)
        abt_signature_add_fixed(&signature, symbol_intern_cstr(g_symbols, LAW_BINDERS[i].head),
                                LAW_BINDERS[i].arity, LAW_BINDERS[i].depths);

    /* Capture, an index at the edge of its binders, fields below different
     * numbers of binders, operator position, quotation, free names that a
     * printer would choose. */
    static const char *const canonical[] = {
        "(Lam T (App (idx 1) (idx 0)))", "(Lam (idx 0) (Lam (idx 0) (idx 2)))",
        "(Lam (Lam (Lam (idx 2))))", "(Lam (Lam (Lam (idx 3))))", "(Lam (Lam (Lam (idx 4))))",
        "(Two (idx 1) (App (idx 1) (idx 2)))", "(Mix (idx 1) (idx 0) (App (idx 2) (idx 3)))",
        "((idx 0) (Lam T ((idx 1) (idx 0))))", "(x (Lam T (x (idx 0))))", "(Lam T (quote (idx 1)))",
        "(quote (Lam T (App x (idx 0))))", "(Lam a0 (App (idx 0) (a1 (idx 0))))", "x", "()", "(idx 0)",
    };
    for (size_t i = 0u; i < sizeof(canonical) / sizeof(*canonical); i++)
        check_laws(arena, &signature, sx(arena, canonical[i]), sx(arena, "(Pair (idx 0) x)"), sx(arena, "x"));
    /* Shadowing, one name in several fields, a name of a constructor. */
    static const char *const notation[] = {
        "(ABTBind Lam (Binders x) x (ABTBind Lam (Binders x) x x))",
        "(ABTBind Two (Binders x y) (Pair x y) (Pair x (ABTBind Lam (Binders x) (Pair x y))))",
        "(ABTBind Mix (Binders x y f) (Pair x y) (x y) (f (x y)))",
        "(ABTBind Lam (Binders f) (f (ABTBind Lam (Binders f) f (f f))))",
        "(ABTBind Lam (Binders Lam) T (Lam x (Lam y)))", "(Pair x (y f))",
    };
    for (size_t i = 0u; i < sizeof(notation) / sizeof(*notation); i++)
        check_notation(arena, &signature, sx(arena, notation[i]));

    /* One part used above and below a binder, met in either order. */
    Atom *shared = sx(arena, "(Pair (idx 0) x)");
    Atom *inside = node2(arena, "Two", atom_symbol(arena, "T"), shared);
    check_laws(arena, &signature, node2(arena, "Pair", inside, shared), shared, sx(arena, "x"));
    check_laws(arena, &signature, node2(arena, "Pair", shared, inside), shared, sx(arena, "x"));
    shared = sx(arena, "(Pair x y)");
    Atom *elems[] = {atom_symbol(arena, "ABTBind"), atom_symbol(arena, "Mix"),
                     sx(arena, "(Binders x y f)"), shared, shared, shared};
    inside = atom_expr(arena, elems, 6u);
    check_notation(arena, &signature, node3(arena, "Three", shared, inside, shared));

    /* Indices of the outermost binder and of the first place outside it. */
    Atom *nest = var(arena, 40), *spelled = atom_symbol(arena, "x");
    for (unsigned i = 0u; i < 40u; i++) {
        nest = node1(arena, "Lam", node2(arena, "Pair", var(arena, 40 - i - i % 2u), nest));
        spelled = node3(arena, "ABTBind", atom_symbol(arena, "Lam"),
            node1(arena, "Binders", atom_symbol(arena, i % 3u ? "x" : "y")), spelled);
    }
    check_laws(arena, &signature, nest, var(arena, 0), sx(arena, "x"));
    check_notation(arena, &signature, spelled);

    Arena round;
    for (unsigned trial = 0u; trial < 1200u; trial++) {
        arena_init(&round);
        Atom *parts[16];
        bool named = trial % 3u == 2u;
        unsigned count = 0u, wanted = 4u + pick(13u);
        while (count < wanted) {
            Atom *made = random_law_term(&round, parts, count, named);
            if (tree_size(made) <= 160u) parts[count++] = made;
        }
        Atom *keys[] = {sx(&round, "x"), sx(&round, "(quote x)"),
                        atom_var_with_id(&round, "v", var_id_from_base(6001u))};
        for (unsigned i = count - 4u; i < count; i++) {
            if (named) check_notation(&round, &signature, parts[i]);
            else check_laws(&round, &signature, parts[i], parts[pick(count)], keys[pick(3u)]);
        }
        arena_free(&round);
    }
    for (unsigned i = 0u; i < LAWS; i++)
        CHECK(law_cases[i] && !law_broken[i], LAW_NAMES[i]);
    abt_signature_free(&signature);
}

static const char *const ABT_NAMED_MIXED_SIGNATURE =
    "(AbtSignatures"
    " (AbtNames (SymbolInitial \"A\" \"Z\") (SymbolPrefix \"?\"))"
    " (AbtSignature ∀ (Fields binders body)"
    "   (BindTelescope binders (Scope body) (Annotated : 1 2)))"
    " (AbtSignature λ (Fields binders body)"
    "   (BindTelescope binders (Scope body) (Annotated : 1 2)))"
    " (AbtSignature (Head (defined \"#\")) (Fields binders body)"
    "   (BindTelescope binders (Scope body) (Annotated : 1 2)))"
    " (AbtSignature §let (Fields typings definitions body)"
    "   (BindTelescope typings (Scope body (Each definitions 1)) (Annotated : 1 2)))"
    " (AbtSignature ≔ (Fields lhs rhs) (BindPattern lhs (Scope rhs))))";

static const char *const ABT_NAMED_TAGGED_SIGNATURE =
    "(AbtSignatures"
    " (AbtNames (Form var))"
    " (AbtSignature ∀ (Fields binders body)"
    "   (BindTelescope binders (Scope body) (Annotated : 1 2))))";

static void check_free(Arena *arena, const AbtSignature *signature,
                       const char *label, const char *term,
                       const char *expected) {
    check_atom_eq(label, abt_free_names(signature, arena, sx(arena, term)),
                  sx(arena, expected));
}

static void check_substitute(Arena *arena, const AbtSignature *signature,
                             const char *label, const char *bindings,
                             const char *term, const char *expected) {
    check_atom_eq(label,
                  abt_substitute(signature, arena, sx(arena, bindings),
                                 sx(arena, term)),
                  sx(arena, expected));
}

static void check_apart(Arena *arena, const AbtSignature *signature,
                        const char *label, const char *avoid,
                        const char *term, const char *expected) {
    check_atom_eq(label,
                  abt_rename_bound(signature, arena, sx(arena, avoid),
                                   sx(arena, term)),
                  sx(arena, expected));
}

static void check_alpha(Arena *arena, const AbtSignature *signature,
                        const char *label, const char *left,
                        const char *right, bool expected) {
    bool equal = !expected;
    bool ok = abt_named_alpha_equal(signature, arena, sx(arena, left),
                                    sx(arena, right), &equal);
    CHECK(ok && equal == expected, label);
}

static bool named_signature_admits(Arena *arena, const char *text) {
    AbtSignature signature;
    abt_signature_init(&signature);
    bool ok = abt_signature_add_set(&signature, sx(arena, text));
    abt_signature_free(&signature);
    return ok;
}

static void test_named_binders(Arena *arena) {
    AbtSignature mixed;
    abt_signature_init(&mixed);
    CHECK(abt_signature_add_set(&mixed, sx(arena, ABT_NAMED_MIXED_SIGNATURE)),
          "named binder signature admitted");

    /* Free names. */
    check_free(arena, &mixed, "a quantifier binds its variables",
               "(∀ (X) (p X Y))", "(Y)");
    check_free(arena, &mixed, "a typed telescope binds in later annotations",
               "(∀ ((: A tType) (: X A)) (p X B))", "(B)");
    check_free(arena, &mixed, "an annotation is outside its own declaration",
               "(∀ ((: X X)) (p X))", "(X)");
    check_free(arena, &mixed, "free names in first-occurrence order",
               "(∧ (p Y) (∀ (X) (q X Z)) (r X Y))", "(Y Z X)");
    check_free(arena, &mixed, "variable-headed application",
               "(F (λ (X) (G X)))", "(F G)");
    check_free(arena, &mixed, "prefixed host-literal variable spellings",
               "(p ?True x)", "(?True)");
    check_free(arena, &mixed, "an expression head binds",
               "((defined \"#\") (X) (p X W))", "(W)");
    check_free(arena, &mixed, "a definition's pattern binds its variables",
               "(§let ((: c i)) ((≔ (c X) (f X Y))) (p c Z))", "(Y Z)");
    check_free(arena, &mixed, "constants are not variables",
               "(p a (f b))", "()");

    /* Substitution. */
    check_substitute(arena, &mixed, "substitution replaces a free variable",
                     "((Y a))", "(∀ (X) (p X Y))", "(∀ (X) (p X a))");
    check_substitute(arena, &mixed, "substitution respects shadowing",
                     "((X a))", "(∧ (p X) (∀ (X) (q X)))",
                     "(∧ (p a) (∀ (X) (q X)))");
    check_substitute(arena, &mixed, "substitution renames a capturing binder",
                     "((Y (f X)))", "(∀ (X) (p X Y))",
                     "(∀ (X1) (p X1 (f X)))");
    check_substitute(arena, &mixed, "a fresh name avoids every name in use",
                     "((Y (f X)))", "(∀ (X) (p X Y X1))",
                     "(∀ (X2) (p X2 (f X) X1))");
    check_substitute(arena, &mixed, "renaming reaches later annotations",
                     "((B (g A)))", "(∀ ((: A tType) (: X A)) (p X B))",
                     "(∀ ((: A1 tType) (: X A1)) (p X (g A)))");
    check_substitute(arena, &mixed, "a let renames a constant it would capture",
                     "((Z c))", "(§let ((: c i)) ((≔ c a)) (p c Z))",
                     "(§let ((: c1 i)) ((≔ c1 a)) (p c1 c))");
    check_substitute(arena, &mixed, "a definition's right side is outside the let",
                     "((Z b))", "(§let ((: c i)) ((≔ c c)) (p c Z))",
                     "(§let ((: c i)) ((≔ c c)) (p c b))");
    check_substitute(arena, &mixed, "substitution is simultaneous",
                     "((X Y) (Y X))", "(p X Y)", "(p Y X)");
    check_substitute(arena, &mixed, "a higher-order value substitutes as data",
                     "((F (λ (Z) (q Z))))", "(∀ (X) (F X))",
                     "(∀ (X) ((λ (Z) (q Z)) X))");
    check_substitute(arena, &mixed, "a pattern variable renames on capture",
                     "((Y X))", "(§let ((: c i)) ((≔ (c X) (f X Y))) c)",
                     "(§let ((: c i)) ((≔ (c X1) (f X1 X))) c)");
    CHECK(abt_substitute(&mixed, arena, sx(arena, "((X a) (X b))"),
                         sx(arena, "(p X)")) == NULL,
          "substitution rejects a repeated name");
    CHECK(abt_substitute(&mixed, arena, sx(arena, "((Y a))"),
                         sx(arena, "(∀ X (p X Y))")) == NULL,
          "a telescope needs a list of declarations");

    /* Renaming apart. */
    check_apart(arena, &mixed, "renaming apart separates repeated binders",
                "()", "(∧ (∀ (X) (p X)) (∀ (X) (q X)))",
                "(∧ (∀ (X) (p X)) (∀ (X1) (q X1)))");
    check_apart(arena, &mixed, "renaming apart avoids requested names",
                "(X)", "(∀ (X) (p X))", "(∀ (X1) (p X1))");
    check_apart(arena, &mixed, "renaming apart avoids free names",
                "()", "(∧ (p X) (∀ (X) (q X)))",
                "(∧ (p X) (∀ (X1) (q X1)))");

    /* Alpha equality. */
    check_alpha(arena, &mixed, "alpha equality ignores binder names",
                "(∀ (X) (p X))", "(∀ (Y) (p Y))", true);
    check_alpha(arena, &mixed, "alpha equality keeps binder order",
                "(∀ (X Y) (p X Y))", "(∀ (Y X) (p X Y))", false);
    check_alpha(arena, &mixed, "alpha equality keeps free names",
                "(∀ (X) (p X Z))", "(∀ (Y) (p Y W))", false);
    check_alpha(arena, &mixed, "alpha equality through patterns",
                "(≔ (f X) (g X))", "(≔ (f Y) (g Y))", true);
    check_alpha(arena, &mixed, "alpha equality through typed telescopes",
                "(∀ ((: A t) (: X A)) (p X))", "(∀ ((: B t) (: Y B)) (p Y))",
                true);
    check_alpha(arena, &mixed, "alpha equality of let-bound constants",
                "(§let ((: c i)) ((≔ c c)) (p c))",
                "(§let ((: d i)) ((≔ d c)) (p d))", true);

    /* Tagged names. */
    AbtSignature tagged;
    abt_signature_init(&tagged);
    CHECK(abt_signature_add_set(&tagged, sx(arena, ABT_NAMED_TAGGED_SIGNATURE)),
          "tagged binder signature admitted");
    check_free(arena, &tagged, "tagged variables are names",
               "(∀ ((var \"X\")) ((word \"p\") (var \"X\") (var \"Y\")))",
               "((var \"Y\"))");
    check_substitute(arena, &tagged, "a tagged binder renames on capture",
                     "(((var \"Y\") ((word \"f\") (var \"X\"))))",
                     "(∀ ((var \"X\")) ((word \"p\") (var \"X\") (var \"Y\")))",
                     "(∀ ((var \"X1\")) ((word \"p\") (var \"X1\")"
                     " ((word \"f\") (var \"X\"))))");
    abt_signature_free(&tagged);

    /* String names, as literal tokens of a grammar. */
    AbtSignature strings;
    abt_signature_init(&strings);
    CHECK(abt_signature_add_set(&strings, sx(arena,
              "(AbtSignatures (AbtNames (StringInitial \"A\" \"Z\"))"
              " (AbtSignature (Head bnf lam) (Fields binders body)"
              "   (BindTelescope binders (Scope body) Names)))")),
          "string-name signature admitted");
    check_free(arena, &strings, "string variables are names",
               "(bnf lam (\"X\") (\"X\" \"Z\" \"a\"))", "(\"Z\")");
    check_substitute(arena, &strings, "a string binder renames on capture",
                     "((\"Z\" \"X\"))", "(bnf lam (\"X\") (\"X\" \"Z\"))",
                     "(bnf lam (\"X1\") (\"X1\" \"X\"))");
    check_free(arena, &strings, "a unary constructor exposes its string argument",
               "(signal \"Z\")", "(\"Z\")");
    check_substitute(arena, &strings, "replace the sole named argument",
                     "((\"Z\" sky))", "(signal \"Z\")", "(signal sky)");
    check_substitute(arena, &strings, "a closed head can have a named final field",
                     "((\"Z\" (sky sea)))", "(state tag \"Z\")", "(state tag (sky sea))");
    check_substitute(arena, &strings, "avoid capture inside an inserted application",
                     "((\"Z\" (signal \"X\")))",
                     "(bnf lam (\"X\") (pair (left \"X\") (right \"Z\")))",
                     "(bnf lam (\"X1\") (pair (left \"X1\") (right (signal \"X\"))))");
    check_apart(arena, &strings, "freshening sees strings below undeclared heads",
                "(\"X\")", "(bnf lam (\"X\") (pair (left \"X\") (right \"X1\")))",
                "(bnf lam (\"X2\") (pair (left \"X2\") (right \"X1\")))");
    check_alpha(arena, &strings, "alpha traverses string-final applications",
                "(bnf lam (\"X\") (signal \"X\"))",
                "(bnf lam (\"Y\") (signal \"Y\"))", true);
    check_alpha(arena, &strings, "a free field is different from a bound one",
                "(bnf lam (\"X\") (signal \"X\"))",
                "(bnf lam (\"Y\") (signal \"X\"))", false);
    abt_signature_free(&strings);

    AbtSignature both;
    abt_signature_init(&both);
    CHECK(abt_signature_add_set(&both, sx(arena,
              "(AbtSignatures (AbtNames (StringInitial \"A\" \"Z\") (Form var)))")),
          "joint string and tagged name signature");
    check_free(arena, &both, "a declared compound name remains atomic",
               "(pair (var \"X\") (signal \"X\"))", "((var \"X\") \"X\")");
    check_substitute(arena, &both, "a string does not open a tagged name",
                     "((\"X\" sky))", "(pair (var \"X\") (signal \"X\"))",
                     "(pair (var \"X\") (signal sky))");
    abt_signature_free(&both);

    /* Admission and boundaries. */
    CHECK(!named_signature_admits(arena,
              "(AbtSignatures (AbtSignature ∀ (Fields binders body)"
              " (BindTelescope binders (Scope binders) Names)))"),
          "a telescope's list is not its own scope");
    CHECK(!named_signature_admits(arena,
              "(AbtSignatures"
              " (AbtSignature (Head bnf q) (Fields a b) (BindTelescope a (Scope b) Names))"
              " (AbtSignature bnf (Fields x a b) (BindPattern a (Scope b))))"),
          "overlapping heads are rejected");
    CHECK(!named_signature_admits(arena,
              "(AbtSignatures (AbtNames (SymbolInitial \"A\" \"Z\"))"
              " (AbtNames (SymbolPrefix \"?\")))"),
          "one variable-name declaration per signature");
    CHECK(!named_signature_admits(arena,
              "(AbtSignatures (AbtSignature ∀ (Fields binders body)"
              " (BindTelescope binders (Scope (Each binders 1)) Names)))"),
          "an (Each ...) scope needs another field");
    CHECK(abt_shift(&mixed, arena, 1, 0u, sx(arena, "(p X)")) == NULL,
          "canonical operations reject in-term binders");
    AbtSignature without_names;
    abt_signature_init(&without_names);
    CHECK(abt_signature_add_set(&without_names, sx(arena,
              "(AbtSignatures (AbtSignature ∀ (Fields binders body)"
              " (BindTelescope binders (Scope body) Names)))")),
          "a signature without variable names is admitted");
    CHECK(abt_free_names(&without_names, arena, sx(arena, "(p X)")) == NULL,
          "named operations need variable names");
    abt_signature_free(&without_names);

    Atom *head = atom_symbol(arena, "__cetta_abt_free_names");
    Atom *args[] = {sx(arena, ABT_NAMED_MIXED_SIGNATURE),
                    sx(arena, "(∀ (X) (p X Y))")};
    check_atom_eq("free names through grounded dispatch",
                  abt_grounded_dispatch(arena, head, args, 2u), sx(arena, "(Y)"));
    abt_signature_free(&mixed);
}

/* A shared term is visited once in each scope, unless the visit chose names
 * for its binders. Then each place gets its own. */
static void test_named_shared_terms(Arena *arena) {
    AbtSignature signature;
    abt_signature_init(&signature);
    abt_signature_add_set(&signature, sx(arena, ABT_NAMED_MIXED_SIGNATURE));
    Atom *none = sx(arena, "()"), *capture = sx(arena, "((Y X))");
    Atom *binder = sx(arena, "(∀ (X) (p X Y))"), *twice = node2(arena, "q", binder, binder);
    check_atom_eq("a shared binder is renamed apart at each place",
                  abt_rename_bound(&signature, arena, none, twice),
                  sx(arena, "(q (∀ (X) (p X Y)) (∀ (X1) (p X1 Y)))"));
    check_atom_eq("a shared binder takes a new name at each place",
                  abt_substitute(&signature, arena, capture, twice),
                  sx(arena, "(q (∀ (X1) (p X1 X)) (∀ (X2) (p X2 X)))"));
    Atom *definition = sx(arena, "(≔ c c)");
    Atom *let = atom_expr(arena, (Atom *[]){atom_symbol(arena, "§let"), sx(arena, "((: c i))"),
        atom_expr(arena, &definition, 1u), atom_symbol(arena, "c")}, 4u);
    bool equal = false, unequal = true;
    CHECK(abt_named_alpha_equal(&signature, arena, node2(arena, "q", let, definition),
              sx(arena, "(q (§let ((: d i)) ((≔ d c)) d) (≔ c c))"), &equal) && equal,
          "a term shared with a list of definitions is read for each place");
    check_alpha(arena, &signature, "a name bound in two scopes",
                "(∧ (∀ (X) (p X)) (∀ (Y) (∀ (X) (p X Y))))",
                "(∧ (∀ (X) (p X)) (∀ (X) (∀ (Y) (p Y X))))", true);

    /* 32 levels are 2^32 paths, but no term has more than 32 scopes. Each
     * level has its own atom for the name. */
    Atom *left = binder, *right = sx(arena, "(∀ (Z) (p Z Y))"), *other = sx(arena, "(∀ (Z) (p Y Z))");
    Atom **terms[] = {&left, &right, &other};
    for (unsigned i = 0u; i < 32u; i++)
        for (unsigned j = 0u; j < 3u; j++)
            *terms[j] = node2(arena, "q", *terms[j],
                atom_expr3(arena, atom_symbol(arena, "λ"), sx(arena, j == 1u ? "(W)" : "(V)"), *terms[j]));
    CHECK(abt_named_alpha_equal(&signature, arena, left, right, &equal) && equal &&
          abt_named_alpha_equal(&signature, arena, left, other, &unequal) && !unequal,
          "alpha equality of named terms with 2^32 paths");
    check_atom_eq("free names of a term with 2^32 paths",
                  abt_free_names(&signature, arena, left), sx(arena, "(Y)"));
    Atom *put = abt_substitute(&signature, arena, sx(arena, "((Y a))"), left);
    CHECK(put && abt_free_names(&signature, arena, put)->expr.len == 0u,
          "substitution in a named term with 2^32 paths");
    left->expr.elems[1] = left;
    left->structural_facts = 0u; /* changed by hand */
    CHECK(!abt_substitute(&signature, arena, capture, left) &&
          !abt_rename_bound(&signature, arena, none, left),
          "named operations reject a cyclic atom graph");
    abt_signature_free(&signature);
}

/* Terms large enough that every table and stack of an operation grows, more
 * than once where it can. */
typedef struct {
    AbtSignature indexed, named, logical;
    Atom *open, *copy, *closed, *notation, *sealed, *local;
    Atom *loose, *theorem, *small, *replaced, *avoided;
    Atom *indexed_set, *named_set;
    Atom *name, *yes, *zero, *two;
    Atom *parameters[3];
    unsigned char nested[256];
    uint32_t nested_len;
} MemoryUse;

enum { MEMORY_WIDTH = 50, MEMORY_NAMES = 25, MEMORY_REPEATED = 110 };

static const char *const MEMORY_NAMED_SIGNATURE =
    "(AbtSignatures"
    " (AbtNames (SymbolInitial \"A\" \"Z\") (Form var))"
    " (AbtSignature λ (Fields binders body)"
    "   (BindTelescope binders (Scope body) (Annotated : 1 2)))"
    " (AbtSignature (Head (defined \"#\")) (Fields carrier body)"
    "   (BindTelescope (In carrier 1) (Scope body) (Annotated : 1 2)))"
    " (AbtSignature §let (Fields typings definitions body)"
    "   (BindTelescope typings (Scope body (Each definitions 1)) (Annotated : 1 2)))"
    " (AbtSignature ≔ (Fields lhs rhs) (BindPattern lhs (Scope rhs))))";

static Atom *numbered(Arena *arena, const char *format, unsigned number) {
    char text[32];
    snprintf(text, sizeof(text), format, number);
    return atom_symbol(arena, text);
}

/* (head part ... last last ...) */
static Atom *memory_row(Arena *arena, const char *head, Atom *const *parts,
                        unsigned count, Atom *last) {
    Atom *row[1 + MEMORY_WIDTH + MEMORY_REPEATED] = {atom_symbol(arena, head)};
    CettaExprLen len = 1u;
    for (unsigned i = 0u; i < count; i++) row[len++] = parts[i];
    for (unsigned i = 0u; last && i < MEMORY_REPEATED; i++) row[len++] = last;
    return atom_expr(arena, row, len);
}

/* Encoded: 40 expressions, one inside the other, around a number. */
static uint32_t memory_nested_blob(unsigned char *blob) {
    uint16_t one = 1u, no_strings = 0u;
    uint32_t no_bytes = 0u;
    int64_t number = 7;
    unsigned char *at = blob;
    memcpy(at, "CSTD", 4u), at += 4;
    memcpy(at, &one, 2u), at += 2;
    memcpy(at, &no_strings, 2u), at += 2;
    memcpy(at, &no_bytes, 4u), at += 4;
    memcpy(at, &one, 2u), at += 2;
    for (unsigned i = 0u; i < 40u; i++) {
        *at++ = 0x03u;
        memcpy(at, &one, 2u), at += 2;
    }
    *at++ = 0x04u;
    memcpy(at, &number, 8u), at += 8;
    return (uint32_t)(at - blob);
}

static bool memory_use_init(Arena *arena, MemoryUse *use) {
    Atom *open[MEMORY_WIDTH], *closed[MEMORY_WIDTH], *notation[MEMORY_WIDTH];
    Atom *named[MEMORY_NAMES], *bound[MEMORY_NAMES], *free_names[MEMORY_NAMES];
    Atom *inside[MEMORY_NAMES];
    Atom *pairs[MEMORY_NAMES + 1], *declarations[MEMORY_WIDTH], *quoted[MEMORY_WIDTH];
    Atom *type = atom_symbol(arena, "T"), *fields = sx(arena, "(Fields a b)"), *bind = sx(arena, "(Bind1 b)");
    for (unsigned i = 0u; i < MEMORY_WIDTH; i++) {
        Atom *constant = numbered(arena, "k%u", i), *local = numbered(arena, "x%u", i);
        open[i] = node2(arena, "Lam", type, node2(arena, "Pair", var(arena, 0), var(arena, i)));
        closed[i] = node2(arena, "Lam", type, node2(arena, "Pair", var(arena, 0), constant));
        notation[i] = node4(arena, "ABTBind", atom_symbol(arena, "Lam"), node1(arena, "Binders", local),
                            type, node2(arena, "Pair", local, constant));
        declarations[i] = node3(arena, "AbtSignature", numbered(arena, "H%u", i), fields, bind);
        quoted[i] = node1(arena, "g", constant);
    }
    Atom *name = node1(arena, "quote", memory_row(arena, "r", quoted, MEMORY_WIDTH, NULL));
    notation[0] = node4(arena, "ABTBind", atom_symbol(arena, "Lam"), node1(arena, "Binders", name),
                        type, node2(arena, "Pair", name, type));
    for (unsigned i = 0u; i < MEMORY_NAMES; i++) {
        bound[i] = numbered(arena, "V%ux", i);
        free_names[i] = numbered(arena, "W%ux", i);
        inside[i] = node1(arena, "g", free_names[i]);
        /* The last name is the first that a renamed binder would take. */
        named[i] = node2(arena, "λ", atom_expr(arena, &bound[i], 1u),
                         node3(arena, "q", bound[i], free_names[i], numbered(arena, "V%ux1", i)));
        pairs[i] = atom_expr2(arena, free_names[i], node1(arena, "f", bound[i]));
    }
    /* Many names in one telescope, in a carrier, and in one pattern; names of
     * each shape, and annotated ones. */
    Atom *names = atom_expr(arena, bound, MEMORY_NAMES);
    Atom *pattern = memory_row(arena, "c", inside, MEMORY_NAMES, atom_symbol(arena, "c"));
    Atom *definition = node2(arena, "≔", pattern, atom_symbol(arena, "Y"));
    named[0] = node2(arena, "λ", names, node1(arena, "p", names));
    named[1] = atom_expr3(arena, sx(arena, "(defined \"#\")"), node1(arena, "box", names), names);
    named[2] = node3(arena, "§let", sx(arena, "((: c i))"), atom_expr(arena, &definition, 1u),
                     sx(arena, "(p c Z)"));
    named[3] = sx(arena, "(λ ((: (var \"X\") tType) (: \"S\" (var \"X\"))) (p (var \"X\") \"S\" Y))");
    pairs[MEMORY_NAMES] = sx(arena, "(Y (f (var \"X\") \"S\"))");

    use->open = memory_row(arena, "Row", open, MEMORY_WIDTH, var(arena, 1));
    use->copy = atom_deep_copy(arena, use->open);
    use->loose = open[9];
    use->sealed = node3(arena, "Row", use->open,
        node1(arena, "unquote", node1(arena, "quote", var(arena, 0))),
        node1(arena, "quote", var(arena, 0)));
    use->closed = memory_row(arena, "Row", closed, MEMORY_WIDTH, type);
    use->notation = memory_row(arena, "Row", notation, MEMORY_WIDTH, type);
    use->theorem = memory_row(arena, "Row", named, MEMORY_NAMES, free_names[0]);
    use->small = named[3];
    Atom *local = atom_var(arena, "x"), *value = atom_var(arena, "y");
    use->local = node3(arena, "Local", local, value, node2(arena, "Pair", local, value));
    use->replaced = atom_expr(arena, pairs, MEMORY_NAMES + 1);
    use->avoided = names;
    use->indexed_set = memory_row(arena, "AbtSignatures", declarations, MEMORY_WIDTH, NULL);
    use->named_set = sx(arena, MEMORY_NAMED_SIGNATURE);
    use->name = type;
    use->yes = atom_symbol(arena, "yes");
    use->zero = atom_int(arena, 0);
    use->two = atom_int(arena, 2);
    use->nested_len = memory_nested_blob(use->nested);
    for (unsigned i = 0u; i < 3u; i++)
        use->parameters[i] = atom_var_with_id(arena, "p", var_id_from_base(8001u + i));
    abt_signature_init(&use->indexed);
    abt_signature_init(&use->named);
    abt_signature_init(&use->logical);
    return abt_signature_add_defaults(&use->indexed, arena) &&
           abt_signature_add_set(&use->named, use->named_set) &&
           abt_signature_add_set(&use->logical, sx(arena,
               "(AbtSignatures (AbtNames Variables)"
               " (AbtSignature Local (Fields pattern value body)"
               "   (BindPattern pattern (Scope body))))"));
}

/* A set is admitted whole, or of what it declared nothing is kept. */
static Atom *memory_admits(Arena *arena, Atom *set, Atom *yes) {
    AbtSignature signature;
    abt_signature_init(&signature);
    bool ok = set ? abt_signature_add_set(&signature, set)
                  : abt_signature_add_defaults(&signature, arena);
    if (ok) abt_signature_free(&signature);
    else free(signature.entries);
    return ok ? yes : NULL;
}

static const char *const MEMORY_LABELS[] = {
    "shifting", "substitution", "a parameter span", "closing", "opening", "binding",
    "printing", "parsing", "reading a term for matching", "a scope check", "equality",
    "free names", "named substitution", "renaming apart", "avoiding capture",
    "named equality", "opening two named terms", "the default signature",
    "an indexed signature", "a named signature", "a nested blob",
    "a grounded shift", "a grounded equality", "a grounded error",
    "instantiating binders", "instantiating logical binders",
    "a term read in a context", "substitution around quotations",
};

static Atom *memory_dispatch(Arena *arena, const char *operation, uint32_t arity, Atom **args) {
    Atom *head = atom_symbol(arena, operation);
    return head ? abt_grounded_dispatch(arena, head, args, arity) : NULL;
}

static Atom *memory_user(const MemoryUse *use, unsigned user, Arena *arena) {
    bool equal = false;
    switch (user) {
    case 0u: return abt_shift(&use->indexed, arena, 2, 0u, use->open);
    case 1u: return abt_subst(&use->indexed, arena, 0u, use->loose, use->open);
    case 2u: return abt_subst_vars(&use->indexed, arena, use->parameters, 3u, use->open);
    case 3u: return abt_close(&use->indexed, arena, use->name, use->open);
    case 4u: return abt_open(&use->indexed, arena, use->name, use->open);
    case 5u: return abt_bind(&use->indexed, arena, use->name, use->open);
    case 6u: return abt_print(&use->indexed, arena, use->closed);
    case 7u: return abt_parse(&use->indexed, arena, use->notation);
    case 8u: return abt_parse_or_scoped(&use->indexed, arena, use->notation, NULL);
    case 9u: return abt_scope_check(&use->indexed, 0u, use->closed) ? use->yes : NULL;
    case 10u: return abt_alpha_eq(use->open, use->copy) ? use->yes : NULL;
    case 11u: return abt_free_names(&use->named, arena, use->theorem);
    case 12u: return abt_substitute(&use->named, arena, use->replaced, use->theorem);
    case 13u: return abt_rename_bound(&use->named, arena, use->avoided, use->theorem);
    case 14u: return abt_avoid_capture(&use->named, arena, use->theorem,
                                       use->avoided->expr.elems, MEMORY_NAMES);
    case 15u: return abt_named_alpha_equal(&use->named, arena, use->theorem, use->theorem, &equal) &&
                     equal ? use->yes : NULL;
    case 16u: {
        Atom *left = use->small, *right = use->small;
        uint64_t depth = 0u;
        return abt_named_open_pair(&use->named, &use->indexed, arena, &left, &right, &depth) &&
               depth == 2u ? atom_expr2(arena, left, right) : NULL;
    }
    case 17u: return memory_admits(arena, NULL, use->yes);
    case 18u: return memory_admits(arena, use->indexed_set, use->yes);
    case 19u: return memory_admits(arena, use->named_set, use->yes);
    case 20u: {
        AtomBlobStatus status;
        return atom_blob_decode_single_ground(arena, use->nested, use->nested_len, &status);
    }
    case 21u: return memory_dispatch(arena, "__cetta_abt_shift", 4u,
        (Atom *[]){use->indexed_set, use->two, use->zero, use->open});
    case 22u: return memory_dispatch(arena, "__cetta_abt_alpha_eq", 2u, (Atom *[]){use->open, use->copy});
    case 23u: return memory_dispatch(arena, "__cetta_abt_shift", 4u,
        (Atom *[]){use->indexed_set, use->name, use->zero, use->open});
    case 24u: return abt_instantiate(&use->named, arena, use->avoided, use->theorem);
    case 25u: {
        /* Private identities differ from one instance to the next. */
        Atom *none = atom_expr(arena, NULL, 0u);
        Atom *made = none ? abt_instantiate(&use->logical, arena, none, use->local) : NULL;
        return made && abt_named_alpha_equal(&use->logical, arena, made->expr.elems[1],
                                             use->local, &equal) && equal ? use->yes : NULL;
    }
    case 26u: return abt_contextual_canonical(&use->named, arena, use->avoided, use->theorem);
    default: return abt_subst_sealed(&use->indexed, arena, 0u, use->loose, use->sealed);
    }
}

/* Refuse each request of an operation, alone and with all later ones. It
 * returns no result or the right one, keeps nothing, and does its work when
 * it is asked again. */
static bool survives_refusal(const MemoryUse *use, unsigned user, Arena *arena) {
    Atom *expected = memory_user(use, user, arena);
    if (!expected) return false;
    for (size_t request = 0u;; request++) {
        bool complete = true;
        for (unsigned later = 0u; later < 2u; later++) {
            size_t before = held;
            Arena round;
            arena_init(&round);
            arena_set_block_capacity(&round, 8u);
            requests = 0u;
            refused_from = request;
            refused_to = later ? SIZE_MAX : request;
            Atom *result = memory_user(use, user, &round);
            bool all = requests <= request;
            refused_from = 1u;
            refused_to = 0u;
            memory_failed = false;
            Atom *again = memory_user(use, user, &round);
            bool right = again && atom_eq(again, expected) &&
                (result ? atom_eq(result, expected) : !all);
            arena_free(&round);
            if (!right || held != before) return false;
            complete = complete && all;
        }
        if (complete) return true;
    }
}

static void test_refused_memory(Arena *arena) {
    MemoryUse use;
    CHECK(memory_use_init(arena, &use), "signatures for the refusal of memory");
    for (unsigned user = 0u; user < MEMORY_USERS; user++)
        CHECK(survives_refusal(&use, user, arena), MEMORY_LABELS[user]);
    abt_signature_free(&use.indexed);
    abt_signature_free(&use.named);
    abt_signature_free(&use.logical);
}

static void test_grounded_dispatch_symbol_table_lifetime(
        SymbolTable *symbols, Arena *arena) {
    arena_init(arena);
    symbol_table_init(symbols);
    (void)symbol_intern_cstr(symbols, "__lifetime_offset");
    symbol_table_init_builtins(symbols, &g_builtin_syms);
    g_symbols = symbols;

    Atom *head = atom_symbol(arena, "__cetta_abt_default_signatures");
    Atom *capability = atom_symbol(arena, "AbtDefaultsV1");
    Atom *args[] = {capability};
    Atom *expected = abt_default_signature_set(arena);
    Atom *actual = abt_grounded_dispatch(arena, head, args, 1u);
    CHECK(actual && expected && atom_eq(actual, expected),
          "grounded dispatch survives same-address symbol-table reuse");
}

static void test_logical_binding_instances(Arena *arena) {
    AbtSignature signature;
    abt_signature_init(&signature);
    Atom *declarations = sx(arena,
        "(AbtSignatures (AbtNames Variables)"
        " (AbtSignature Local (Fields pattern value body)"
        "   (BindPattern pattern (Scope body)))"
        " (AbtSignature Group (Fields names definitions body)"
        "   (BindTelescope names (Scope definitions body) Names)))");
    CHECK(abt_signature_add_set(&signature, declarations),
          "logical-variable binding declarations admitted");
    Atom *x = atom_var(arena, "x"), *y = atom_var(arena, "y");
    Atom *p = atom_var(arena, "p"), *q = atom_var(arena, "q");
    Atom *none = atom_expr(arena, NULL, 0u);
    Atom *source = node3(arena, "Local", x, x, node2(arena, "Pair", x, y));
    check_atom_eq("the value stays outside its pattern scope",
                  abt_free_names(&signature, arena, source),
                  atom_expr(arena, (Atom *[]){x, y}, 2u));
    Atom *first = abt_instantiate(&signature, arena, none, source);
    Atom *second = abt_instantiate(&signature, arena, none, source);
    CHECK(first && second, "two actual logical binding instances constructed");
    if (!first || !second) exit(1);
    Atom *a = first->expr.elems[1], *b = second->expr.elems[1];
    Atom *fresh = a->expr.elems[1];
    CHECK(fresh->kind == ATOM_VAR && !cetta_frame_identity_is_none(var_epoch_suffix(fresh->var_id)) &&
              !var_id_eq(fresh->var_id, x->var_id),
          "a local is a fresh private identity, not a spelling variant");
    CHECK(!var_id_eq(fresh->var_id, b->expr.elems[1]->var_id),
          "separate instances cannot alias their local slot");
    CHECK(a->expr.elems[2] == x,
          "freshening never captures an occurrence in the value");
    CHECK(a->expr.elems[3]->expr.elems[1] == fresh,
          "binding occurrence and its body keep one shared slot");
    CHECK(a->expr.elems[3]->expr.elems[2] == y,
          "a free dependency retains its actual identity");
    check_atom_eq("free dependencies are preserved by instantiation",
                  abt_free_names(&signature, arena, a),
                  atom_expr(arena, (Atom *[]){x, y}, 2u));
    bool equal = false;
    CHECK(abt_named_alpha_equal(&signature, arena, source, a, &equal) && equal,
          "instantiation preserves declared alpha meaning");
    CHECK(abt_named_alpha_equal(&signature, arena, a, b, &equal) && equal,
          "independent identities still have equal declared alpha meaning");
    CHECK(abt_named_alpha_equal(&signature, arena, source,
              node3(arena, "Local", p, x, node2(arena, "Pair", p, q)),
              &equal) && !equal,
          "declared alpha equality distinguishes changed free dependencies");
    Atom *receipt = first->expr.elems[2]->expr.elems[1];
    CHECK(first->expr.elems[2]->expr.len == 2u &&
              receipt->expr.len == 4u && receipt->expr.elems[1]->ground.ival == 0 &&
              receipt->expr.elems[2] == x && receipt->expr.elems[3] == fresh,
          "an instance retains its exact source-to-local receipt");
    Atom *nested = node3(arena, "Local", x, y,
        node3(arena, "Local", x, x, node2(arena, "Pair", x, y)));
    Atom *nested_instance = abt_instantiate(&signature, arena, none, nested);
    CHECK(nested_instance != NULL, "nested same-spelled scopes instantiate");
    if (!nested_instance) exit(1);
    Atom *outer = nested_instance->expr.elems[1];
    Atom *inner = outer->expr.elems[3];
    CHECK(!var_id_eq(outer->expr.elems[1]->var_id, inner->expr.elems[1]->var_id) &&
              inner->expr.elems[2] == outer->expr.elems[1] &&
              inner->expr.elems[3]->expr.elems[1] == inner->expr.elems[1],
          "shadowed locals stay distinct and the inner value uses the outer slot");
    CHECK(nested_instance->expr.elems[2]->expr.len == 3u,
          "receipts retain both binding occurrences of one source name");
    Atom *twice = abt_instantiate(&signature, arena, none,
        node2(arena, "Pair", source, source));
    CHECK(twice && twice->expr.elems[2]->expr.len == 3u &&
              !var_id_eq(twice->expr.elems[1]->expr.elems[1]->expr.elems[1]->var_id,
                         twice->expr.elems[1]->expr.elems[2]->expr.elems[1]->var_id),
          "a binding term shared by two places takes an identity at each");
    Atom *members = atom_expr(arena, (Atom *[]){x, y}, 2u);
    Atom *group = node3(arena, "Group", members,
        node2(arena, "Definitions", node2(arena, "calls", x, y),
                                      node2(arena, "calls", y, x)),
        node2(arena, "entry", x, q));
    Atom *group_instance = abt_instantiate(&signature, arena, none, group);
    CHECK(group_instance != NULL, "a recursive group instantiates together");
    if (!group_instance) exit(1);
    Atom *g = group_instance->expr.elems[1];
    Atom *gx = g->expr.elems[1]->expr.elems[0];
    Atom *gy = g->expr.elems[1]->expr.elems[1];
    CHECK(gx != gy && !var_id_eq(gx->var_id, gy->var_id) &&
              g->expr.elems[2]->expr.elems[1]->expr.elems[1] == gx &&
              g->expr.elems[2]->expr.elems[1]->expr.elems[2] == gy &&
              g->expr.elems[2]->expr.elems[2]->expr.elems[1] == gy &&
              g->expr.elems[2]->expr.elems[2]->expr.elems[2] == gx,
          "both directions of mutual recursion retain the declared links");
    check_atom_eq("recursive-group free dependencies remain exposed",
                  abt_free_names(&signature, arena, g),
                  atom_expr(arena, &q, 1u));
    Atom *pairs = atom_expr(arena,
        (Atom *[]){atom_expr(arena, (Atom *[]){y, x}, 2u)}, 1u);
    Atom *substituted = abt_substitute(&signature, arena, pairs, source);
    CHECK(substituted && !var_id_eq(substituted->expr.elems[1]->var_id, x->var_id) &&
              substituted->expr.elems[3]->expr.elems[2] == x,
          "substitution avoids capture when logical variable values cross a binder");
    Atom *nominal = sx(arena, ABT_NAMED_MIXED_SIGNATURE);
    AbtSignature nominal_signature;
    abt_signature_init(&nominal_signature);
    CHECK(abt_signature_add_set(&nominal_signature, nominal),
          "nominal signatures remain available alongside identity signatures");
    Atom *nominal_instance = abt_instantiate(&nominal_signature, arena,
        sx(arena, "(X1)"), sx(arena, "(∀ (X) (p X Y))"));
    check_atom_eq("nominal instantiation is fresh relative to declared avoidance",
                  nominal_instance ? nominal_instance->expr.elems[1] : NULL,
                  sx(arena, "(∀ (X2) (p X2 Y))"));
    CHECK(!abt_instantiate(&signature, arena, x, source),
          "a malformed avoidance context is refused");
    CHECK(!abt_instantiate(&signature, arena, none,
              node3(arena, "Group", x, none, x)),
          "malformed declared syntax is refused");
    Atom *cycle = node1(arena, "Loop", x);
    cycle->expr.elems[1] = cycle;
    CHECK(!abt_instantiate(&signature, arena, none, cycle),
          "instantiation rejects a cyclic scope graph");
    CHECK(!abt_instantiate(&signature, arena, none,
              node3(arena, "Local", cycle, y, x)),
          "instantiation rejects a cyclic pattern before collecting its names");
    CHECK(!abt_substitute(&signature, arena,
              atom_expr(arena, (Atom *[]){atom_expr2(arena, x, cycle)}, 1u), source),
          "named substitution rejects a cyclic replacement");
    CHECK(!abt_rename_bound(&signature, arena, none, cycle),
          "renaming apart rejects a cyclic scope graph");
    CHECK(!abt_free_names(&signature, arena,
              node3(arena, "Local", cycle, y, x)),
          "free-name collection rejects a cyclic pattern");
    Atom *wrong_arity = node2(arena, "Local", x, x);
    CHECK(!abt_instantiate(&signature, arena, none, wrong_arity),
          "a declared binder of wrong arity cannot become transparent data");
    CHECK(!abt_free_names(&signature, arena, wrong_arity),
          "free names refuse the same malformed declared binder");
    CHECK(!abt_substitute(&signature, arena, none, wrong_arity),
          "substitution refuses the same malformed declared binder");
    CHECK(!abt_rename_bound(&signature, arena, none, wrong_arity),
          "freshening refuses the same malformed declared binder");
    CHECK(!abt_named_alpha_equal(&signature, arena,
              wrong_arity, wrong_arity, &equal),
          "alpha equality does not validate a malformed declared binder");
    Atom *dispatch_args[] = {declarations, none, source};
    Atom *dispatched = abt_grounded_dispatch(arena,
        atom_symbol(arena, "__cetta_abt_instantiate"), dispatch_args, 3u);
    CHECK(dispatched && abt_named_alpha_equal(&signature, arena,
              dispatched->expr.elems[1], source, &equal) && equal,
          "the ordinary grounded interface uses the same declaration traversal");
    Atom *held_args[] = {atom_prime_held_wrap(arena, declarations),
        atom_prime_held_wrap(arena, none), atom_prime_held_wrap(arena, source)};
    Atom *admitted = abt_grounded_dispatch(arena,
        atom_symbol(arena, "__cetta_abt_signature_admitted"), held_args, 1u);
    CHECK(admitted && atom_eq(admitted, atom_true(arena)),
        "Data carriers do not change signature admission");
    Atom *held_instance = abt_grounded_dispatch(arena,
        atom_symbol(arena, "__cetta_abt_instantiate"), held_args, 3u);
    CHECK(held_instance && held_instance->kind == ATOM_EXPR &&
        atom_head_symbol_id(held_instance) == atom_head_symbol_id(dispatched) &&
        abt_named_alpha_equal(&signature, arena,
            held_instance->expr.elems[1], source, &equal) && equal,
        "held native arguments preserve binding instantiation");
    abt_signature_free(&nominal_signature);
    abt_signature_free(&signature);
}

static void test_quote_syntax_carrier(Arena *arena) {
    Atom *variable = atom_var(arena, "shared");
    Atom *payload = node2(arena, "syntax", variable, variable);
    Atom *head = atom_symbol(arena, "__cetta_abt_quote_syntax");
    Atom *raw[] = {payload};
    Atom *held[] = {atom_prime_held_wrap(arena, payload)};
    Atom *direct = abt_grounded_dispatch(arena, head, raw, 1u);
    Atom *carried = abt_grounded_dispatch(arena, head, held, 1u);
    CHECK(direct && direct->kind == ATOM_EXPR && direct->expr.len == 2u &&
        atom_is_symbol_id(direct->expr.elems[0], g_builtin_syms.quote),
        "raw syntax is quoted without evaluation");
    CHECK(direct && direct->expr.elems[1] == payload,
        "quoting preserves the raw syntax identity");
    CHECK(carried && carried->kind == ATOM_EXPR && carried->expr.len == 2u &&
        carried->expr.elems[1] == payload,
        "the Data argument carrier is not part of quoted syntax");
    CHECK(carried && carried->expr.len == 2u &&
        !atom_prime_held_is(carried->expr.elems[1]),
        "transparent printing cannot conceal a held wrapper in code");
}

int main(void) {
    SymbolTable symbols;
    Arena arena;
    AbtSignature signature;

    symbol_table_init(&symbols);
    symbol_table_init_builtins(&symbols, &g_builtin_syms);
    g_symbols = &symbols;
    g_hashcons = NULL;
    g_var_intern = NULL;
    arena_init(&arena);

    test_default_signature_blob(&arena);
    test_signature_admission(&arena);
    abt_signature_init(&signature);
    CHECK(abt_signature_add_defaults(&signature, &arena),
          "operational default signature admitted");
    test_shift_and_substitution(&arena, &signature);
    test_locally_nameless_seams(&arena, &signature);
    test_parameter_span(&arena, &signature);
    test_named_readback(&arena, &signature);
    test_operator_position(&arena, &signature);
    test_scope_dependencies(&arena, &signature);
    test_cyclic_equality(&arena);
    test_shared_terms(&arena, &signature);
    test_laws(&arena);
    test_deep_and_cyclic_inputs(&arena, &signature);
    test_named_binders(&arena);
    test_named_shared_terms(&arena);
    test_logical_binding_instances(&arena);
    test_quote_syntax_carrier(&arena);
    if (CETTA_ABT_MUTATION == 0) test_refused_memory(&arena);

    abt_signature_free(&signature);
    arena_free(&arena);
    symbol_table_free(&symbols);
    g_symbols = NULL;

    test_grounded_dispatch_symbol_table_lifetime(&symbols, &arena);
    arena_free(&arena);
    symbol_table_free(&symbols);
    g_symbols = NULL;

    if (checks != ABT_EXPECTED_CHECKS) {
        fprintf(stderr, "FAIL: ABT core executed %u/%u checks\n",
                checks, ABT_EXPECTED_CHECKS);
        failures++;
    }
    printf("(ABTCoreSummary %u %u %u)\n", checks,
           checks >= failures ? checks - failures : 0u, failures);
    if (failures != 0u) {
        fprintf(stderr, "ABT core: %u failure(s)\n", failures);
        return 1;
    }
    puts("PASS: iterative capture-avoiding ABT core");
    return 0;
}
