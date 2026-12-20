#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "abt.h"
#include "atom.h"
#include "atom_blob.h"
#include "abt_default_signatures_blob.h"
#include "symbol.h"

#ifndef CETTA_ABT_MUTATION
#define CETTA_ABT_MUTATION 0
#endif

enum {
    ABT_DEEP_TERM_DEPTH = CETTA_ABT_MUTATION == 0 ? 100000 : 1000,
    ABT_EXPECTED_CHECKS = 259,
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
    CHECK(abt_parse(signature, arena, cycle) == NULL,
          "named parsing rejects a cyclic atom graph");
    size_t before = arena->live_bytes;
    CHECK(abt_parse_or_scoped(signature, arena, plain) == plain &&
          arena->live_bytes == before,
          "matching plain data allocates no new syntax in the caller arena");
    CHECK(abt_parse_or_scoped(signature, arena, nested) == nested &&
          arena->live_bytes == before,
          "matching a canonical nested binder retains the same term");
    CHECK(abt_alpha_eq(abt_parse_or_scoped(signature, arena, nested_syntax), nested),
          "matching named syntax opens the binder before the scope fallback");
    Atom *hidden = node2(arena, "Pair", x, simple_syntax);
    CHECK(abt_alpha_eq(abt_parse_or_scoped(signature, arena, hidden),
                       node2(arena, "Pair", x, simple)),
          "matching resolves notation below an ordinary constructor");
    CHECK(!abt_parse_or_scoped(signature, arena, node1(arena, "Body", var(arena, 0))),
          "matching rejects a free index in an ordinary constructor");
    CHECK(!abt_parse_or_scoped(signature, arena, cycle),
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
    CHECK(!abt_scope_check(signature, 0, cycle), "cyclic operator is not a finite term");
    CHECK(!abt_parse(signature, arena, cycle), "cyclic operator has no named parse");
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
    test_deep_and_cyclic_inputs(&arena, &signature);
    test_named_binders(&arena);
    test_logical_binding_instances(&arena);
    test_quote_syntax_carrier(&arena);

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
