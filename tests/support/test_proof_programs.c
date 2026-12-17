/* Specialize the two independent sources. Read the resulting scopes
 * structurally, including the identities of variables under two binders. */
#include "proof_program.h"
#include "native/tcalc/tcalc_binder.h"
#include "native/mm0/mm0_program.h"
#include "native/megalodon/mg_program.h"
#include "native/hol_light/hol_internal.h"
#if CETTA_BUILD_WITH_JSON_GSLT
#include "native/lean/lean_kernel.h"
#endif
#include <stdio.h>
#include <string.h>

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "line %d: %s\n", __LINE__, #test); return false; \
} } while (0)

static bool same(const CettaProofProgram *p, const CettaProofProgram *q, uint32_t a, uint32_t b) {
    unsigned code = proof_op(p, a);
    if (!code || code != proof_op(q, b)) return false;
    if (code == PROOF_VARIABLE) return proof_index(p, a) == proof_index(q, b);
    unsigned n = tc_length(p->terms, a);
    if (n != tc_length(q->terms, b)) return false;
    for (unsigned j = 0; j+1 < n; ++j)
        if (!same(p, q, proof_arg(p,a,j), proof_arg(q,b,j))) return false;
    return true;
}

static bool check(CettaCheckRoute k, const CettaProofLanguage *language) {
    CettaProofProgram metta = {0}, transform = {0};
    CHECK(cetta_proof_program_open(&metta, k, CETTA_ENGINE_METTA, language));
    CHECK(cetta_proof_program_open(&transform, k, CETTA_ENGINE_DERIVED, language));
    for (size_t j = 0; j < language->count; ++j) {
        if (!same(&metta, &transform, metta.answers[j], transform.answers[j])) {
            fprintf(stderr, "%s %s differs\n", cetta_check_route_spelling(k),
                    language->questions[j].constructor);
            return false;
        }
    }
    printf("PASS %s: %zu scoped operations agree\n", cetta_check_route_spelling(k), language->count);
    cetta_proof_program_close(&transform);
    cetta_proof_program_close(&metta);
    return true;
}

static bool controls(void) {
    const CettaProofQuestion q[] = {{"infer","A",{NULL},'X'}};
    const CettaProofOperation ops[] = {
        [PROOF_OPERATIONS]={"First","X"}, {"Second","X"}, {"Scope","X(X->X)"},
        {"Other","X(Y->X)"}, {"Lift","XY"}, {"Pair","XXX"}, {"Fold","X(X->Y->X)"}
    };
    const CettaProofLanguage language = {q, 1, ops, sizeof ops / sizeof *ops};
    CettaProofProgram a = {0};
    const char *cases[] = {
        "(= (infer (A)) First)",
        "(= (infer (A)) Second)",
        "(= (infer (A)) (Scope (Bind Bound)))",
        "(= (infer (A)) (Scope (Bind Outer (Scope (Bind Inner Outer)))))",
        "(= (infer (A)) (Other (Bind Y1 (Scope (Bind X1 (Lift Y1))))))",
        "(= (infer (A)) (Scope (Bind X1 (Other (Bind Y1 X1)))))",
        "(= (infer (A)) (Scope (Bind X1 (Other (Bind Y1 Y1)))))",
        "(= (infer (A)) (Other (Bind Y1 (Scope (Bind X1 (Lift X1))))))",
        "(= (infer (A)) (First Second))",
        "(= (infer (A)) (Scope Bound))",
        "(= (infer (A)) (Scope (Bind Escapes)))",
        "(= (infer (A)) First) (= (infer (A)) Second)",
        "(= (infer (B)) First)",
        "(= (infer (A)) First) !(infer (A))",
        "(= (infer (A)) First) (Unrelated Datum)"
    };
    for (unsigned j = 0; j < sizeof cases / sizeof *cases; ++j) {
        CHECK(cetta_proof_program_read(&a, CETTA_ENGINE_METTA, &language,
            (const uint8_t *)cases[j], strlen(cases[j])) == (j < 6));
        if (j < 2) CHECK(proof_op(&a, a.answers[0]) == PROOF_OPERATIONS+j);
        if (j == 3) {
            uint32_t var = a.answers[0];
            for (unsigned i = 0; i < 4; ++i) var = proof_arg(&a, var, 0);
            CHECK(proof_op(&a, var) == PROOF_VARIABLE && proof_index(&a, var) == 1);
        }
        cetta_proof_program_close(&a);
    }
    const char *forward =
        "(= (infer (A)) (Scope (wrap (|-> ($x) $x))))\n"
        "(= (wrap $f) (proof:scope X $f))";
    CHECK(cetta_proof_program_read(&a, CETTA_ENGINE_METTA, &language,
                                    (const uint8_t *)forward, strlen(forward)));
    uint32_t var = proof_arg(&a, proof_arg(&a, a.answers[0], 0), 0);
    CHECK(proof_op(&a, var) == PROOF_VARIABLE && proof_index(&a, var) == 0);
    cetta_proof_program_close(&a);
    const char *binary = "(= (infer (A)) (Fold (proof:binary (|-> ($s $x) (Pair $s (Lift $x))))))";
    CHECK(cetta_proof_program_read(&a, CETTA_ENGINE_METTA, &language,
                                    (const uint8_t *)binary, strlen(binary)));
    var = a.answers[0];
    for (unsigned i = 0; i < 3; ++i) var = proof_arg(&a, var, 0);
    CHECK(proof_index(&a, proof_arg(&a, var, 0)) == 1);
    CHECK(proof_index(&a, proof_arg(&a, proof_arg(&a, var, 1), 0)) == 0);
    cetta_proof_program_close(&a);
    const char *invalid[] = {
        "(= (infer (A)) (Fold (Bind X1 First)))",
        "(= (infer (A)) (Fold (Bind X1 (Bind Y1 Y1))))",
        "(= (infer (A)) (Fold (Bind X1 (Bind Y1 (Lift X1)))))",
        "(= (infer (A)) (Fold (Bind X1 (Bind Y1 (Bind Z1 X1)))))"
    };
    for (unsigned j = 0; j < sizeof invalid / sizeof *invalid; ++j)
        CHECK(!cetta_proof_program_read(&a, CETTA_ENGINE_METTA, &language,
                                         (const uint8_t *)invalid[j], strlen(invalid[j])));
    const char *stuck = "(rewrite other (\"infer\" (\"B\")) ~> (\"First\"))";
    CHECK(!cetta_proof_program_read(&a, CETTA_ENGINE_DERIVED, &language,
                                    (const uint8_t *)stuck, strlen(stuck)));
    /* A local function uses its argument under two further binders.
     * The actual value and the outer variable must stay distinct. */
    const char *scoped =
        "(native-binder lam)\n"
        "(rewrite start (\"infer\" (\"A\")) ~> (\"with\" (\"First\") "
        " (v. (\"Scope\" (x. (\"Scope\" (y. (\"Pair\" v x))))))))\n"
        "(rewrite open (\"with\" $a (z. (@apply $f z))) ~> (@apply $f $a))";
    CHECK(cetta_proof_program_read(&a, CETTA_ENGINE_DERIVED, &language,
                                   (const uint8_t *)scoped, strlen(scoped)));
    var = a.answers[0];
    for (unsigned i = 0; i < 4; ++i) var = proof_arg(&a, var, 0);
    CHECK(proof_op(&a, proof_arg(&a, var, 0)) == PROOF_OPERATIONS);
    var = proof_arg(&a, var, 1);
    CHECK(proof_op(&a, var) == PROOF_VARIABLE && proof_index(&a, var) == 1);
    cetta_proof_program_close(&a);
    const char *cycle =
        "(rewrite one (\"infer\" (\"A\")) ~> (\"waiting\"))\n"
        "(rewrite two (\"waiting\") ~> (\"infer\" (\"A\")))";
    CHECK(!cetta_proof_program_read(&a, CETTA_ENGINE_DERIVED, &language,
                                    (const uint8_t *)cycle, strlen(cycle)));
    const CettaProofOperation duplicate[] = {
        [PROOF_OPERATIONS]={"First","X"}, {"First","Y"}
    };
    const CettaProofLanguage ambiguous = {q, 1, duplicate, sizeof duplicate / sizeof *duplicate};
    CHECK(!cetta_proof_program_read(&a, CETTA_ENGINE_METTA, &ambiguous,
                                    (const uint8_t *)cases[0], strlen(cases[0])));
    return true;
}

int main(void) {
    bool ok = controls() &&
#if CETTA_BUILD_WITH_JSON_GSLT
        check(CETTA_CHECK_KERNEL_LEAN, &lean_inference) &&
#endif
        check(CETTA_CHECK_KERNEL_HOL, &hol_inferences) &&
        check(CETTA_CHECK_KERNEL_MM0, &mm0_instructions) &&
        check(CETTA_CHECK_KERNEL_MG, &mg_inference);
    return !ok;
}
