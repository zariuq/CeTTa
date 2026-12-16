/* Exercise the evidence consumer independently of export parsing. */
#include "native/lean/lean_kernel.h"
#include <stdio.h>
#include <string.h>

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "line %d: %s\n", __LINE__, #test); return false; \
} } while (0)

static unsigned evaluate(LeanKernel *k, LeanTerm u, unsigned x, unsigned y) {
    LeanTerm a = first(k, u), b = second(k, u);
    switch (tag(k, u)) {
    case L_ZERO: return 0;
    case L_PARAM: return a == k->nat ? x : y;
    case L_SUCC: return 1 + evaluate(k, a, x, y);
    case L_IMAX: case L_MAX: {
        unsigned i = evaluate(k, a, x, y), j = evaluate(k, b, x, y);
        return (tag(k, u) == L_IMAX && !j) ? 0 : (i > j ? i : j);
    }
    default: abort();
    }
}

static bool universe_grid(LeanKernel *k) {
    LeanTerm levels[240] = {k->zero, LEAN_NODE(k,L_PARAM,k->nat), LEAN_NODE(k,L_PARAM,k->eq)};
    unsigned seed = 5;
    for (unsigned i = 3; i < 240; ++i) {
        seed = 1664525u*seed + 1013904223u;
        LeanTerm a = levels[seed%i];
        seed = 1664525u*seed + 1013904223u;
        LeanTerm b = levels[seed%i];
        levels[i] = i%3 == 0 ? succ(k,a) : LEAN_NODE(k,i%3 == 1 ? L_MAX : L_IMAX,a,b);
    }
    unsigned grid[240][256];
    for (unsigned i = 0; i < 240; ++i)
        for (unsigned j = 0; j < 256; ++j)
            grid[i][j] = evaluate(k, levels[i], j/16, j%16);
    for (unsigned i = 0; i < 240; ++i) {
        for (unsigned j = 0; j < 240; ++j) {
            bool expected = true;
            for (unsigned s = 0; s < 256; ++s)
                if (grid[i][s] > grid[j][s]) { expected = false; break; }
            CHECK(expected == lean_level_le(k, levels[i], levels[j]));
        }
    }
    return true;
}

static bool proof_controls(LeanKernel *k) {
    LeanTerm prop = k->prop, type = sort(k, succ(k, k->zero));
    LeanTerm x = var(k, 0), outer = var(k, 1);
    LeanTerm term = lam(k, prop, lam(k, x, x));
    LeanTerm ty = pi(k, prop, pi(k, x, outer));
    LeanTerm capture = lam(k, prop, lam(k, x, outer));
    LeanTerm body = lam(k, prop, outer);
    CHECK(lean_open(k, lam(k, prop, body), x) == body);
    CHECK(body != lam(k, prop, x));
    LeanProof id = lean_check(k, k->nil, term, ty);
    CHECK(id && id == lean_check(k, k->nil, term, ty));
    LeanEvidence view = lean_evidence(k, id);
    CHECK(lean_replay(k, &view, k->nil, term, ty));
    CHECK(!lean_replay(k, &view, k->nil, capture, ty));
    CHECK(!lean_replay(k, &view, k->nil, term, type));
    CHECK(!lean_replay(k, &view, extend(k, k->nil, prop), term, ty));

    LeanStep *copy = malloc(view.count * sizeof(*copy));
    CHECK(copy);
    memcpy(copy, view.nodes, view.count * sizeof(*copy));
    view.nodes = copy;
    LeanStep saved = copy[id-1];
    CHECK(saved.why == LT_LAM);
    copy[id-1].premise[1] = id;
    CHECK(!lean_replay(k, &view, k->nil, term, ty));
    copy[id-1] = saved;
    copy[id-1].premise[1] = saved.premise[0];
    CHECK(!lean_replay(k, &view, k->nil, term, ty));
    copy[id-1] = saved;
    copy[id-1].context = extend(k, k->nil, prop);
    CHECK(!lean_replay(k, &view, k->nil, term, ty));
    copy[id-1] = saved;
    copy[id-1].b = type;
    CHECK(!lean_replay(k, &view, k->nil, term, type));
    copy[id-1] = saved;
    copy[id-1].directions = LE_FORWARD;
    CHECK(!lean_replay(k, &view, k->nil, term, ty));
    copy[id-1] = saved;

    /* An untyped reverse beta step cannot change the type of Prop.
     * Its expansion contains an argument which is out of scope. */
    LeanProof p = lean_infer(k, k->nil, prop);
    LeanTerm bad = app(k, lam(k, prop, type), x);
    LeanProof beta = lean_issue(k, (LeanStep){LE_BETA,0,k->nil,bad,type,{0}});
    LeanProof reverse = lean_issue(k, (LeanStep){LE_SYMM,0,k->nil,type,bad,{beta}});
    CHECK(p && beta && reverse);
    CHECK(!lean_validate(k, &(LeanStep){LT_CONV,0,k->nil,prop,bad,{p,reverse}}));
    CHECK(!lean_validate(k, &(LeanStep){LE_TRANS,0,k->nil,type,type,{reverse,beta}}));
    CHECK(!lean_validate(k, &(LeanStep){LT_CONST,0,k->nil,mono(k,k->nat),type,{0}}));

    LeanDecl d = {.kind=LD_THM, .name=lean_name(k,"identity"), .params=k->nil,
                  .type=ty, .value=term};
    CHECK(lean_admit(k, &(LeanBlock){.decls=&d, .size=1}));
    CHECK(!lean_replay(k, &view, k->nil, term, ty));
    free(copy);
    LeanTerm cite = mono(k, d.name);
    LeanProof reference = lean_check(k, k->nil, cite, ty);
    CHECK(reference);
    view = lean_evidence(k, reference);
    CHECK(lean_replay(k, &view, k->nil, cite, ty));
    CHECK(!lean_replay(k, &view, k->nil, mono(k, k->nat), ty));
    CHECK(!lean_unfold(k, cite));
    return true;
}

int main(void) {
    LeanKernel kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX};
    if (!lean_init(&kernel, &opts, CETTA_ENGINE_NATIVE)) return 1;
    bool ok = universe_grid(&kernel) && proof_controls(&kernel) && !kernel.status;
    if (!ok) fprintf(stderr, "kernel status %d %s\n", kernel.status,
                     kernel.reason ? kernel.reason : "");
    lean_destroy(&kernel);
    if (!ok) return 1;
    puts("PASS: universe comparisons, capture, replay, formation and prefix dependencies");
    return 0;
}
