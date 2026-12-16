/* Exercise the evidence consumer independently of export parsing. */
#include "native/lean/lean_kernel.h"
#include "runtime_names.h"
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
            CHECK(expected == lean_propose_le(k, levels[i], levels[j]));
            CHECK(expected == lean_level_le(k, levels[i], levels[j]));
        }
    }
    return true;
}

static bool universe_cache_control(LeanKernel *k) {
    if (!k->program.terms) return true;
    /* Simulate a producer treating imax as max. At a zero codomain
     * these disagree. A cached answer must not authorize its own use. */
    LeanTerm n = k->zero;
    for (unsigned i = 0; i < 20; ++i) n = succ(k, n);
    LeanTerm l = LEAN_NODE(k, L_IMAX, n, k->zero);
    TcTerm original = k->program.answers[LP_IMAX];
    k->program.answers[LP_IMAX] = k->program.answers[LP_MAX];
    CHECK(lean_propose_le(k, n, l));
    CHECK(!lean_validate(k, &(LeanStep){LE_SORT,0,k->nil,sort(k, n),sort(k, l),{0}}));
    CHECK(lean_validate(k, &(LeanStep){LE_SORT,0,k->nil,sort(k, l),k->prop,{0}}));
    k->program.answers[LP_IMAX] = original;
    lean_release_scratch(k);
    CHECK(!lean_propose_le(k, n, l));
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

static bool context_controls(LeanKernel *k, uint32_t depth) {
    lean_begin(k, k->nil);
    LeanTerm prop = k->prop, type = sort(k, succ(k, k->zero));
    LeanTerm base = extend(k, k->nil, prop), other = extend(k, k->nil, type);
    for (uint32_t j = 1; j < depth; ++j) {
        base = extend(k, base, prop);
        other = extend(k, other, prop);
    }
    LeanTerm before = extend(k, base, prop), after = extend(k, base, type);
    LeanTerm bad = extend(k, other, type);
    LeanTerm term = lam(k, prop, var(k, depth+1));
    LeanTerm expected = pi(k, prop, prop);
    LeanProof source = lean_infer(k, before, term);
    LeanProof p = lean_infer(k, after, term);
    CHECK(source && p && lean_step(k, p)->why == LT_CONTEXT);
    CHECK(lean_step(k, p)->premise[0] == source);
    LeanEvidence e = lean_evidence(k, p);
    CHECK(lean_replay(k, &e, after, term, expected));
    LeanStep *copy = malloc(e.count * sizeof(*copy));
    CHECK(copy);
    memcpy(copy, e.nodes, e.count * sizeof(*copy));
    e.nodes = copy;
    copy[p-1].context = bad;
    CHECK(!lean_replay(k, &e, bad, term, expected));
    copy[p-1].context = define_local(k, base, type, prop);
    CHECK(!lean_replay(k, &e, copy[p-1].context, term, expected));
    free(copy);
    CHECK(result(k, lean_infer(k, bad, term)) == pi(k, prop, type));
    return true;
}

static bool history_controls(void) {
    /* A reader can see a sparse ID long before the declaration that
     * needs it. The next document can then reuse every source index. */
    const char prefix[] =
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n"
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n"
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"B\"}}\n"
        "{\"il\":1,\"succ\":0}\n"
        "{\"ie\":0,\"sort\":0}\n"
        "{\"ie\":1,\"sort\":1}\n"
        "{\"ie\":4294967297,\"const\":{\"name\":1,\"us\":[]}}\n";
    const char definition[] =
        "{\"def\":{\"name\":1,\"all\":[1],\"hints\":\"opaque\",\"safety\":\"safe\","
        "\"type\":1,\"value\":0,\"levelParams\":[]}}\n";
    const char citation[] =
        "{\"def\":{\"name\":2,\"all\":[2],\"hints\":\"opaque\",\"safety\":\"safe\","
        "\"type\":1,\"value\":4294967297,\"levelParams\":[]}}\n";
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_SEALED};
    LeanHistory h;
    CHECK(lean_history_open(&h, &opts, (CettaProofEngines){.primary=CETTA_ENGINE_NATIVE}));
    FILE *f = tmpfile();
    CHECK(f && fputs(prefix, f) >= 0 && fputs(citation, f) >= 0);
    rewind(f);
    LeanVerdict forward = lean_history_read(&h, f, &opts);
    CHECK((forward == LEAN_REFUSE || forward == LEAN_DECLINE) && !h.size && h.kernels[0].line == 8);
    CHECK(!fclose(f));
    for (unsigned j = 0; j < 2; ++j) {
        f = tmpfile();
        CHECK(f && fputs(prefix, f) >= 0 && fputs(definition, f) >= 0 && fputs(citation, f) >= 0);
        rewind(f);
        h.collect_at = 1;
        LeanVerdict status = lean_history_read(&h, f, &opts);
        CHECK(!fclose(f));
        CHECK(j ? status == LEAN_REFUSE : status == LEAN_ACCEPT && h.collect_at > 1);
        CHECK(h.size == 2);
        LeanKernel *k = h.kernels;
        const LeanDecl *a = lean_history_root(&h, "A"), *b = lean_history_root(&h, "B");
        CHECK(a && b && a->value == k->prop && b->value == mono(k, a->name));
    }
    lean_history_close(&h);
    return true;
}

static bool kernel_controls(CettaProofEngine engine) {
    LeanKernel kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX};
    CHECK(lean_init(&kernel, &opts, engine));
    bool ok = universe_grid(&kernel) && universe_cache_control(&kernel) && proof_controls(&kernel) &&
              context_controls(&kernel, 1) && context_controls(&kernel, 80) && !kernel.status;
    if (!ok) fprintf(stderr, "kernel status %d %s\n", kernel.status,
                     kernel.reason ? kernel.reason : "");
    lean_destroy(&kernel);
    return ok;
}

int main(void) {
    bool ok = kernel_controls(CETTA_ENGINE_NATIVE) && kernel_controls(CETTA_ENGINE_METTA) &&
              kernel_controls(CETTA_ENGINE_DERIVED);
    CettaNameDomain names;
    if (!ok || !cetta_name_domain_try_init(&names)) return 1;
    CettaNameContext current = cetta_name_domain_context(&names), saved = cetta_name_context_current();
    cetta_name_context_install(&current);
    ok = history_controls();
    cetta_name_context_install(&saved);
    cetta_name_domain_free(&names);
    if (!ok) return 1;
    puts("PASS: universe comparisons, capture, replay, formation, recycling and prefix dependencies");
    return 0;
}
