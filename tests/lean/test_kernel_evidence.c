/* Exercise the evidence consumer independently of export parsing. */
#include "native/lean/lean_kernel.h"
#include "native/lean/lean_operations.h"
#include "native/lean/lean_mm0.h"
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
            LeanTerm product = lean_product_level(k, levels[i], levels[j]);
            if (k->program.terms)
                CHECK(product == lean_propose_product(k, levels[i], levels[j]));
            unsigned sample = (i * 17 + j) & 255;
            unsigned u = grid[i][sample], v = grid[j][sample];
            CHECK(evaluate(k, product, sample/16, sample%16) == (v && u > v ? u : v));
            LeanTerm m = lean_rebuild_max(k, L_MAX, levels[i], levels[j]);
            LeanTerm im = lean_rebuild_max(k, L_IMAX, levels[i], levels[j]);
            CHECK(evaluate(k, m, sample/16, sample%16) == (u > v ? u : v));
            CHECK(evaluate(k, im, sample/16, sample%16) == (v && u > v ? u : v));
        }
    }
    return true;
}

static bool universe_cache_control(LeanKernel *k) {
    LeanTerm u = LEAN_NODE(k, L_PARAM, k->nat), v = LEAN_NODE(k, L_PARAM, k->eq);
    LeanTerm both = LEAN_NODE(k, L_MAX, u, v);
    LeanDecl d = {.params=LEAN_TUPLE(k, k->nat, k->eq), .type=sort(k, both)};
    LeanTerm zeros = LEAN_TUPLE(k, k->zero, k->zero);
    LeanTerm raw = sort(k, LEAN_NODE(k, L_MAX, k->zero, k->zero));
    CHECK(lean_instantiate(k, d.type, d.params, zeros) == raw);
    CHECK(lean_container_type(k, &d, zeros) == k->prop);
    CHECK(lean_instantiate(k, d.type, d.params, zeros) == raw);
    /* A syntactically unchanged node keeps its original spelling. */
    d.type = raw;
    CHECK(lean_container_type(k, &d, zeros) == raw);
    CHECK(lean_rebuild_max(k, L_MAX, both, v) == both);
    CHECK(lean_rebuild_max(k, L_IMAX, succ(k, k->zero), u) == u);
    CHECK(lean_rebuild_max(k, L_MAX, u, succ(k, u)) == succ(k, u));
    CHECK(lean_rebuild_max(k, L_IMAX, u, v) == LEAN_NODE(k, L_IMAX, u, v));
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

static bool opening_controls(LeanKernel *k) {
    LeanTerm p = k->prop, a = pi(k, p, var(k, 0)), b = pi(k, p, a);
    LeanTerm left = lam(k, p, lam(k, p, var(k, 1)));
    LeanTerm right = lam(k, p, lam(k, p, var(k, 0)));
    LeanTerm args = LEAN_TUPLE(k, a, b);
    CHECK(lean_open_arguments(k, left, args) == a);
    CHECK(lean_open_arguments(k, right, args) == b);
    CHECK(lean_open_arguments(k, left, LEAN_TUPLE(k, b, b)) == b);
    CHECK(lean_open_arguments(k, left, args) == a);
    LeanTerm capture = lam(k, p, lam(k, p, lam(k, p, var(k, 2))));
    CHECK(lean_open_arguments(k, capture, LEAN_TUPLE(k, var(k, 0), b)) == lam(k, p, var(k, 1)));
    LeanTerm open = app(k, app(k, capture, var(k, 0)), b);
    LeanTerm scope = extend(k, k->nil, p);
    CHECK(lean_validate(k, &(LeanStep){LE_BETA,0,scope,open,lam(k, p, var(k, 1)),{0}}));
    CHECK(!lean_validate(k, &(LeanStep){LE_BETA,0,scope,open,lam(k, p, var(k, 0)),{0}}));

    size_t before = k->count;
    LeanDecl d = {.kind=LD_DEF, .name=lean_name(k, "chooseLeft"), .params=k->nil,
                  .type=pi(k, p, pi(k, p, p)), .value=left};
    LeanBlock block = {.decls=&d, .size=1};
    CHECK(lean_admit(k, &block));
    LeanTerm x = app(k, app(k, mono(k, d.name), a), b);
    /* A mistaken producer cannot supply the evidence checker's answer. */
    CHECK(lean_put(k, &k->head_cache, lean_key(left, args), b));
    CHECK(lean_open_arguments(k, left, args) == b);
    CHECK(!lean_validate(k, &(LeanStep){LE_DELTA,0,k->nil,x,b,{0}}));
    CHECK(lean_validate(k, &(LeanStep){LE_DELTA,0,k->nil,x,a,{0}}));
    lean_restore(k, before, k->quot_seen);
    CHECK(!lean_unfold(k, x) && lean_open_arguments(k, left, args) == a);
    return true;
}

static bool application_controls(LeanKernel *k) {
    lean_begin(k, k->nil);
    LeanTerm prop = k->prop, type = sort(k, succ(k, k->zero));
    /* fun (α : Type) (x y : α) => x, applied to Prop and two distinct
     * propositions. Both argument order and the domain matter. */
    LeanTerm fn = lam(k, type, lam(k, var(k, 0), lam(k, var(k, 1), var(k, 1))));
    LeanTerm a = pi(k, prop, var(k, 0)), b = pi(k, prop, a);
    LeanTerm term = app(k, app(k, app(k, fn, prop), a), b);
    LeanProof f = lean_infer(k, k->nil, fn), u = lean_infer(k, k->nil, prop);
    LeanProof x = lean_infer(k, k->nil, a), y = lean_infer(k, k->nil, b);
    CHECK(f && u && x && y);
    LeanStep step = {LT_APP,0,k->nil,term,prop,{f,u,x,y}};
    LeanProof id = lean_issue(k, step);
    CHECK(id);
    LeanEvidence e = lean_evidence(k, id);
    CHECK(lean_replay(k, &e, k->nil, term, prop));
    CHECK(!lean_validate(k, &(LeanStep){LT_APP,0,k->nil,term,prop,{f,u,y,x}}));
    CHECK(!lean_validate(k, &(LeanStep){LT_APP,0,k->nil,term,type,{f,u,x,y}}));
    CHECK(!lean_validate(k, &(LeanStep){LT_APP,0,k->nil,term,prop,{f,u,0,y}}));
    LeanTerm bad = app(k, first(k, term), prop);
    CHECK(!lean_validate(k, &(LeanStep){LT_APP,0,k->nil,bad,prop,{f,u,x,u}}));
    CHECK(!lean_infer(k, k->nil, bad));
    CHECK(lean_infer(k, k->nil, term));
    lean_begin(k, k->nil);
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

/* f (g h) under one more binder reads variables at 62, 65 and 511.
 * Change each of them and their neighbours, including an unused
 * assumption further out than any of the three. */
static bool distant_controls(LeanKernel *k) {
    lean_begin(k, k->nil);
    const uint32_t positions[] = {0, 62, 63, 64, 65, 66, 510, 511, 512, 1023};
    LeanTerm prop = k->prop, type = sort(k, succ(k, k->zero)), fn = pi(k, prop, prop);
    LeanTerm g = k->nil, alt[sizeof(positions) / sizeof(*positions)];
    for (size_t j = 0; j < sizeof(alt) / sizeof(*alt); ++j) alt[j] = k->nil;
    for (uint32_t i = 1024; i--;) {
        LeanTerm t = (i == 62 || i == 65) ? fn : prop;
        g = extend(k, g, t);
        for (size_t j = 0; j < sizeof(alt) / sizeof(*alt); ++j)
            alt[j] = extend(k, alt[j], i == positions[j] ? type : t);
    }
    LeanTerm a = lam(k, prop, app(k, var(k, 63), app(k, var(k, 66), var(k, 512))));
    LeanProof source = lean_infer(k, g, a);
    CHECK(source && result(k, source) == fn);
    for (size_t j = 0; j < sizeof(alt) / sizeof(*alt); ++j) {
        bool used = positions[j] == 62 || positions[j] == 65 || positions[j] == 511;
        LeanStep step = {LT_CONTEXT,0,alt[j],a,fn,{source}};
        CHECK(lean_validate(k, &step) == !used);
        if (used) continue;
        LeanProof p = lean_infer(k, alt[j], a);
        CHECK(p && lean_step(k, p)->why == LT_CONTEXT);
        LeanEvidence e = lean_evidence(k, p);
        CHECK(lean_replay(k, &e, alt[j], a, fn));
    }
    return true;
}

static bool conversion_context_controls(LeanKernel *k) {
    lean_begin(k, k->nil);
    LeanTerm prop = k->prop, type = sort(k, succ(k, k->zero));
    /* P : Prop, p q : P, z : T. The argument for p = q uses the
     * sort of P. Changing T is harmless. Changing P's sort is not. */
    LeanTerm g = extend(k, k->nil, prop), h = extend(k, k->nil, type);
    g = extend(k, extend(k, g, var(k, 0)), var(k, 1));
    h = extend(k, extend(k, h, var(k, 0)), var(k, 1));
    LeanTerm before = extend(k, g, prop), after = extend(k, g, type), bad = extend(k, h, type);
    LeanTerm p = var(k, 2), q = var(k, 1);
    LeanProof first_id = lean_compare(k, before, p, q);
    LeanProof next_id = lean_compare(k, after, p, q);
    CHECK(first_id && next_id);
    LeanStep copy = *lean_step(k, next_id);
    CHECK(copy.why == LE_CONTEXT && copy.premise[0] == first_id);
    CHECK(copy.directions == lean_step(k, first_id)->directions);
    CHECK(lean_validate(k, &copy));
    copy.why = LT_CONTEXT;
    CHECK(!lean_validate(k, &copy));
    copy.why = LE_CONTEXT;
    copy.b = p;
    CHECK(!lean_validate(k, &copy));
    copy.b = q;
    copy.context = bad;
    CHECK(!lean_validate(k, &copy));
    CHECK(!lean_compare(k, bad, p, q));
    /* A delayed local definition can affect a comparison even when
     * both contexts have exactly the same sequence of types. */
    LeanTerm lhs = var(k, 0);
    LeanTerm left = define_local(k, g, type, prop);
    LeanTerm right = define_local(k, g, type, pi(k, prop, prop));
    LeanProof use = lean_compare(k, left, lhs, prop);
    CHECK(use);
    CHECK(!lean_validate(k, &(LeanStep){LE_CONTEXT,0,right,lhs,prop,{use}}));
    CHECK(!lean_compare(k, right, lhs, prop));
    return true;
}

static bool outer_weakening(LeanKernel *k) {
    lean_begin(k, k->nil);
    LeanTerm prop = k->prop, type = sort(k, succ(k, k->zero));
    LeanTerm before = extend(k, k->nil, prop);
    LeanTerm after = extend(k, extend(k, k->nil, type), prop);
    LeanTerm x = lam(k, prop, var(k, 1)), expected = pi(k, prop, prop);
    LeanProof p = lean_infer(k, before, x), q = lean_infer(k, after, x);
    CHECK(p && q && lean_step(k, q)->why == LT_CONTEXT && lean_step(k, q)->premise[0] == p);
    LeanEvidence e = lean_evidence(k, q);
    CHECK(lean_replay(k, &e, after, x, expected));
    LeanStep change = {LT_CONTEXT,0,extend(k, before, type),x,expected,{p}};
    CHECK(!lean_validate(k, &change));
    change.context = extend(k, define_local(k, k->nil, type, prop), prop);
    CHECK(!lean_validate(k, &change));
    change.context = before;
    change.premise[0] = q;
    CHECK(!lean_validate(k, &change));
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
    CHECK(forward == LEAN_REFUSE && !h.size && h.kernels[0].line == 8);
    CHECK(!fclose(f));
    /* A complete declaration before a broken tail is local to the
     * query. A later branch cannot cite it, even after collection. */
    for (unsigned j = 0; j < 3; ++j) {
        f = tmpfile();
        CHECK(f && fputs(prefix, f) >= 0);
        if (j != 2) CHECK(fputs(definition, f) >= 0);
        if (j == 1) CHECK(fputs("{", f) >= 0);
        else CHECK(fputs(citation, f) >= 0);
        rewind(f);
        h.collect_at = 1;
        LeanObservation answer;
        LeanVerdict v = lean_history_check(&h, f, false, &answer);
        CHECK(!fclose(f));
        CHECK(j == 0 ? v == LEAN_ACCEPT && answer.added == 2 && !strcmp(answer.root.name, "B")
                     : v == LEAN_REFUSE && answer.added == (j == 1));
        CHECK(!h.size && !h.kernels[0].count && h.total_work && h.collect_at == 1);
        CHECK(!lean_history_root(&h, "A") && !lean_history_root(&h, "B"));
        lean_observation_free(&answer);
    }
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
    CettaByteBuffer label = {0};
    CHECK(lean_receipt_label(&kernel, kernel.anonymous, &label) && !strcmp(label.bytes, "_a"));
    cetta_byte_buffer_free(&label);
    bool ok = universe_grid(&kernel) && universe_cache_control(&kernel) &&
              opening_controls(&kernel) && application_controls(&kernel) && proof_controls(&kernel) &&
              context_controls(&kernel, 1) && context_controls(&kernel, 80) &&
              distant_controls(&kernel) && conversion_context_controls(&kernel) &&
              outer_weakening(&kernel) && !kernel.status;
    if (ok) {
        LeanKernel *k = &kernel;
        lean_begin(k, k->nil);
        LeanTerm type = sort(k, succ(k, k->zero));
        /* An unsuccessful comparison on a discarded argument cannot
         * turn a later check into a refusal. No failure is evidence. */
        LeanTerm fn = lam(k, type, k->prop);
        LeanTerm x = app(k, fn, k->prop), y = app(k, fn, pi(k, k->prop, k->prop));
        CHECK(!lean_compare(k, k->nil, second(k, x), second(k, y)));
        CHECK(k->graph.blocked.used && !k->status);
        CHECK(lean_compare(k, k->nil, x, y) && !k->status);
        lean_begin(k, k->nil);
        CHECK(!k->graph.blocked.used);
        /* An unrelated failed comparison says nothing about the type
         * of a literal whose expansion has no license in this prefix. */
        CHECK(!lean_compare(k, k->nil, type, k->prop));
        LeanTerm n = LEAN_NODE(k, L_NAT, small(k, 2));
        CHECK(!lean_check(k, k->nil, n, k->prop));
        CHECK(!lean_diagnose(k, n, k->prop) && k->status == LEAN_DECLINE);
    }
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
