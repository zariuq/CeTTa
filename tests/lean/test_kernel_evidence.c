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
    LeanTerm levels[240] = {k->zero, LEAN_NODE(k,L_PARAM,k->nat), LEAN_NODE(k,L_PARAM,k->anonymous)};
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
            LeanTerm product = lean_product_level(k, levels[i], levels[j]);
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
    /* At a zero codomain imax and max disagree. */
    LeanTerm n = k->zero;
    for (unsigned i = 0; i < 20; ++i) n = succ(k, n);
    LeanTerm l = LEAN_NODE(k, L_IMAX, n, k->zero);
    CHECK(!lean_level_le(k, n, l) && lean_level_le(k, l, n));
    CHECK(!lean_validate(k, &(LeanStep){LE_SORT,0,k->nil,sort(k, n),sort(k, l),{0}}));
    CHECK(lean_validate(k, &(LeanStep){LE_SORT,0,k->nil,sort(k, l),k->prop,{0}}));
    return true;
}

/* The bound for one result is in bits. The running charge is in
 * packed bytes, rounded up even for the zeroth power. Exercise the
 * guard through both operations without ever allocating a large value. */
static bool output_budget(void) {
    LeanKernel budget = {.remaining=24};
    CettaBigInteger x, y, z;
    cetta_big_init(&x);
    cetta_big_init(&y);
    cetta_big_init(&z);
    LeanTerm boolean = 0;
    CHECK(cetta_big_set_i64(&x, 4) && cetta_big_set_i64(&y, 3));
    CHECK(lean_compute_nat(&budget, POW, 0, &x, &y, &z, &boolean));
    CHECK(budget.remaining == 22 && budget.work == 2);
    CHECK(cetta_big_set_i64(&y, 0));
    CHECK(lean_compute_nat(&budget, POW, 0, &x, &y, &z, &boolean));
    CHECK(budget.remaining == 21 && budget.work == 3);
    CHECK(cetta_big_set_i64(&y, 18));
    CHECK(lean_compute_nat(&budget, SHL, 0, &x, &y, &z, &boolean));
    CHECK(budget.remaining == 18 && budget.work == 6);
    CHECK(!lean_compute_nat(&budget, SHL, 0, &x, &y, &z, &boolean));
    CHECK(budget.status == LEAN_RESOURCE && budget.limit == LEAN_TOO_LARGE && budget.work == 6);
    budget = (LeanKernel){.remaining=UINT64_MAX};
    CHECK(cetta_big_set_i64(&y, INT64_MAX));
    CHECK(!lean_compute_nat(&budget, POW, 0, &x, &y, &z, &boolean));
    CHECK(budget.status == LEAN_RESOURCE && budget.limit == LEAN_TOO_LARGE && !budget.work);
    cetta_big_free(&x);
    cetta_big_free(&y);
    cetta_big_free(&z);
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
    e.version = lean_version("3.2.0");
    CHECK(!lean_replay(k, &e, k->nil, term, prop));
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

/* A longer visible telescope still needs every earlier typing proof.
 * Explicit work limits and observable traces keep their original groups. */
static bool long_products(LeanKernel *k) {
    bool grouped = k->group_products, sharing = k->retain_history;
    LeanTerm prop = k->prop, type = sort(k, succ(k, k->zero));
    const unsigned widths[] = {7, 12, LEAN_SPINE - 1, LEAN_SPINE, LEAN_SPINE + 1, 2 * LEAN_SPINE};
    for (unsigned pass = 0; pass < 3; ++pass) {
        k->group_products = pass != 0;
        k->retain_history = pass == 2;
        unsigned limit = !pass ? LEAN_ARGUMENTS : pass == 1 ? LEAN_OBSERVED_SPINE : LEAN_SPINE;
        for (size_t j = 0; j < sizeof widths / sizeof *widths; ++j) {
            unsigned n = widths[j];
            lean_begin(k, k->nil);
            LeanTerm fn = var(k, n-2);
            for (unsigned i = n-1; i; --i) fn = lam(k, var(k, i-1), fn);
            LeanTerm call = app(k, lam(k, type, fn), prop);
            LeanTerm arg = var(k, 0);
            for (unsigned i = 1; i < n; ++i) {
                arg = pi(k, prop, arg);
                call = app(k, call, arg);
            }
            LeanProof id = lean_infer(k, k->nil, call);
            CHECK(id && result(k, id) == prop);
            const LeanStep *root = lean_step(k, id);
            LeanEvidence e = lean_evidence(k, id);
            CHECK(lean_replay(k, &e, k->nil, call, prop));
            if (!pass) {
                CHECK(root->why == LT_APP && !e.input_count);
                continue;
            }
            unsigned count = (n < limit ? n : limit) + 1;
            CHECK(root->why == LT_SPINE && root->premise[1] == count);
            size_t start = root->premise[0];
            CHECK(start + count == e.input_count);
            LeanProof *inputs = malloc(e.input_count * sizeof *inputs);
            CHECK(inputs);
            memcpy(inputs, e.inputs, e.input_count * sizeof *inputs);
            e.inputs = inputs;
            for (unsigned i = 0; i < count; ++i) {
                LeanProof saved = inputs[start+i];
                inputs[start+i] = id;
                CHECK(!lean_replay(k, &e, k->nil, call, prop));
                inputs[start+i] = 0;
                CHECK(!lean_replay(k, &e, k->nil, call, prop));
                inputs[start+i] = inputs[start+(i+1)%count];
                CHECK(!lean_replay(k, &e, k->nil, call, prop));
                inputs[start+i] = saved;
            }
            CHECK(lean_replay(k, &e, k->nil, call, prop));
            free(inputs);
        }
    }
    k->group_products = grouped;
    k->retain_history = sharing;
    lean_begin(k, k->nil);
    return !k->status;
}

/* A fresh product segment must supply all its premises, including the last
 * argument when the result type ignores it. The input sequence is part of
 * the borrowed evidence. No appeal to the producer's lookup table. */
static bool spine_controls(LeanKernel *k) {
    lean_begin(k, k->nil);
    LeanTerm prop = k->prop, type = sort(k, succ(k, k->zero));
    LeanTerm a = pi(k, prop, var(k, 0)), b = pi(k, prop, a);
    LeanTerm fn = var(k, 4);
    for (unsigned j = 5; j; --j) fn = lam(k, var(k, j-1), fn);
    fn = lam(k, type, fn);
    LeanTerm actual[] = {fn, prop, a, b, a, b, a}, call = fn;
    LeanProof ids[7];
    for (unsigned j = 0; j < 7; ++j) {
        ids[j] = lean_infer(k, k->nil, actual[j]);
        CHECK(ids[j]);
        if (j) call = app(k, call, actual[j]);
    }
    LeanProof id = lean_application(k, k->nil, call, prop, ids, 7);
    CHECK(id && lean_step(k, id)->why == LT_SPINE);
    LeanEvidence e = lean_evidence(k, id);
    CHECK(e.input_count == 7 && lean_replay(k, &e, k->nil, call, prop));
    LeanStep bad = *lean_step(k, id);
    bad.premise[0] = UINT32_MAX;
    CHECK(!lean_validate(k, &bad));
    bad = *lean_step(k, id);
    bad.premise[1] = UINT32_MAX;
    CHECK(!lean_validate(k, &bad));
    bad = *lean_step(k, id);
    bad.premise[2] = ids[0];
    CHECK(!lean_validate(k, &bad));
    bad = *lean_step(k, id);
    bad.b = type;
    CHECK(!lean_validate(k, &bad));
    e.inputs = NULL;
    CHECK(!lean_replay(k, &e, k->nil, call, prop));
    LeanProof changed[8];
    e.inputs = changed;
    for (unsigned i = 0; i < 7; ++i) changed[i] = ids[i];
    for (unsigned i = 0; i < 7; ++i) {
        changed[i] = id;
        CHECK(!lean_replay(k, &e, k->nil, call, prop));
        changed[i] = 0;
        CHECK(!lean_replay(k, &e, k->nil, call, prop));
        changed[i] = ids[i];
    }
    changed[6] = ids[5];
    CHECK(!lean_replay(k, &e, k->nil, call, prop));
    changed[6] = ids[6];
    changed[7] = ids[6];
    e.input_count = 8;
    CHECK(!lean_replay(k, &e, k->nil, call, prop));
    e.input_count = 6;
    CHECK(!lean_replay(k, &e, k->nil, call, prop));
    e.input_count = 7;
    CHECK(lean_replay(k, &e, k->nil, call, prop));

    /* The later premises read assumptions too far out for a bit mask.
     * Changing a used one must invalidate transport, even when the term
     * is definitionally constant in that argument. */
    lean_begin(k, k->nil);
    LeanTerm g = k->nil, changed5 = k->nil, changed6 = k->nil, other = k->nil;
    for (uint32_t j = 128; j--;) {
        g = extend(k, g, prop);
        changed5 = extend(k, changed5, j == 65 ? type : prop);
        changed6 = extend(k, changed6, j == 109 ? type : prop);
        other = extend(k, other, j == 80 ? type : prop);
    }
    fn = var(k, 5);
    for (unsigned j = 0; j < 6; ++j) fn = lam(k, prop, fn);
    uint32_t indices[] = {1, 0, 3, 5, 65, 109};
    ids[0] = lean_infer(k, g, fn);
    call = fn;
    for (unsigned i = 0; i < 6; ++i) {
        LeanTerm x = var(k, indices[i]);
        ids[i+1] = lean_infer(k, g, x);
        call = app(k, call, x);
    }
    id = lean_application(k, g, call, prop, ids, 7);
    CHECK(id);
    CHECK(!lean_validate(k, &(LeanStep){LT_CONTEXT,0,changed5,call,prop,{id}}));
    CHECK(!lean_validate(k, &(LeanStep){LT_CONTEXT,0,changed6,call,prop,{id}}));
    LeanProof transport = lean_issue(k, (LeanStep){LT_CONTEXT,0,other,call,prop,{id}});
    CHECK(transport);
    e = lean_evidence(k, transport);
    CHECK(lean_replay(k, &e, other, call, prop));
    lean_begin(k, k->nil);
    CHECK(k->graph.input_count == 0);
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
    /* Irrelevance of p and q does not read the innermost definition.
     * Replacing it leaves this conversion and its direction valid. */
    copy.context = left;
    CHECK(lean_validate(k, &copy));
    LeanProof local = lean_issue(k, copy);
    CHECK(local && lean_validate(k, &(LeanStep){LE_CONTEXT,0,right,p,q,{local}}));
    CHECK(!lean_validate(k, &(LeanStep){LE_CONTEXT,0,bad,p,q,{local}}));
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

static LeanTerm define(LeanKernel *k, const char *name, LeanTerm type, LeanTerm value, uint32_t height) {
    LeanDecl d = {.kind=value ? LD_DEF : LD_AXIOM, .name=lean_name(k, name), .params=k->nil,
                  .type=type, .value=value, .height=height};
    return lean_install(k, &d) ? mono(k, d.name) : 0;
}

/* Let every search that may be given up run out after each number of
 * steps. The calls discard the second argument, and the first takes many
 * unfoldings, so an abandoned comparison has to be taken up again. A
 * number next to a local variable starts an evaluation on the way. */
static bool attempt_controls(LeanKernel *k) {
    lean_begin(k, k->nil);
    size_t before = k->count;
    LeanTerm binary = pi(k, k->prop, pi(k, k->prop, k->prop));
    LeanTerm yes = define(k, "P", k->prop, 0, 0), no = define(k, "Q", k->prop, 0, 0), name = yes;
    LeanTerm choose = define(k, "choose", binary, lam(k, k->prop, lam(k, k->prop, var(k, 1))), 1);
    char label[8];
    for (uint32_t i = 0; i < 24; ++i) {
        snprintf(label, sizeof label, "n%u", i);
        name = define(k, label, k->prop, name, i+1);
    }
    LeanTerm five = LEAN_NODE(k, L_NAT, small(k, 5)), scope = extend(k, k->nil, k->prop);
    CHECK(name && choose);
    uint64_t usual = k->attempt;
    for (k->attempt = 1; k->attempt < 300; ++k->attempt) {
        LeanTerm x = app2(k, choose, name, yes), y = app2(k, choose, yes, no), z = app2(k, choose, no, yes);
        lean_begin(k, k->nil);
        CHECK(!lean_compare(k, k->nil, x, z) && !k->status && !k->attempts);
        CHECK(lean_compare(k, k->nil, x, y) && lean_compare(k, k->nil, name, yes) && !k->status);
        LeanProof typed = lean_infer(k, k->nil, lam(k, x, var(k, 0)));
        LeanTerm goal = pi(k, y, z), same = pi(k, y, y);
        CHECK(!lean_cast(k, typed, lean_compare(k, k->nil, result(k, typed), goal)));
        LeanProof cast = lean_cast(k, typed, lean_compare(k, k->nil, result(k, typed), same));
        LeanEvidence view = lean_evidence(k, cast);
        CHECK(lean_justify(k, cast, k->nil, lam(k, x, var(k, 0)), same));
        CHECK(lean_replay(k, &view, k->nil, lam(k, x, var(k, 0)), same));
        lean_begin(k, k->nil);
        CHECK(lean_compare(k, scope, app2(k, choose, name, app2(k, choose, var(k, 0), no)),
                           app2(k, choose, yes, five)) && !k->status);
        CHECK(!lean_compare(k, scope, app2(k, choose, var(k, 0), yes), five) && !k->status);
    }
    k->attempt = usual;
    lean_restore(k, before, 0);
    return !k->status;
}

/* Two proof variables of the same proposition, plus two arbitrary
 * inhabitants whose equality is proved in their own extended context.
 * Check the open and closed case and change one premise at a time. */
static bool uniqueness_controls(LeanKernel *k) {
    const LeanVersion *previous = k->version;
    size_t before = k->count;
    LeanTerm closed = define(k, "Proposition", k->prop, 0, 0);
    CHECK(closed);
    for (unsigned i = 0; i < 2; ++i) {
        k->version = lean_version("3.2.0");
        lean_begin(k, k->nil);
        LeanTerm g = extend(k, k->nil, k->prop);
        LeanTerm x = var(k, 1), y = var(k, 0);
        g = extend_twice(k, g, i ? closed : y);
        LeanProof left = lean_infer(k, g, x), right = lean_infer(k, g, y);
        CHECK(left && right && result(k, left) == result(k, right));
        LeanTerm type = result(k, left);
        LeanTerm under = extend_twice(k, i ? k->nil : g, type);
        LeanProof same = lean_proof_equality(k, under, x, y);
        LeanProof other = lean_proof_equality(k, g, x, y);
        CHECK(same && other);
        LeanStep step = {LE_UNIQUE,0,g,x,y,{left,right,same}};
        CHECK(lean_validate(k, &step));
        step.premise[2] = other;
        CHECK(!lean_validate(k, &step));
        step.premise[2] = lean_symm(k, same);
        CHECK(!lean_validate(k, &step));
        step.premise[2] = same;
        step.premise[0] = right;
        CHECK(!lean_validate(k, &step));
        step.premise[0] = left;
        k->version = previous;
        CHECK(!lean_validate(k, &step));
    }
    lean_restore(k, before, 0);
    return !k->status;
}

static bool add_checked(LeanKernel *k, const char *name, LeanTerm params,
                        LeanTerm type, LeanTerm value, LeanDeclKind kind) {
    LeanDecl d = {.kind=kind, .name=lean_name(k,name), .params=params,
                  .type=type, .value=value};
    bool ok = lean_admit(k,&(LeanBlock){.decls=&d,.size=1});
    if (ok) ++k->checked;
    return ok;
}

/* The next argument must have type (y : A) → (fun X => X) A.
 * The identity checks only after the backwards beta at its body.
 * The checked prefix supplies A outside the remaining binder. */
static bool supplied_domain_controls(void) {
    LeanKernel kernel, *k = &kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_SEALED};
    CHECK(lean_init(k, &opts));
    k->document = k->group_products = k->retain_history = k->support_only = true;
    LeanTerm nil = k->nil, type = sort(k, succ(k, k->zero));
    LeanTerm higher = sort(k, succ(k, succ(k, k->zero)));
    LeanTerm x = var(k, 0), y = var(k, 1);
    LeanTerm target = app(k, lam(k, type, x), y);
    LeanTerm argument_type = pi(k, x, target);
    LeanTerm fn = lam(k, type, lam(k, argument_type, x));
    LeanDecl probe = {.kind=LD_DEF, .name=lean_name(k, "suppliedDomain"), .params=nil,
                      .type=type, .value=k->prop};
    lean_start_value(k, &probe);
    CHECK(k->graph.support_only);
    LeanTerm outer = define_local(k, nil, type, k->prop);
    LeanTerm g = extend(k, outer, type), body = extend(k, g, x);
    LeanTerm call = app(k, app(k, fn, x), lam(k, x, x));
    CHECK(lean_justify(k, lean_infer(k, g, call), g, call, argument_type));
    LeanProof converted = 0;
    for (size_t j = 0; j < k->graph.size; ++j) {
        const LeanStep *s = &k->graph.nodes[j];
        if (s->why == LT_CONV && s->context == body && s->a == x && s->b == target)
            converted = j + 1;
    }
    CHECK(lean_justify(k, converted, body, x, target));
    CHECK(!lean_memo_get(k, &k->graph.inferred, lean_key(body, target)));
    LeanTerm other = extend(k, outer, higher);
    CHECK(!lean_validate(k, &(LeanStep){LT_CONTEXT,0,extend(k, other, x),x,target,{converted}}));
    CHECK(!lean_infer(k, other, call));
    CHECK(!lean_infer(k, g, app(k, app(k, fn, y), lam(k, x, x))));
    CHECK(!lean_infer(k, g, app(k, app(k, fn, x), lam(k, y, x))));
    /* A discarded argument need not typecheck. The conversion alone
     * cannot transport formation to this different target. */
    LeanTerm bad = app(k, lam(k, type, var(k, 2)), type);
    LeanProof p = lean_infer(k, body, x), reverse = lean_symm(k, lean_mk_beta(k, body, bad));
    CHECK(reverse && lean_step(k, reverse)->a == y);
    CHECK(!lean_mk_conv(k, p, reverse, 0));
    CHECK(!lean_check(k, body, x, bad));
    CHECK(!k->status);

    /* Two earlier arguments, then two remaining binders. The first
     * argument is now #3. The second refers to a local definition. */
    lean_start_value(k, &probe);
    g = define_local(k, extend(k, nil, type), type, k->prop);
    target = app(k, lam(k, type, x), var(k, 3));
    LeanTerm binary = pi(k, y, pi(k, y, target));
    LeanTerm two = lam(k, type, lam(k, type, lam(k, binary, x)));
    LeanTerm take_first = lam(k, y, lam(k, y, y));
    LeanTerm prefix = app(k, app(k, two, y), x);
    body = extend(k, extend(k, g, y), y);
    call = app(k, prefix, take_first);
    CHECK(lean_justify(k, lean_infer(k, g, call), g, call, binary));
    CHECK(!lean_memo_get(k, &k->graph.inferred, lean_key(body, target)));
    CHECK(!lean_infer(k, g, app(k, prefix, lam(k, y, lam(k, y, x)))));
    CHECK(!lean_infer(k, g, app(k, app(k, app(k, two, x), y), take_first)));
    CHECK(!k->status);

    /* An outer read at index 60 no longer fits after entering y.
     * The ordinary sparse support path still checks the entire call. */
    lean_start_value(k, &probe);
    g = nil;
    for (unsigned j = 0; j < 61; ++j) g = extend(k, g, type);
    LeanTerm arg = var(k, 60);
    body = extend(k, g, arg);
    target = app(k, lam(k, type, x), var(k, 61));
    call = app(k, app(k, fn, arg), lam(k, arg, x));
    CHECK(lean_justify(k, lean_infer(k, g, call), g, call, pi(k, arg, target)));
    CHECK(lean_memo_get(k, &k->graph.inferred, lean_key(body, target)));
    CHECK(!k->status);

    /* A hidden earlier use of a template must not taint a visible
     * later declaration. They share the graph and its universe vector. */
    CHECK(add_checked(k, "secret", nil, type, k->prop, LD_OPAQUE));
    LeanTerm opaque = mono(k, lean_name(k, "secret"));
    LeanTerm wrapper = lam(k, type, lam(k, argument_type, k->prop));
    call = app(k, app(k, wrapper, x), lam(k, x, x));
    LeanTerm plain = lam(k, type, lam(k, type, call));
    LeanTerm hidden = LEAN_NODE(k, L_LET, type, opaque, bind_term(k, plain));
    LeanTerm statement = pi(k, type, pi(k, type, type));
    CHECK(add_checked(k, "secretUse", nil, statement, hidden, LD_DEF));
    CHECK(k->hidden && k->decls[k->count-1].hidden);
    uint32_t stamp = k->graph.stamp;
    CHECK(add_checked(k, "plainUse", nil, statement, plain, LD_DEF));
    CHECK(!k->hidden && !k->decls[k->count-1].hidden && k->graph.stamp == stamp);
    CHECK(k->graph.history->before);
    lean_destroy(k);
    return true;
}

/* Compare an application in both orientations, with a different
 * direction at each edge. A backward beta still needs the target's
 * formation, even if the outermost edge goes forward. */
static bool grouped_congruence_controls(void) {
    LeanKernel kernel, *k = &kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_SEALED};
    CHECK(lean_init(k, &opts));
    k->document = k->group_products = k->retain_history = k->support_only = true;
    LeanTerm nil = k->nil, prop = k->prop, type = sort(k, succ(k, k->zero));
    LeanTerm x = var(k, 0), y = var(k, 1);
    LeanTerm fn = lam(k, type, lam(k, type, y));
    LeanTerm beta = app(k, lam(k, type, x), prop);
    LeanTerm left = app2(k, fn, prop, beta), right = app2(k, fn, beta, prop);
    LeanTerm g = extend(k, nil, left);
    LeanDecl probe = {.kind=LD_DEF, .name=lean_name(k, "congruence"), .params=nil,
                      .type=type, .value=prop};
    lean_start_value(k, &probe);
    LeanSpineScope scope = lean_spine_scope(k), initial = scope;
    LeanProof down = lean_mk_beta(k, g, beta), up = lean_symm(k, down);
    LeanComparedEdge edge[] = {{left,right,down,false}, {first(k,left),first(k,right),up,false}};
    LeanProof p = lean_mk_spine_eq(k, g, scope, 0, edge, 2);
    CHECK(p && lean_converted(k, p, g, left) == right && !lean_step(k, p)->directions);
    LeanProof variable = lean_infer(k, g, x);
    CHECK(variable && !lean_mk_conv(k, variable, p, 0));
    CHECK(lean_mk_conv(k, variable, p, lean_expose(k, lean_infer(k, g, right), L_SORT)));
    edge[1].proof = down;
    CHECK(!lean_mk_spine_eq(k, g, scope, 0, edge, 2));
    edge[1].proof = up;
    edge[0].right = left;
    CHECK(!lean_mk_spine_eq(k, g, scope, 0, edge, 2));
    edge[0].right = right;
    CHECK(!lean_mk_spine_eq(k, nil, scope, 0, edge, 2));
    CHECK(!lean_mk_spine_eq(k, g, scope, up, edge, 2));
    CHECK(!lean_mk_spine_eq(k, g, scope, 0, edge, LEAN_SPINE+1));

    /* A nonidentical prefix needs a proof of that precise change.
     * The identical arguments contribute no further direction. */
    LeanTerm signature = pi(k, type, pi(k, type, type));
    LeanTerm exposed = app(k, lam(k, signature, x), fn);
    LeanTerm wrapped = app2(k, exposed, prop, prop), plain = app2(k, fn, prop, prop);
    LeanComparedEdge equal[] = {{wrapped,plain,0,false},
                                {first(k,wrapped),first(k,plain),0,false}};
    CHECK(!lean_mk_spine_eq(k, g, scope, 0, equal, 2));
    LeanProof prefix = lean_mk_beta(k, g, exposed);
    LeanProof shared = lean_mk_spine_eq(k, g, scope, prefix, equal, 2);
    CHECK(shared && lean_step(k, shared)->directions == LE_FORWARD);
    CHECK(!lean_mk_spine_eq(k, g, scope, lean_symm(k, prefix), equal, 2));

    /* The second argument has type Prop. Replacing the first argument
     * changes that required type while the second term stays identical. */
    LeanTerm dep = lam(k, type, lam(k, x, x)), val = pi(k, prop, x);
    LeanTerm other = pi(k, prop, prop);
    LeanTerm good = app2(k, dep, prop, val), wrong = app2(k, dep, other, val);
    LeanComparedEdge changed[] = {{good, wrong, 0, false},
                                 {first(k, good), first(k, wrong), 0, false}};
    CHECK(lean_check(k, nil, good, prop));
    CHECK(lean_infer(k, nil, first(k, wrong)) && !lean_infer(k, nil, wrong));
    CHECK(!lean_mk_spine_eq(k, nil, scope, 0, changed, 2));
    changed[1].proof = lean_refl(k, nil, prop);
    CHECK(!lean_mk_spine_eq(k, nil, scope, 0, changed, 2));

    /* A distant lookup survives an unchanged outer argument. */
    LeanTerm old = define_local(k, nil, type, prop), newer = define_local(k, nil, type, other);
    for (unsigned j = 0; j < 65; ++j) {
        old = extend(k, old, prop);
        newer = extend(k, newer, prop);
    }
    LeanTerm far = var(k, 65), a = app2(k, fn, far, prop), b = app2(k, fn, prop, prop);
    LeanProof read = lean_mk_lookup(k, old, far);
    LeanComparedEdge distant[] = {{a,b,0,false}, {first(k,a),first(k,b),read,false}};
    LeanProof moved = lean_mk_spine_eq(k, old, scope, 0, distant, 2);
    CHECK(read && moved && lean_step(k, moved)->directions == LE_FORWARD);
    CHECK(!lean_validate(k, &(LeanStep){LE_CONTEXT,0,newer,a,b,{moved}}));

    /* The next graph can reuse the same proof indices. A later
     * collection can also recycle the same syntax identifiers. */
    lean_start_value(k, &probe);
    CHECK(lean_mk_beta(k, g, beta) == down && lean_symm(k, down) == up);
    CHECK(!lean_mk_spine_eq(k, g, scope, 0, edge, 2));
    scope = lean_spine_scope(k);
    CHECK(lean_mk_spine_eq(k, g, scope, 0, edge, 2));
    size_t pinned = tc_terms_extent(k->terms);
    LeanTerm expired = small(k, 123456);
    lean_release_scratch(k);
    tc_binder_forget_recycled(k->binder);
    CHECK(tc_terms_collect(k->terms, pinned, NULL, 0));
    CHECK(small(k, 654321) == expired);
    lean_start_value(k, &probe);
    CHECK(lean_mk_beta(k, g, beta) == down && lean_symm(k, down) == up);
    CHECK(initial.stamp == k->graph.stamp && initial.collection != k->terms->collections);
    CHECK(!lean_mk_spine_eq(k, g, initial, 0, edge, 2));
    CHECK(!lean_mk_spine_eq(k, g, scope, 0, edge, 2));
    CHECK(lean_mk_spine_eq(k, g, lean_spine_scope(k), 0, edge, 2));
    CHECK(!k->status);
    size_t before = k->graph.size;
    k->remaining = 1;
    CHECK(!lean_mk_spine_eq(k, g, lean_spine_scope(k), 0, edge, 2));
    CHECK(k->status == LEAN_RESOURCE && k->limit == LEAN_SPENT && k->graph.size == before);
    lean_destroy(k);
    return true;
}

/* Add declarations and local definitions above a checked open lambda.
 * The domain and dependent body type must both move. */
static bool shifted_typing_controls(void) {
    LeanKernel kernel, *k = &kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_SEALED};
    CHECK(lean_init(k, &opts));
    k->document = k->group_products = k->retain_history = k->support_only = true;
    LeanTerm nil = k->nil, prop = k->prop, type = sort(k, succ(k, k->zero));
    LeanTerm x = var(k, 0), y = var(k, 1), f = lam(k, x, x);
    LeanTerm other = pi(k, prop, prop);
    LeanDecl probe = {.kind=LD_DEF, .name=lean_name(k, "shiftedTyping"), .params=nil,
                      .type=type, .value=prop};
    lean_start_value(k, &probe);
    LeanTerm base = define_local(k, nil, type, prop);
    LeanTerm g = extend(k, define_local(k, base, type, prop), prop);
    LeanProof original = lean_infer(k, base, f);
    CHECK(lean_justify(k, original, base, f, pi(k, x, y)));
    for (unsigned j = 1; j <= 160; ++j) CHECK(lift(k, f, j));
    tc_binder_forget_recycled(k->binder);
    LeanTerm subject = lift(k, f, 2), expected = pi(k, var(k, 2), var(k, 3));
    LeanProof p = lean_infer(k, g, subject);
    CHECK(lean_justify(k, p, g, subject, expected) && lean_step(k, p)->why == LT_WEAKEN);
    CHECK(!lean_validate(k, lean_step(k, p)));
    CHECK(!lean_validate(k, &(LeanStep){LT_WEAKEN,0,g,subject,expected,{original}}));
    LeanTerm changed = define_local(k, nil, type, other);
    LeanTerm different = extend(k, define_local(k, changed, type, prop), prop);
    CHECK(!lean_reuse_typing(k, different, subject));
    CHECK(!lean_validate(k, &(LeanStep){LT_CONTEXT,0,different,subject,expected,{p}}));
    /* A fresh definition belongs to the new prefix. No old read can
     * name it. A changed definition in the old suffix was refused. */
    LeanTerm sibling = extend(k, define_local(k, base, type, other), prop);
    CHECK(lean_justify(k, lean_reuse_typing(k, sibling, subject), sibling, subject, expected));
    LeanTerm broken = extend(k, extend(k, nil, prop), x);
    broken = extend(k, define_local(k, broken, type, prop), prop);
    CHECK(!lean_infer(k, broken, subject) && !k->status);

    /* The shift reaches the last shallow bit, crosses it, and then
     * crosses 63/64 in sparse support. A changed slot still blocks
     * transport, while an unused new declaration does not. */
    const unsigned indices[] = {59, 60, 63};
    for (unsigned j = 0; j < sizeof indices / sizeof *indices; ++j) {
        unsigned i = indices[j];
        lean_start_value(k, &probe);
        tc_binder_forget_recycled(k->binder);
        base = extend(k, nil, type);
        changed = extend(k, nil, prop);
        for (unsigned n = 0; n < i; ++n) {
            base = extend(k, base, prop);
            changed = extend(k, changed, prop);
        }
        f = lam(k, var(k, i), x);
        CHECK(lean_infer(k, base, f));
        g = extend(k, base, type);
        subject = lift(k, f, 1);
        expected = pi(k, var(k, i+1), var(k, i+2));
        p = lean_infer(k, g, subject);
        CHECK(lean_justify(k, p, g, subject, expected));
        CHECK(lean_step(k, p)->why == (i == 59 ? LT_WEAKEN : LT_LAM));
        CHECK(!lean_validate(k, &(LeanStep){LT_CONTEXT,0,extend(k, changed, type),subject,expected,{p}}));
        CHECK(lean_validate(k, &(LeanStep){LT_CONTEXT,0,extend(k, base, prop),subject,expected,{p}}));
    }

    /* A changed unused declaration permits transport to the actual
     * ancestor before the lift. The two steps have distinct scopes. */
    lean_start_value(k, &probe);
    tc_binder_forget_recycled(k->binder);
    base = extend(k, extend(k, nil, prop), type);
    LeanTerm peer = extend(k, extend(k, nil, type), type);
    g = extend(k, peer, prop);
    f = lam(k, x, x);
    CHECK(lean_infer(k, base, f));
    subject = lift(k, f, 1);
    expected = pi(k, y, var(k, 2));
    CHECK(!lean_memo_get(k, &k->graph.inferred, lean_key(peer, f)));
    p = lean_infer(k, g, subject);
    CHECK(lean_justify(k, p, g, subject, expected) && lean_step(k, p)->why == LT_WEAKEN);
    CHECK(p > 1 && lean_step(k, p-1)->why == LT_CONTEXT && lean_step(k, p-1)->context == peer);
    CHECK(lean_memo_get(k, &k->graph.inferred, lean_key(peer, f)) == p-1);
    LeanTerm adjacent = extend(k, peer, type);
    p = lean_reuse_typing(k, adjacent, subject);
    CHECK(lean_justify(k, p, adjacent, subject, expected) && lean_step(k, p)->why == LT_CONTEXT);

    /* A live syntax hint cannot revive an earlier graph or a hidden
     * proof in the now visible part of a declaration. */
    lean_start_value(k, &probe);
    base = extend(k, nil, type);
    g = extend(k, base, prop);
    f = lam(k, x, x);
    subject = lift(k, f, 3);
    g = extend(k, extend(k, g, type), prop);
    k->hidden = true;
    CHECK(lean_infer(k, base, f) && lean_reuse_typing(k, g, subject));
    k->hidden = false;
    CHECK(!lean_reuse_typing(k, g, subject));
    lean_start_value(k, &probe);
    CHECK(!lean_reuse_typing(k, g, subject));
    k->support_only = false;
    lean_start_value(k, &probe);
    CHECK(lean_infer(k, base, f) && !lean_reuse_typing(k, g, subject));
    p = lean_infer(k, g, subject);
    LeanEvidence view = lean_evidence(k, p);
    CHECK(p && lean_step(k, p)->why == LT_LAM &&
          lean_replay(k, &view, g, subject, pi(k, var(k, 3), var(k, 4))));
    CHECK(!k->status);

    /* A large displacement is checked before any mask shift. */
    k->support_only = true;
    lean_start_value(k, &probe);
    tc_binder_forget_recycled(k->binder);
    CHECK(lean_infer(k, base, f));
    g = base;
    for (unsigned n = 0; n < 64; ++n) g = extend(k, g, prop);
    subject = lift(k, f, 64);
    p = lean_infer(k, g, subject);
    CHECK(lean_justify(k, p, g, subject, pi(k, var(k, 64), var(k, 65))));
    CHECK(lean_step(k, p)->why == LT_LAM);

    /* Neither toggling the policy nor changing the vector or version
     * can turn an old hint into a proof in the new view. */
    lean_start_value(k, &probe);
    CHECK(lean_infer(k, base, f));
    g = extend(k, base, prop);
    subject = lift(k, f, 1);
    size_t before = k->graph.size;
    k->policy = CETTA_LEAN_PROFILE_OPEN;
    CHECK(!lean_reuse_typing(k, g, subject));
    k->policy = opts.profile;
    k->parameters = LEAN_TUPLE(k, k->nat);
    CHECK(!lean_reuse_typing(k, g, subject));
    k->parameters = nil;
    const LeanVersion *edition = k->version;
    k->version = lean_version("3.2.0");
    CHECK(k->version && k->version != edition && !lean_reuse_typing(k, g, subject));
    k->version = edition;
    CHECK(!k->status && k->graph.size == before);
    k->remaining = 0;
    CHECK(!lean_reuse_typing(k, g, subject));
    CHECK(k->status == LEAN_RESOURCE && k->limit == LEAN_SPENT && k->graph.size == before);
    lean_destroy(k);
    return true;
}

static bool lambda_domain_controls(void) {
    LeanKernel kernel, *k = &kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_SEALED};
    CHECK(lean_init(k, &opts));
    k->document = k->group_products = k->retain_history = true;
    LeanTerm nil = k->nil, type = sort(k, succ(k, k->zero));
    LeanTerm upper = sort(k, succ(k, succ(k, k->zero)));
    LeanTerm x = var(k, 0), y = var(k, 1);
    LeanTerm term = lam(k, type, x);
    LeanTerm beta = app(k, lam(k, upper, x), type);
    LeanTerm expected = pi(k, type, beta);
    LeanDecl d = {.kind=LD_DEF, .name=lean_name(k, "directLambda"),
                  .params=nil, .type=expected, .value=term};
    lean_start_value(k, &d);
    CHECK(k->graph.history && k->graph.history->active);

    /* A converted body checks at the requested type. Inference still
     * returns the type determined by the body before conversion. */
    LeanProof id = lean_check(k, nil, term, expected);
    CHECK(id && lean_step(k, id)->why == LT_LAM);
    LeanEvidence view = lean_evidence(k, id);
    CHECK(lean_replay(k, &view, nil, term, expected));
    LeanProof inferred = lean_infer(k, nil, term);
    CHECK(inferred && result(k, inferred) == pi(k, type, type));

    /* A proposed result must contain precisely the canonical binder
     * marker and one child. Its body alone cannot identify a product. */
    LeanProof domain_ok = lean_infer(k, nil, type);
    LeanProof body_ok = lean_infer(k, extend(k, nil, type), x);
    LeanTerm integer = tc_integer(k->terms, TC_BINDER_LAMBDA);
    LeanTerm marker = tc_binding(k->terms, TC_BINDER_LAMBDA);
    LeanTerm alternate = LEAN_NODE(k, L_PI, type, LEAN_TUPLE(k, integer, type));
    LeanTerm extra = LEAN_NODE(k, L_PI, type, LEAN_TUPLE(k, marker, type, k->prop));
    LeanProof lent = lean_mk_lam_at(k, nil, term, domain_ok, body_ok, result(k, inferred));
    CHECK(lent && lean_validate(k, lean_step(k, lent)));
    CHECK(integer != marker && !lean_mk_lam_at(k, nil, term, domain_ok, body_ok, alternate));
    CHECK(!lean_mk_lam_at(k, nil, term, domain_ok, body_ok, extra));
    CHECK(!lean_mk_lam_at(k, nil, term, domain_ok, body_ok, pi(k, type, k->prop)));
    CHECK(!lean_mk_lam_at(k, nil, term, domain_ok, body_ok, pi(k, upper, type)));

    /* Under two binders the requested codomain refers to the earlier
     * binder. Substituting the more recent index must fail. */
    LeanTerm polymorphic = lam(k, type, lam(k, x, x));
    LeanTerm good = pi(k, type, pi(k, x, y));
    LeanTerm changed = pi(k, type, pi(k, x, x));
    LeanTerm universe = pi(k, upper, pi(k, x, y));
    LeanTerm wrong_domain = pi(k, type, pi(k, type, y));
    id = lean_check(k, nil, polymorphic, good);
    CHECK(id && lean_step(k, id)->why == LT_LAM);
    view = lean_evidence(k, id);
    CHECK(lean_replay(k, &view, nil, polymorphic, good));
    LeanStep *copy = malloc(view.count * sizeof *copy);
    CHECK(copy);
    memcpy(copy, view.nodes, view.count * sizeof *copy);
    view.nodes = copy;
    LeanTerm mismatches[] = {changed, universe, wrong_domain};
    for (unsigned j = 0; j < sizeof mismatches / sizeof *mismatches; ++j) {
        copy[id-1].b = mismatches[j];
        CHECK(!lean_replay(k, &view, nil, polymorphic, mismatches[j]));
    }
    copy[id-1].b = good;
    copy[id-1].premise[1] = copy[id-1].premise[0];
    CHECK(!lean_replay(k, &view, nil, polymorphic, good));
    free(copy);
    CHECK(!lean_check(k, nil, polymorphic, changed));
    lean_destroy(k);
    return true;
}

static bool interleaved_parameters(void) {
    LeanKernel kernel, *k = &kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_SEALED};
    CHECK(lean_init(k,&opts));
    k->document = k->group_products = k->retain_history = true;
    LeanTerm nil = k->nil, p = k->prop, type = sort(k,succ(k,k->zero));
    LeanTerm us = LEAN_TUPLE(k,k->nat), vs = LEAN_TUPLE(k,k->eq);
    LeanTerm u = LEAN_NODE(k,L_PARAM,k->nat), v = LEAN_NODE(k,L_PARAM,k->eq);
    LeanTerm su = sort(k,u), tu = sort(k,succ(k,u));
    LeanTerm sv = sort(k,v), tv = sort(k,succ(k,v));
    CHECK(add_checked(k,"firstU",us,tu,su,LD_DEF));
    LeanProof old = k->graph.witness;
    size_t before = k->graph.size;
    CHECK(old && before && !k->graph.history->before);
    CHECK(add_checked(k,"differentV",vs,tv,sv,LD_DEF));
    CHECK(!k->graph.history->before && k->parameters == vs);
    CHECK(add_checked(k,"closed",nil,type,p,LD_DEF));
    CHECK(!k->graph.history->before && k->parameters == nil);
    CHECK(add_checked(k,"returnU",us,tu,su,LD_DEF));
    CHECK(k->parameters == us && k->graph.history->before == before && k->graph.witness == old);
    LeanEvidence e = lean_evidence(k,k->graph.witness);
    CHECK(lean_replay(k,&e,nil,su,tu));
    CHECK(!lean_replay(k,&e,nil,sv,tv));
    e.parameters = vs;
    CHECK(!lean_replay(k,&e,nil,su,tu));
    e.parameters = us;
    LeanStep *copy = malloc(e.count * sizeof *copy);
    CHECK(copy);
    memcpy(copy,e.nodes,e.count * sizeof *copy);
    copy[e.root-1].b = tv;
    e.nodes = copy;
    CHECK(!lean_replay(k,&e,nil,su,tu));
    free(copy);

    /* A changed saved member is not a continuous prefix. */
    k->decls[1].hidden = true;
    CHECK(add_checked(k,"changedV",vs,tv,sv,LD_DEF));
    CHECK(!k->graph.history->before);
    CHECK(add_checked(k,"againU",us,tu,su,LD_DEF));
    CHECK(!k->graph.history->before);
    CHECK(add_checked(k,"afterU",us,tu,su,LD_DEF));
    CHECK(k->graph.history->before);
    size_t cut = k->count, checked = k->checked;
    CHECK(add_checked(k,"temporary",nil,type,p,LD_DEF));
    lean_restore(k,cut,k->quot_seen);
    k->checked = checked;
    CHECK(add_checked(k,"afterRollback",us,tu,su,LD_DEF));
    CHECK(!k->graph.history->before);
    CHECK(add_checked(k,"beforeCollection",vs,tv,sv,LD_DEF));
    CHECK(tc_terms_collect(k->terms,tc_terms_extent(k->terms),NULL,0));
    CHECK(add_checked(k,"newPoolGeneration",us,tu,su,LD_DEF));
    CHECK(!k->graph.history->before);
    CHECK(add_checked(k,"anotherVector",vs,tv,sv,LD_DEF));
    k->version = lean_version("3.2.0");
    CHECK(add_checked(k,"newProfile",us,tu,su,LD_DEF));
    CHECK(!k->graph.history->before);
    CHECK(add_checked(k,"newV",vs,tv,sv,LD_DEF));
    k->group_products = false;
    CHECK(add_checked(k,"budgeted",us,tu,su,LD_DEF));
    CHECK(!k->graph.history->before && !k->graph.history->active);
    k->group_products = true;
    CHECK(add_checked(k,"afterBudget",vs,tv,sv,LD_DEF));
    CHECK(!k->graph.history->before);
    CHECK(!add_checked(k,"wrongLevel",us,tv,sv,LD_DEF));
    CHECK(k->status == LEAN_REFUSE);
    lean_release_scratch(k);
    CHECK(!k->paused && !k->graph.history);
    lean_destroy(k);
    return true;
}

static bool check_positive_history(void) {
    LeanKernel kernel, *k=&kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_SEALED};
    CHECK(lean_init(k,&opts));
    k->document = k->group_products = k->retain_history = true;
    LeanTerm nil=k->nil, prop=k->prop, type=sort(k,succ(k,k->zero)), x=var(k,0);
    CHECK(add_checked(k,"first",nil,type,prop,LD_DEF));
    LeanProof old=k->graph.witness;
    size_t before=k->graph.size;
    CHECK(k->graph.history && k->graph.history->reusable && old && old<=before);
    CHECK(add_checked(k,"second",nil,type,prop,LD_DEF));
    CHECK(k->graph.history->before==before && k->graph.witness==old);
    LeanEvidence e=lean_evidence(k,k->graph.witness);
    CHECK(lean_replay(k,&e,nil,prop,type));
    CHECK(!lean_replay(k,&e,nil,prop,prop));
    CHECK(!lean_replay(k,&e,extend(k,nil,prop),prop,type));

    /* A prior proof with one local does not type a variable in a
     * different telescope. Test both views after a normal extension. */
    LeanTerm p=extend(k,nil,prop), q=extend(k,nil,type);
    LeanProof local=lean_infer(k,p,x);
    CHECK(local && result(k,local)==prop);
    CHECK(add_checked(k,"third",nil,type,prop,LD_DEF));
    LeanProof newer=lean_infer(k,q,x);
    CHECK(newer && newer!=local && result(k,newer)==type);
    e=lean_evidence(k,newer);
    CHECK(lean_replay(k,&e,q,x,type));
    CHECK(!lean_replay(k,&e,p,x,type));

    /* The same open variable in the same scope can cite its earlier
     * typing. A different scope with the same de Bruijn index cannot. */
    LeanTerm identity = lam(k,prop,x), ident_type = pi(k,prop,prop);
    CHECK(add_checked(k,"openIdentity",nil,ident_type,identity,LD_DEF));
    LeanProof variable = tc_memo_get(&k->graph.inferred,lean_key(p,x));
    CHECK(variable && lean_justify(k,variable,p,x,prop));
    LeanTerm applied = lam(k,prop,app(k,identity,x));
    CHECK(add_checked(k,"openApplication",nil,ident_type,applied,LD_DEF));
    CHECK(tc_memo_get(&k->graph.inferred,lean_key(p,x)) == variable);
    CHECK(!lean_justify(k,variable,q,x,prop));
    e=lean_evidence(k,k->graph.witness);
    CHECK(lean_replay(k,&e,nil,applied,ident_type));
    /* Symmetry of an open beta contraction remains backward only. */
    LeanTerm redex = app(k,identity,x);
    LeanProof down = lean_compare(k,p,redex,x), up = lean_compare(k,p,x,redex);
    CHECK(down && up && lean_step(k,down)->directions == LE_FORWARD);
    CHECK(lean_step(k,up)->directions == LE_BACKWARD);
    CHECK(lean_converted(k,up,p,x)==redex && !lean_converted(k,up,q,x));

    /* A wide application uses every input retained with the old graph.
     * Mutating an input breaks replay at the new use. */
    LeanTerm a=pi(k,prop,x), b=pi(k,prop,a);
    LeanTerm fn=var(k,4);
    for (unsigned j=5;j;--j) fn=lam(k,var(k,j-1),fn);
    fn=lam(k,type,fn);
    LeanTerm argv[]={prop,a,b,a,b,a};
    LeanTerm call=lean_apply(k,fn,argv,6);
    CHECK(add_checked(k,"wide",nil,prop,call,LD_DEF));
    old=k->graph.witness;
    CHECK(lean_step(k,old)->why==LT_SPINE);
    CHECK(add_checked(k,"again",nil,prop,call,LD_DEF));
    CHECK(k->graph.witness==old && k->graph.input_count);
    e=lean_evidence(k,old);
    CHECK(lean_replay(k,&e,nil,call,prop));
    LeanProof *forged=malloc(sizeof(*forged)*e.input_count);
    CHECK(forged);
    memcpy(forged,e.inputs,sizeof(*forged)*e.input_count);
    forged[e.input_count-1]=old;
    e.inputs=forged;
    CHECK(!lean_replay(k,&e,nil,call,prop));
    free(forged);

    /* The reader drops an admitted proof body, retaining its checked
     * type. A change to the statement or visibility is different. */
    LeanTerm theorem=lam(k,prop,lam(k,x,x));
    LeanTerm theorem_type=pi(k,prop,pi(k,x,var(k,1)));
    CHECK(add_checked(k,"theorem",nil,theorem_type,theorem,LD_THM));
    before=k->graph.size;
    k->decls[k->count-1].value=0;
    CHECK(add_checked(k,"afterProof",nil,type,prop,LD_DEF));
    CHECK(k->graph.history->before==before);
    k->decls[k->count-1].hidden=true;
    CHECK(add_checked(k,"afterVisibility",nil,type,prop,LD_DEF));
    CHECK(!k->graph.history->before);
    k->decls[k->count-1].type=prop;
    CHECK(add_checked(k,"afterStatement",nil,type,prop,LD_DEF));
    CHECK(!k->graph.history->before);
    k->decls[k->count-2].type=type;
    CHECK(add_checked(k,"plainProof",nil,theorem_type,theorem,LD_THM));
    LeanTerm cited=mono(k, k->decls[k->count-1].name);
    CHECK(lean_theorem_body(k,cited)==theorem);
    k->decls[k->count-1].value=prop;
    CHECK(add_checked(k,"afterChangedProof",nil,type,prop,LD_DEF));
    CHECK(!k->graph.history->before);
    k->decls[k->count-2].value=theorem;
    const LeanVersion *old_profile = k->version;
    k->version=lean_version("3.2.0");
    CHECK(!lean_theorem_body(k,cited));
    k->version=old_profile;

    /* Each observer and each level vector has its own facts. */
    k->policy=CETTA_LEAN_PROFILE_OPEN;
    CHECK(add_checked(k,"open",nil,type,prop,LD_DEF));
    CHECK(!k->graph.history->before);
    k->version=lean_version("3.2.0");
    CHECK(k->version && add_checked(k,"revision",nil,type,prop,LD_DEF));
    CHECK(!k->graph.history->before);
    LeanTerm us=LEAN_TUPLE(k,k->nat), vs=LEAN_TUPLE(k,k->eq);
    LeanTerm u=LEAN_NODE(k,L_PARAM,k->nat);
    CHECK(add_checked(k,"universe",us,sort(k,succ(k,u)),sort(k,u),LD_DEF));
    CHECK(!k->graph.history->before);
    CHECK(!add_checked(k,"stale",vs,sort(k,succ(k,u)),sort(k,u),LD_DEF));
    CHECK(k->status==LEAN_REFUSE && !k->graph.history->reusable && !k->graph.size);
    k->status=LEAN_ACCEPT; k->reason=NULL;

    /* Referencing an opaque member must still mark the declaration
     * hidden. A later unrelated statement remains visible. */
    CHECK(add_checked(k,"opaque",nil,type,prop,LD_OPAQUE));
    CHECK(!k->graph.history->before);
    LeanTerm hidden=mono(k,lean_name(k,"opaque"));
    CHECK(add_checked(k,"useOpaque",nil,type,hidden,LD_DEF));
    CHECK(k->hidden && k->decls[k->count-1].hidden);
    CHECK(add_checked(k,"anotherOpaque",nil,type,hidden,LD_DEF));
    CHECK(k->hidden && k->decls[k->count-1].hidden);
    CHECK(add_checked(k,"visible",nil,type,prop,LD_DEF));
    CHECK(!k->hidden && !k->decls[k->count-1].hidden);

    /* An explicit budget and a receipt each get a fresh local graph. */
    k->group_products=false;
    CHECK(add_checked(k,"limited",nil,type,prop,LD_DEF));
    CHECK(!k->graph.history->active && !k->graph.history->before);
    k->group_products=true;
    k->retain_equations=true;
    CHECK(add_checked(k,"receipt",nil,type,prop,LD_DEF));
    CHECK(!k->graph.history->active && !k->graph.history->before);
    k->retain_equations=false;

    /* Reuse the same declaration name and index on another branch.
     * The old citation is no longer evidence for the new member. */
    before=k->count;
    size_t checked=k->checked;
    CHECK(add_checked(k,"branch",nil,type,prop,LD_DEF));
    LeanTerm member=mono(k,lean_name(k,"branch"));
    old=lean_infer(k,nil,member);
    CHECK(old && result(k,old)==type && lean_unfold(k,member)==prop);
    e=lean_evidence(k,old);
    CHECK(!e.input_count && lean_replay(k,&e,nil,member,type));
    LeanStep *saved=malloc(e.count*sizeof(*saved));
    CHECK(saved);
    memcpy(saved,e.nodes,e.count*sizeof(*saved)); e.nodes=saved;
    uint32_t stamp=k->graph.stamp;
    lean_restore(k,before,k->quot_seen);
    k->checked=checked;
    CHECK(stamp!=k->graph.stamp && !k->graph.history->active && !k->graph.size);
    CHECK(!lean_replay(k,&e,nil,member,type));
    CHECK(add_checked(k,"branch",nil,prop,a,LD_DEF));
    CHECK(!k->graph.history->before);
    CHECK(!lean_replay(k,&e,nil,member,type));
    free(saved);
    newer=lean_infer(k,nil,member);
    CHECK(newer && result(k,newer)==prop && lean_unfold(k,member)==a);
    CHECK(tc_terms_collect(k->terms,tc_terms_extent(k->terms),NULL,0));
    CHECK(add_checked(k,"afterCollection",nil,type,prop,LD_DEF));
    CHECK(!k->graph.history->before);
    k->checked=0;
    CHECK(add_checked(k,"anotherDocument",nil,type,prop,LD_DEF));
    CHECK(!k->graph.history->before);
    lean_destroy(k);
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
    CHECK(lean_history_open(&h, &opts));
    FILE *f = tmpfile();
    CHECK(f && fputs(prefix, f) >= 0 && fputs(citation, f) >= 0);
    rewind(f);
    LeanVerdict forward = lean_history_read(&h, f, &opts);
    CHECK(forward == LEAN_REFUSE && !h.size && h.kernel.line == 8);
    CHECK(!fclose(f));
    /* A complete declaration before a broken tail is local to the
     * query. A later branch cannot cite it, even after collection. */
    /* The document's profile is local to a temporary query. A committed
     * prefix fixes the profile before any new declaration is admitted. */
    const char upgraded[] = "{\"meta\":{\"format\":{\"version\":\"3.2.0\"}}}\n";
    const char *names = strchr(prefix, '\n') + 1;
    f = tmpfile();
    CHECK(f && fputs(upgraded, f) >= 0 && fputs(names, f) >= 0 && fputs(definition, f) >= 0);
    rewind(f);
    LeanObservation upgraded_answer;
    CHECK(lean_history_check(&h, f, false, &upgraded_answer) == LEAN_ACCEPT);
    lean_observation_free(&upgraded_answer);
    CHECK(!fclose(f) && !h.size && h.kernel.version == lean_version("3.1.0"));
    const char middle[] =
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"version\":\"4.37.0\"}}}\n";
    const LeanVersion *previous = lean_version("3.1.0");
    const LeanVersion *intermediate = lean_export_version("3.1.0", "4.37.0");
    CHECK(intermediate && previous && intermediate != previous);
    CHECK(lean_export_version("3.1.0", "4.37.1") == intermediate);
    CHECK(lean_export_version("3.1.0", "4.37.0-rc1") == intermediate);
    CHECK(!lean_export_version("3.1.0", "4.37.10"));
    CHECK(!lean_export_version("3.1.0", "4.37.1, commit short"));
    CHECK(lean_export_version("3.1.0", "4.37.1, commit ac0dc02ccd65d72f8d194cffd3d47be624a366a0")
          == intermediate);
    CHECK(lean_export_version("3.2.0", "4.37.0") == lean_version("3.2.0"));
    /* Even a failed query with one valid declaration has to restore
     * the previous interpretation as well as the history. */
    for (unsigned fail = 0; fail < 2; ++fail) {
        f = tmpfile();
        CHECK(f && fputs(middle, f) >= 0 && fputs(names, f) >= 0 && fputs(definition, f) >= 0);
        if (fail) CHECK(fputs("{", f) >= 0);
        rewind(f);
        LeanObservation trial;
        CHECK(lean_history_check(&h, f, false, &trial) == (fail ? LEAN_REFUSE : LEAN_ACCEPT));
        CHECK(!fclose(f) && trial.added == 1 && !h.size && h.kernel.version == previous);
        lean_observation_free(&trial);
    }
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
        CHECK(!h.size && !h.kernel.count && h.total_work && h.collect_at == 1);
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
        LeanKernel *k = &h.kernel;
        const LeanDecl *a = lean_history_root(&h, "A"), *b = lean_history_root(&h, "B");
        CHECK(a && b && a->value == k->prop && b->value == mono(k, a->name));
    }
    f = tmpfile();
    CHECK(f && fputs(upgraded, f) >= 0 && fputs(names, f) >= 0);
    rewind(f);
    CHECK(lean_history_read(&h, f, &opts) == LEAN_DECLINE);
    CHECK(!fclose(f) && h.size == 2 && h.kernel.version == lean_version("3.1.0"));
    f = tmpfile();
    CHECK(f && fputs(middle, f) >= 0 && fputs(names, f) >= 0);
    rewind(f);
    CHECK(lean_history_read(&h, f, &opts) == LEAN_DECLINE);
    CHECK(!fclose(f) && h.size == 2 && h.kernel.version == previous);
    lean_history_close(&h);

    /* Freeze a 4.37 history in turn. A 4.36 suffix must not get in,
     * and a 4.37 retry must still find its prefix. */
    CHECK(lean_history_open(&h, &opts));
    for (unsigned step = 0; step < 3; ++step) {
        f = tmpfile();
        CHECK(f && fputs(step == 1 ? prefix : middle, f) >= 0);
        if (step != 1) CHECK(fputs(names, f) >= 0);
        CHECK(fputs(step ? citation : definition, f) >= 0);
        rewind(f);
        CHECK(lean_history_read(&h, f, &opts) == (step == 1 ? LEAN_DECLINE : LEAN_ACCEPT));
        CHECK(!fclose(f) && h.kernel.version == intermediate && h.size == (step == 2 ? 2 : 1));
    }
    lean_history_close(&h);
    return true;
}

static bool shared_labels(void) {
    TcTerms *pool = tc_terms_new();
    CHECK(pool);
    TcTerm foreign = tc_integer(pool, 17);
    TcTerm early = tc_string(pool, "lean:const", strlen("lean:const"));
    CHECK(early && foreign);
    LeanKernel kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX};
    CHECK(lean_init_shared(&kernel, &opts, pool));
    LeanKernel *k = &kernel;
    CHECK(k->tags[L_CONST] == early && k->tags[L_VAR] != L_VAR);
    LeanTerm v = var(k, 2), f = constant(k, k->nat, k->nil);
    LeanTerm call = app(k, f, v);
    CHECK(tag(k, f) == L_CONST && tag(k, v) == L_VAR && tag(k, call) == L_APP);
    CHECK(tag(k, LEAN_TUPLE(k, foreign, v)) == L_NONE && tag(k, foreign) == L_NONE);
    CHECK(first(k, call) == f && second(k, call) == v && !third(k, call));
    CHECK(!tc_item_at(pool, UINT32_MAX, 0) && !tc_item_at(pool, foreign, 0));
    CHECK(tc_scalar_at(pool, foreign) == 17 && !tc_scalar_at(pool, call));
    CHECK(!tc_scalar_at(pool, UINT32_MAX) && !tc_scalar_at(pool, 0));
    lean_destroy(k);
    tc_terms_free(pool);
    return true;
}

/* Deep support indices use a length word and an exclusive end. The
 * upper boundary must fail before a reserve or a narrowing cast. */
static bool read_bound_controls(bool summaries) {
    LeanKernel kernel, *k = &kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_SEALED};
    CHECK(lean_init(k, &opts));
    k->document = k->group_products = k->retain_history = true;
    k->support_only = summaries;
    LeanDecl probe = {.kind=LD_DEF, .name=lean_name(k, "boundProbe"), .params=k->nil,
                      .type=sort(k, succ(k, k->zero)), .value=k->prop};
    lean_start_value(k, &probe);
    CHECK(k->graph.support_only == summaries);
    LeanTerm g = k->nil;
    for (unsigned i = 0; i < 64; ++i) g = extend(k, g, k->prop);
    LeanTerm fn = lam(k, k->prop, var(k, 62));
    if (!summaries) CHECK(lean_infer(k, g, fn));
    CHECK(!k->graph.reads.used);
    k->graph.reads.used = UINT32_MAX-1u;
    if (summaries) CHECK(!lean_infer(k, g, fn));
    else CHECK(!lean_reuse_typing(k, extend(k, g, k->prop), fn));
    CHECK(k->status == LEAN_RESOURCE && !k->graph.reads.indices);
    lean_destroy(k);
    return true;
}

/* Both storage modes must answer every transport in the same way.
 * The last two arguments of this constant function are ignored by
 * reduction. Their typing premises still read distant declarations. */
static bool support_controls(bool support_only) {
    LeanKernel kernel, *k = &kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_SEALED};
    CHECK(lean_init(k, &opts));
    k->document = k->group_products = k->retain_history = true;
    k->support_only = support_only;
    k->version = lean_version("3.2.0");
    LeanTerm nil = k->nil, prop = k->prop, type = sort(k, succ(k, k->zero));
    LeanDecl probe = {.kind=LD_DEF, .name=lean_name(k, "probe"), .params=nil,
                      .type=type, .value=prop};
    lean_start_value(k, &probe);
    CHECK(k->graph.support_only == support_only);
    uint32_t changed[] = {0, 1, 2, 3, 5, 6, 60, 61, 64, 65, 66, 108, 109, 110, 127};
    enum { CHANGES = sizeof(changed)/sizeof(*changed) };
    LeanTerm g = nil, alternate[CHANGES];
    for (unsigned i = 0; i < CHANGES; ++i) alternate[i] = nil;
    for (unsigned n = 128; n--;) {
        g = extend(k, g, prop);
        for (unsigned i = 0; i < CHANGES; ++i)
            alternate[i] = extend(k, alternate[i], changed[i] == n ? type : prop);
    }
    LeanTerm fn = var(k, 5);
    for (unsigned i = 0; i < 6; ++i) fn = lam(k, prop, fn);
    unsigned positions[] = {1, 0, 3, 5, 65, 109};
    LeanTerm call = fn;
    for (unsigned i = 0; i < 6; ++i) call = app(k, call, var(k, positions[i]+1));
    LeanTerm wrapped = lam(k, prop, call), expected = pi(k, prop, prop);
    LeanProof p = lean_infer(k, g, wrapped);
    CHECK(lean_justify(k, p, g, wrapped, expected));
    LeanProof wide = lean_memo_get(k, &k->graph.inferred, lean_key(extend(k, g, prop), call));
    CHECK(wide && lean_step(k, wide)->why == LT_SPINE);
    LeanEvidence e = lean_evidence(k, p);
    if (support_only) {
        unsigned n = 7;
        CHECK(!e.root && !e.nodes && !k->graph.input_count);
        CHECK(!lean_inputs(k, lean_step(k, wide), &n) && !n);
        CHECK(!lean_validate(k, lean_step(k, wide)));
        CHECK(!lean_replay(k, &e, g, wrapped, expected));
    } else {
        CHECK(e.root == p && e.input_count >= 7);
        CHECK(lean_replay(k, &e, g, wrapped, expected));
    }
    LeanTerm through = lam(k, prop, var(k, 61));
    LeanProof boundary = lean_infer(k, g, through);
    CHECK(boundary && result(k, boundary) == expected);
    for (unsigned i = 0; i < CHANGES; ++i) {
        bool hit = false;
        for (unsigned j = 0; j < 6; ++j) hit |= changed[i] == positions[j];
        LeanStep change = {LT_CONTEXT,0,alternate[i],wrapped,expected,{p}};
        CHECK(lean_validate(k, &change) == !hit);
        change.a = through;
        change.premise[0] = boundary;
        CHECK(lean_validate(k, &change) == (changed[i] != 60));
        if (changed[i] == 109) CHECK(!lean_check(k, alternate[i], wrapped, expected));
    }
    LeanTerm larger = extend(k, g, prop);
    CHECK(lean_validate(k, &(LeanStep){LT_CONTEXT,0,larger,wrapped,expected,{p}}));
    CHECK(!lean_validate(k, &(LeanStep){LT_CONTEXT,0,first(k,g),wrapped,expected,{p}}));
    LeanTerm x = var(k, 0), y = var(k, 1);
    LeanTerm beta = app(k, lam(k, prop, x), x);
    LeanProof down = lean_mk_beta(k, g, beta), up = lean_symm(k, down);
    CHECK(down && up && lean_step(k, down)->directions == LE_FORWARD);
    CHECK(lean_step(k, up)->directions == LE_BACKWARD && lean_symm(k, up) == down);

    /* A uniqueness premise is checked two binders below its parent.
     * Moving the sort of the ambient proposition invalidates it. */
    LeanTerm facts = extend_twice(k, extend(k, nil, prop), x);
    LeanTerm bad = extend_twice(k, extend(k, nil, type), x);
    LeanTerm extra = extend_twice(k, extend(k, extend(k, nil, type), prop), x);
    LeanProof left = lean_infer(k, facts, y), right = lean_infer(k, facts, x);
    CHECK(left && right && result(k, left) == result(k, right));
    LeanTerm inner = extend_twice(k, facts, result(k, left));
    LeanProof same = lean_proof_equality(k, inner, y, x);
    CHECK(same);
    LeanProof unique = lean_issue(k, (LeanStep){LE_UNIQUE,0,facts,y,x,{left,right,same}});
    CHECK(unique && lean_validate(k, &(LeanStep){LE_CONTEXT,0,extra,y,x,{unique}}));
    CHECK(!lean_validate(k, &(LeanStep){LE_CONTEXT,0,bad,y,x,{unique}}));
    CHECK(!k->status);
    lean_begin(k, nil);
    CHECK(!k->graph.support_only);
    k->trace = stderr;
    lean_start_value(k, &probe);
    CHECK(!k->graph.support_only);
    k->trace = NULL;
    k->retain_equations = true;
    lean_start_value(k, &probe);
    CHECK(!k->graph.support_only);
    k->retain_equations = false;
    k->group_products = false;
    lean_start_value(k, &probe);
    CHECK(!k->graph.support_only);
    k->group_products = true;
    k->checking_equations = true;
    lean_start_value(k, &probe);
    CHECK(!k->graph.support_only);
    k->checking_equations = false;
    lean_start_value(k, &probe);
    CHECK(k->graph.support_only == support_only);
    probe.kind = LD_FAMILY;
    lean_start_value(k, &probe);
    CHECK(!k->graph.support_only);
    lean_destroy(k);
    return true;
}

static bool place_controls(void) {
    LeanKernel kernel, *k = &kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_SEALED};
    CHECK(lean_init(k, &opts));
    k->document = k->group_products = k->retain_history = true;
    LeanTerm prop = k->prop, type = sort(k, succ(k, k->zero));
    LeanTerm x = var(k, 0), y = var(k, 1);
    LeanTerm id = lam(k, type, lam(k, x, x));
    LeanTerm id_type = pi(k, type, pi(k, x, y));
    lean_begin(k, k->nil);
    CHECK(lean_check(k, k->nil, id, id_type));
    CHECK(!lean_check(k, k->nil, id, pi(k, type, pi(k, x, x))));
    CHECK(!lean_check(k, k->nil, id, pi(k, prop, pi(k, x, y))));
    CHECK(!lean_check(k, k->nil, lam(k, type, lam(k, x, y)), id_type));
    CHECK(!lean_check(k, k->nil, lam(k, prop, y), pi(k, prop, prop)));
    CHECK(!k->status);
    lean_begin(k, k->nil);

    /* A : Type, P : A → Prop, x : A, f : ∀ a, P a,
     * g : ∀ a, P a → P a, y : A. Both instances of f have the
     * same code. Changing the supplied argument changes the type. */
    LeanTerm domains[] = {
        type,
        pi(k, x, prop),
        y,
        pi(k, var(k, 2), app(k, var(k, 2), x)),
        pi(k, var(k, 3), pi(k, app(k, var(k, 3), x), app(k, var(k, 4), y))),
        var(k, 4)
    };
    LeanTerm fx = app(k, var(k, 2), var(k, 3)), fy = app(k, var(k, 2), x);
    LeanTerm good = app2(k, y, var(k, 3), fx), bad = app2(k, y, var(k, 3), fy);
    LeanTerm expected = app(k, var(k, 4), var(k, 3));
    for (unsigned j = sizeof(domains)/sizeof(*domains); j; --j) {
        good = lam(k, domains[j-1], good);
        bad = lam(k, domains[j-1], bad);
        expected = pi(k, domains[j-1], expected);
    }
    CHECK(lean_check(k, k->nil, good, expected));
    CHECK(!lean_check(k, k->nil, bad, expected) && !k->status);
    CHECK(lean_check(k, k->nil, good, expected));

    /* A discarded argument must still be checked. Agreement with a
     * reduced type cannot license an ill-typed expansion. */
    LeanTerm local = LEAN_NODE(k, L_LET, type, prop, bind_term(k, x));
    LeanTerm broken = LEAN_NODE(k, L_LET, type, type, bind_term(k, prop));
    CHECK(lean_check(k, k->nil, local, type));
    CHECK(!lean_check(k, k->nil, broken, type));
    LeanTerm expansion = app(k, lam(k, prop, prop), type);
    CHECK(!lean_check(k, k->nil, lam(k, prop, x), pi(k, prop, expansion)));
    CHECK(!k->status);
    CHECK(add_checked(k,"placed", k->nil, id_type, id, LD_DEF));
    CHECK(k->graph.formation && k->graph.witness);
    CHECK(add_checked(k,"placedAgain", k->nil, id_type, id, LD_DEF));
    CHECK(k->graph.history && k->graph.history->before && k->graph.witness);

    /* A type family whose next domain is a beta redex needs a
     * formation judgment even though the argument has type Prop. */
    LeanTerm codomain = app(k, lam(k, type, prop), prop);
    LeanTerm binder = pi(k, codomain, codomain);
    CHECK(add_checked(k,"overBeta", k->nil, binder, lam(k, codomain, x), LD_DEF));
    LeanTerm q = pi(k, prop, x);
    LeanTerm applied = app(k, mono(k, lean_name(k,"overBeta")), q);
    CHECK(lean_check(k, k->nil, applied, codomain));

    /* Forge a product in a private fixture, bypassing admission.
     * Its shape must never be treated as evidence for its domain. */
    size_t before = k->count;
    LeanDecl malformed = {.kind=LD_AXIOM, .name=lean_name(k,"unformedDomain"),
                          .params=k->nil, .type=pi(k, expansion, prop)};
    CHECK(lean_install(k, &malformed));
    LeanTerm forged = app(k, mono(k, malformed.name), q);
    CHECK(!lean_check(k, k->nil, forged, prop));
    lean_restore(k, before, k->quot_seen);

    lean_destroy(k);
    return true;
}

static bool kernel_controls(void) {
    CHECK(shared_labels());
    LeanKernel kernel;
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX};
    CHECK(lean_init(&kernel, &opts));
    CettaByteBuffer label = {0};
    CHECK(lean_receipt_label(&kernel, kernel.anonymous, &label) && !strcmp(label.bytes, "_a"));
    cetta_byte_buffer_free(&label);
    bool ok = universe_grid(&kernel) && universe_cache_control(&kernel) &&
              opening_controls(&kernel) && application_controls(&kernel) &&
              spine_controls(&kernel) && long_products(&kernel) && proof_controls(&kernel) &&
              context_controls(&kernel, 1) && context_controls(&kernel, 80) &&
              distant_controls(&kernel) && conversion_context_controls(&kernel) &&
              outer_weakening(&kernel) && attempt_controls(&kernel) &&
              uniqueness_controls(&kernel) && !kernel.status;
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

/* No verdict may depend on when such a search is given up. */
static bool export_controls(const char *path) {
    CettaLeanCliOpts opts = {.max_steps=1u << 24, .profile=CETTA_LEAN_PROFILE_OPEN};
    bool accepted = false;
    for (uint64_t attempt = 0; attempt < 200; ++attempt) {
        LeanHistory h;
        CHECK(lean_history_open(&h, &opts));
        if (attempt) h.kernel.attempt = attempt;
        FILE *f = fopen(path, "rb");
        CHECK(f);
        LeanVerdict v = lean_history_read(&h, f, &opts);
        lean_history_close(&h);
        CHECK(!fclose(f));
        if (!attempt) accepted = v == LEAN_ACCEPT;
        CHECK(accepted ? v == LEAN_ACCEPT : v == LEAN_REFUSE || v == LEAN_DECLINE);
    }
    return true;
}

/* Everything a step says about its premises is checked when it is issued,
 * and again when a list of steps is read. Below, a step that fails differs
 * in one respect from a step that holds. */
static bool listed(LeanKernel *k, const LeanStep *last) {
    LeanEvidence e = lean_evidence(k, lean_infer(k, k->nil, k->prop));
    LeanStep *steps = malloc((e.count+1) * sizeof(*steps));
    bool ok = false;
    memcpy(steps, e.nodes, e.count * sizeof(*steps));
    e.nodes = steps;
    if (last) steps[e.count++] = *last;
    for (unsigned d = 0; d < (last ? 4u : 1u); ++d) {
        if (last) steps[e.count-1].directions = (uint8_t)d;
        ok |= lean_replay(k, &e, k->nil, k->prop, result(k, e.root));
    }
    free(steps);
    return ok;
}

static bool holds(LeanKernel *k, LeanStep step) {
    return lean_infer(k, k->nil, k->prop) && lean_issue(k, step) && listed(k, NULL) && !k->status;
}

static bool fails(LeanKernel *k, LeanStep step) {
    return lean_infer(k, k->nil, k->prop) && !lean_validate(k, &step) && !listed(k, &step) && !k->status;
}

#define STEP(why, g, a, b, ...) ((LeanStep){why, 0, g, a, b, {__VA_ARGS__}})
#define HOLDS(...) CHECK(holds(k, STEP(__VA_ARGS__)))
#define FAILS(...) CHECK(fails(k, STEP(__VA_ARGS__)))
#define TYPED(g, a) lean_infer(k, g, a)
#define SAME(g, a) lean_refl(k, g, a)

static LeanTerm at(LeanKernel *k, const char *name) { return mono(k, lean_name(k, name)); }

static LeanTerm at_one(LeanKernel *k, const char *name) {
    return constant(k, lean_name(k, name), LEAN_TUPLE(k, succ(k, k->zero)));
}

static LeanTerm field_of(LeanKernel *k, const char *record, uint32_t i, LeanTerm x) {
    return projection(k, lean_name(k, record), i, x);
}

static LeanTerm literal(LeanKernel *k, uint32_t n) { return LEAN_NODE(k, L_NAT, small(k, n)); }

static LeanTerm let(LeanKernel *k, LeanTerm type, LeanTerm value, LeanTerm body) {
    return LEAN_NODE(k, L_LET, type, value, bind_term(k, body));
}

static bool typing_steps(LeanKernel *k) {
    LeanTerm nil = k->nil, prop = k->prop, type = sort(k, succ(k, k->zero)), x = var(k, 0), y = var(k, 1);
    LeanTerm nat = at(k, "Nat"), boolean = at(k, "Bool"), zero = at(k, "Nat.zero"), next = at(k, "Nat.succ");
    LeanTerm yes = at(k, "Bool.true"), truth = at(k, "True"), g = extend(k, nil, nat), h = extend(k, nil, boolean);

    HOLDS(LT_VAR, g, x, nat, 0);
    FAILS(LT_VAR, g, x, boolean, 0);
    FAILS(LT_VAR, g, y, nat, 0);
    FAILS(LT_VAR, g, x, nat, TYPED(g, nat));
    LeanTerm dependent = extend(k, extend(k, nil, type), x);
    HOLDS(LT_VAR, dependent, x, y, 0);
    FAILS(LT_VAR, dependent, x, x, 0);

    HOLDS(LT_SORT, nil, prop, type, 0);
    FAILS(LT_SORT, nil, prop, prop, 0);
    FAILS(LT_SORT, nil, type, type, 0);

    LeanTerm identity = pi(k, type, pi(k, x, y));
    HOLDS(LT_CONST, nil, zero, nat, 0);
    FAILS(LT_CONST, nil, zero, boolean, 0);
    FAILS(LT_CONST, nil, at(k, "nothing"), nat, 0);
    HOLDS(LT_CONST, nil, at_one(k, "same"), identity, 0);
    FAILS(LT_CONST, nil, at_one(k, "same"), pi(k, prop, pi(k, x, y)), 0);
    FAILS(LT_CONST, nil, at(k, "same"), identity, 0);

    LeanTerm claim = app3(k, at_one(k, "Eq"), nat, x, x), arrow_type = pi(k, nat, nat);
    LeanProof domain_type = TYPED(nil, nat);
    HOLDS(LT_PI, nil, pi(k, nat, claim), prop, domain_type, TYPED(g, claim));
    FAILS(LT_PI, nil, pi(k, nat, claim), type, domain_type, TYPED(g, claim));
    HOLDS(LT_PI, nil, arrow_type, type, domain_type, TYPED(g, nat));
    FAILS(LT_PI, nil, arrow_type, prop, domain_type, TYPED(g, nat));
    FAILS(LT_PI, nil, arrow_type, type, domain_type, TYPED(h, nat));
    FAILS(LT_PI, nil, arrow_type, type, TYPED(nil, boolean), TYPED(g, nat));
    FAILS(LT_PI, nil, pi(k, zero, nat), type, TYPED(nil, zero), TYPED(extend(k, nil, zero), nat));
    FAILS(LT_PI, nil, pi(k, nat, zero), type, domain_type, TYPED(g, zero));

    HOLDS(LT_LAM, nil, lam(k, nat, x), arrow_type, domain_type, TYPED(g, x));
    FAILS(LT_LAM, nil, lam(k, nat, x), pi(k, nat, boolean), domain_type, TYPED(g, x));
    FAILS(LT_LAM, nil, lam(k, nat, x), pi(k, nat, boolean), domain_type, TYPED(h, x));
    FAILS(LT_LAM, nil, lam(k, nat, x), arrow_type, TYPED(nil, boolean), TYPED(g, x));
    FAILS(LT_LAM, nil, lam(k, nat, x), arrow_type, domain_type);
    FAILS(LT_LAM, nil, lam(k, zero, x), pi(k, zero, zero), TYPED(nil, zero), TYPED(extend(k, nil, zero), x));

    HOLDS(LT_APP, nil, app(k, next, zero), nat, TYPED(nil, next), TYPED(nil, zero));
    FAILS(LT_APP, nil, app(k, next, zero), boolean, TYPED(nil, next), TYPED(nil, zero));
    FAILS(LT_APP, nil, app(k, next, yes), nat, TYPED(nil, next), TYPED(nil, yes));
    FAILS(LT_APP, nil, app(k, next, yes), nat, TYPED(nil, next), TYPED(nil, zero));
    FAILS(LT_APP, nil, app(k, zero, zero), nat, TYPED(nil, zero), TYPED(nil, zero));
    LeanTerm same = at_one(k, "same");
    HOLDS(LT_APP, nil, app2(k, same, nat, zero), nat, TYPED(nil, same), domain_type, TYPED(nil, zero));
    FAILS(LT_APP, nil, app2(k, same, nat, zero), boolean, TYPED(nil, same), domain_type, TYPED(nil, zero));
    FAILS(LT_APP, nil, app2(k, same, boolean, zero), boolean, TYPED(nil, same), TYPED(nil, boolean), TYPED(nil, zero));

    /* Nat and (fun a => a) Nat. An expansion needs a formation of its own. */
    LeanTerm redex = app(k, lam(k, type, x), nat), other = app(k, lam(k, type, x), boolean);
    LeanProof zero_type = TYPED(nil, zero), beta = lean_issue(k, STEP(LE_BETA, nil, redex, nat, 0));
    LeanProof back = lean_symm(k, beta), elsewhere = lean_symm(k, lean_issue(k, STEP(LE_BETA, nil, other, boolean, 0)));
    HOLDS(LT_CONV, nil, zero, redex, zero_type, back, TYPED(nil, redex));
    FAILS(LT_CONV, nil, zero, redex, zero_type, back);
    FAILS(LT_CONV, nil, zero, redex, zero_type, back, domain_type);
    FAILS(LT_CONV, nil, zero, redex, TYPED(nil, next), back, TYPED(nil, redex));
    FAILS(LT_CONV, nil, zero, other, zero_type, elsewhere, TYPED(nil, other));
    FAILS(LT_CONV, nil, zero, other, zero_type, back, TYPED(nil, other));
    FAILS(LT_CONV, g, zero, redex, TYPED(g, zero), back, TYPED(g, redex));
    HOLDS(LT_CONV, nil, zero, nat, lean_issue(k, STEP(LT_CONV, nil, zero, redex, zero_type, back, TYPED(nil, redex))), beta);

    LeanTerm local = define_local(k, nil, nat, zero), alias = define_local(k, nil, type, nat);
    HOLDS(LT_LET, nil, let(k, nat, zero, x), nat, domain_type, zero_type, TYPED(local, x));
    FAILS(LT_LET, nil, let(k, nat, zero, x), boolean, domain_type, zero_type, TYPED(local, x));
    FAILS(LT_LET, nil, let(k, nat, zero, x), nat, domain_type, zero_type, TYPED(g, x));
    FAILS(LT_LET, nil, let(k, nat, yes, x), nat, domain_type, TYPED(nil, yes), TYPED(define_local(k, nil, nat, yes), x));
    FAILS(LT_LET, nil, let(k, nat, zero, x), nat, TYPED(nil, boolean), zero_type, TYPED(local, x));
    HOLDS(LT_LET, nil, let(k, type, nat, lam(k, x, x)), arrow_type, TYPED(nil, type), domain_type, TYPED(alias, lam(k, x, x)));
    FAILS(LT_LET, nil, let(k, type, nat, lam(k, x, x)), pi(k, x, y), TYPED(nil, type), domain_type, TYPED(alias, lam(k, x, x)));

    HOLDS(LT_WEAKEN, g, zero, nat, zero_type);
    FAILS(LT_WEAKEN, g, zero, boolean, zero_type);
    FAILS(LT_WEAKEN, g, zero, nat, TYPED(h, zero));
    FAILS(LT_WEAKEN, nil, zero, nat, zero_type);

    LeanTerm text = LEAN_NODE(k, L_STRING, tc_string(k->terms, "ab", 2));
    HOLDS(LT_LITERAL, nil, literal(k, 5), nat, 0);
    FAILS(LT_LITERAL, nil, literal(k, 5), boolean, 0);
    HOLDS(LT_LITERAL, nil, text, at(k, "String"), 0);
    FAILS(LT_LITERAL, nil, text, nat, 0);
    FAILS(LT_LITERAL, nil, zero, nat, 0);

    /* A record of data, one of proofs, and propositions that hold data. */
    LeanTerm pair = at(k, "Pair"), p = extend(k, nil, pair), both = at(k, "Both"), b = extend(k, nil, both);
    HOLDS(LT_PROJ, p, field_of(k, "Pair", 1, x), nat, TYPED(p, x), TYPED(p, pair));
    FAILS(LT_PROJ, p, field_of(k, "Pair", 1, x), boolean, TYPED(p, x), TYPED(p, pair));
    FAILS(LT_PROJ, p, field_of(k, "Pair", 2, x), nat, TYPED(p, x), TYPED(p, pair));
    FAILS(LT_PROJ, p, field_of(k, "At", 0, x), nat, TYPED(p, x), TYPED(p, pair));
    FAILS(LT_PROJ, p, field_of(k, "Pair", 1, x), nat, TYPED(p, x));
    FAILS(LT_PROJ, p, field_of(k, "Pair", 1, x), nat, TYPED(p, x), TYPED(p, nat));
    FAILS(LT_PROJ, g, field_of(k, "Nat", 0, x), nat, TYPED(g, x), TYPED(g, nat));
    LeanTerm typed = at(k, "Typed"), w = extend(k, nil, typed);
    HOLDS(LT_PROJ, w, field_of(k, "Typed", 1, x), field_of(k, "Typed", 0, x), TYPED(w, x), TYPED(w, typed));
    FAILS(LT_PROJ, w, field_of(k, "Typed", 1, x), nat, TYPED(w, x), TYPED(w, typed));
    HOLDS(LT_PROJ, b, field_of(k, "Both", 1, x), truth, TYPED(b, x), TYPED(b, both), TYPED(b, truth));
    FAILS(LT_PROJ, b, field_of(k, "Both", 1, x), truth, TYPED(b, x), TYPED(b, both));
    FAILS(LT_PROJ, b, field_of(k, "Both", 1, x), truth, TYPED(b, x), TYPED(b, both), TYPED(b, both));
    LeanTerm inhabited = app(k, at_one(k, "Nonempty"), nat), e = extend(k, nil, inhabited);
    FAILS(LT_PROJ, e, field_of(k, "Nonempty", 0, x), nat, TYPED(e, x), TYPED(e, inhabited));
    FAILS(LT_PROJ, e, field_of(k, "Nonempty", 0, x), nat, TYPED(e, x), TYPED(e, inhabited), TYPED(e, nat));
    CHECK(!TYPED(e, field_of(k, "Nonempty", 0, x)));
    LeanTerm later = at(k, "Later"), l = extend(k, nil, later);
    FAILS(LT_PROJ, l, field_of(k, "Later", 1, x), truth, TYPED(l, x), TYPED(l, later), TYPED(l, truth));
    FAILS(LT_PROJ, l, field_of(k, "Later", 1, x), truth, TYPED(l, x), TYPED(l, later), TYPED(l, truth), TYPED(l, x));
    /* Whether a Box v is a proposition depends on v. Its field is a proof
     * whenever the box is one. */
    LeanTerm v = LEAN_NODE(k, L_PARAM, lean_name(k, "v")), box = app(k, constant(k, lean_name(k, "Box"), LEAN_TUPLE(k, v)), x);
    LeanTerm m = extend(k, extend(k, nil, sort(k, v)), box), big = app(k, at_one(k, "Box"), nat), n = extend(k, nil, big);
    HOLDS(LT_PROJ, m, field_of(k, "Box", 0, x), y, TYPED(m, x), TYPED(m, lift(k, box, 1)));
    FAILS(LT_PROJ, m, field_of(k, "Box", 0, x), x, TYPED(m, x), TYPED(m, lift(k, box, 1)));
    HOLDS(LT_PROJ, n, field_of(k, "Box", 0, x), nat, TYPED(n, x), TYPED(n, big));
    return true;
}

static bool conversion_steps(LeanKernel *k) {
    LeanTerm nil = k->nil, prop = k->prop, one = succ(k, k->zero), type = sort(k, one), x = var(k, 0), y = var(k, 1);
    LeanTerm nat = at(k, "Nat"), boolean = at(k, "Bool"), zero = at(k, "Nat.zero"), next = at(k, "Nat.succ");
    LeanTerm truth = at(k, "True"), yes = at(k, "Bool.true"), two = at(k, "two"), same = at_one(k, "same");
    LeanTerm expanded = app(k, next, app(k, next, zero)), g = extend(k, nil, nat);

    HOLDS(LE_REFL, nil, zero, zero, 0);
    FAILS(LE_REFL, nil, zero, yes, 0);

    LeanTerm redex = app(k, lam(k, type, x), nat), twice = app(k, lam(k, type, x), redex);
    HOLDS(LE_BETA, nil, redex, nat, 0);
    FAILS(LE_BETA, nil, redex, boolean, 0);
    FAILS(LE_BETA, nil, nat, redex, 0);
    FAILS(LE_BETA, nil, app(k, next, zero), zero, 0);
    LeanProof beta = lean_issue(k, STEP(LE_BETA, nil, redex, nat, 0)), outer = lean_issue(k, STEP(LE_BETA, nil, twice, redex, 0));
    HOLDS(LE_SYMM, nil, nat, redex, beta);
    FAILS(LE_SYMM, nil, redex, nat, beta);
    FAILS(LE_SYMM, nil, boolean, redex, beta);
    FAILS(LE_SYMM, g, nat, redex, beta);
    HOLDS(LE_TRANS, nil, twice, nat, outer, beta);
    FAILS(LE_TRANS, nil, twice, boolean, outer, beta);
    FAILS(LE_TRANS, nil, redex, nat, outer, beta);
    FAILS(LE_TRANS, nil, twice, nat, outer, outer);
    /* A term in the middle counts only if it has a type. */
    LeanTerm absurd = app(k, lam(k, nat, nat), yes);
    LeanProof down = lean_issue(k, STEP(LE_BETA, nil, absurd, nat, 0)), back = lean_symm(k, beta);
    HOLDS(LE_TRANS, nil, nat, nat, back, beta, TYPED(nil, redex));
    FAILS(LE_TRANS, nil, nat, nat, back, beta);
    FAILS(LE_TRANS, nil, nat, nat, back, beta, TYPED(nil, nat));
    FAILS(LE_TRANS, nil, nat, nat, lean_symm(k, down), down);
    CHECK(!TYPED(nil, absurd));

    LeanTerm u = LEAN_NODE(k, L_PARAM, lean_name(k, "u"));
    HOLDS(LE_SORT, nil, sort(k, LEAN_NODE(k, L_IMAX, u, u)), sort(k, u), 0);
    FAILS(LE_SORT, nil, sort(k, LEAN_NODE(k, L_IMAX, one, u)), sort(k, LEAN_NODE(k, L_MAX, one, u)), 0);
    FAILS(LE_SORT, nil, sort(k, succ(k, u)), sort(k, u), 0);
    FAILS(LE_SORT, nil, prop, nat, 0);
    LeanTerm max = constant(k, lean_name(k, "same"), LEAN_TUPLE(k, LEAN_NODE(k, L_MAX, k->zero, one)));
    HOLDS(LE_CONST, nil, max, same, 0);
    FAILS(LE_CONST, nil, constant(k, lean_name(k, "same"), LEAN_TUPLE(k, k->zero)), same, 0);
    FAILS(LE_CONST, nil, at(k, "same"), same, 0);
    FAILS(LE_CONST, nil, zero, yes, 0);

    LeanProof unfold = lean_issue(k, STEP(LE_DELTA, nil, two, expanded, 0)), function = SAME(nil, next);
    HOLDS(LE_APP, nil, app(k, next, two), app(k, next, expanded), function, unfold);
    FAILS(LE_APP, nil, app(k, next, two), app(k, next, zero), function, unfold);
    FAILS(LE_APP, nil, app(k, next, two), app(k, next, expanded), unfold, function);
    FAILS(LE_APP, nil, app(k, next, two), app(k, next, expanded), SAME(nil, at(k, "isZero")), unfold);
    LeanTerm source = extend(k, nil, redex);
    HOLDS(LE_PI, nil, pi(k, redex, nat), pi(k, nat, nat), beta, SAME(source, nat));
    FAILS(LE_PI, nil, pi(k, redex, nat), pi(k, nat, nat), beta, SAME(g, nat));
    FAILS(LE_PI, nil, pi(k, redex, nat), pi(k, boolean, nat), beta, SAME(source, nat));
    FAILS(LE_PI, nil, pi(k, redex, nat), pi(k, nat, boolean), beta, SAME(source, nat));
    FAILS(LE_PI, nil, lam(k, redex, x), lam(k, nat, x), beta, SAME(source, x));
    HOLDS(LE_LAM, nil, lam(k, redex, x), lam(k, nat, x), beta, SAME(source, x));
    FAILS(LE_LAM, nil, lam(k, redex, x), lam(k, nat, x), beta, SAME(g, x));
    FAILS(LE_LAM, nil, pi(k, redex, nat), pi(k, nat, nat), beta, SAME(source, nat));
    LeanTerm make = app(k, at(k, "Pair.mk"), zero), left = app(k, make, two), right = app(k, make, expanded);
    LeanProof pairs = lean_issue(k, STEP(LE_APP, nil, left, right, SAME(nil, make), unfold));
    HOLDS(LE_PROJ, nil, field_of(k, "Pair", 1, left), field_of(k, "Pair", 1, right), pairs);
    FAILS(LE_PROJ, nil, field_of(k, "Pair", 1, left), field_of(k, "Pair", 0, right), pairs);
    FAILS(LE_PROJ, nil, field_of(k, "Pair", 1, left), field_of(k, "At", 1, right), pairs);
    FAILS(LE_PROJ, nil, field_of(k, "Pair", 1, left), field_of(k, "Pair", 1, right), unfold);

    HOLDS(LE_ZETA, nil, let(k, nat, zero, app(k, next, x)), app(k, next, zero), 0);
    FAILS(LE_ZETA, nil, let(k, nat, zero, app(k, next, x)), app(k, next, two), 0);
    FAILS(LE_ZETA, nil, app(k, lam(k, nat, x), zero), zero, 0);
    LeanTerm local = define_local(k, nil, nat, zero), far = extend(k, define_local(k, g, nat, x), nat);
    HOLDS(LE_LOOKUP, local, x, zero, 0);
    FAILS(LE_LOOKUP, local, x, two, 0);
    FAILS(LE_LOOKUP, g, x, zero, 0);
    HOLDS(LE_LOOKUP, far, y, var(k, 2), 0);
    FAILS(LE_LOOKUP, far, y, x, 0);
    HOLDS(LE_DELTA, nil, two, expanded, 0);
    FAILS(LE_DELTA, nil, two, app(k, next, zero), 0);
    FAILS(LE_DELTA, nil, at(k, "fact"), at(k, "True.intro"), 0);
    FAILS(LE_DELTA, nil, at(k, "secret"), app(k, next, expanded), 0);
    FAILS(LE_DELTA, nil, at(k, "given"), zero, 0);
    HOLDS(LE_DELTA, nil, same, lam(k, type, lam(k, x, x)), 0);
    FAILS(LE_DELTA, nil, same, lam(k, prop, lam(k, x, x)), 0);
    FAILS(LE_DELTA, nil, at(k, "same"), lam(k, type, lam(k, x, x)), 0);
    LeanTerm open_redex = app(k, lam(k, nat, x), x);
    LeanProof closed = lean_issue(k, STEP(LE_DELTA, nil, two, expanded, 0)), open = lean_issue(k, STEP(LE_BETA, nil, open_redex, x, 0));
    HOLDS(LE_WEAKEN, g, two, expanded, closed);
    FAILS(LE_WEAKEN, g, two, zero, closed);
    FAILS(LE_WEAKEN, g, open_redex, x, open);
    FAILS(LE_WEAKEN, g, two, expanded, lean_issue(k, STEP(LE_DELTA, local, two, expanded, 0)));

    LeanTerm both = at(k, "Both"), t = extend(k, extend(k, nil, truth), truth), n = extend(k, g, nat), q = extend(k, extend(k, nil, both), truth);
    HOLDS(LE_IRREL, t, x, y, TYPED(t, x), TYPED(t, y), SAME(t, truth), TYPED(t, truth));
    FAILS(LE_IRREL, t, x, y, TYPED(t, x), TYPED(t, y), SAME(t, truth));
    FAILS(LE_IRREL, t, x, y, TYPED(t, x), TYPED(t, y), SAME(t, truth), TYPED(t, both));
    FAILS(LE_IRREL, t, x, y, TYPED(t, x), TYPED(t, x), SAME(t, truth), TYPED(t, truth));
    FAILS(LE_IRREL, n, x, y, TYPED(n, x), TYPED(n, y), SAME(n, nat), TYPED(n, nat));
    FAILS(LE_IRREL, q, x, y, TYPED(q, x), TYPED(q, y), SAME(q, truth), TYPED(q, truth));

    HOLDS(LE_ETA, nil, next, lam(k, nat, app(k, next, x)), TYPED(nil, next));
    FAILS(LE_ETA, nil, next, lam(k, boolean, app(k, next, x)), TYPED(nil, next));
    FAILS(LE_ETA, nil, next, lam(k, nat, app(k, next, zero)), TYPED(nil, next));
    FAILS(LE_ETA, nil, next, lam(k, nat, app(k, next, x)), TYPED(nil, at(k, "isZero")));
    FAILS(LE_ETA, nil, zero, lam(k, nat, app(k, zero, x)), TYPED(nil, zero));
    return true;
}

/* The fields of x, put together again. */
static bool record_steps(LeanKernel *k) {
    LeanTerm nil = k->nil, nat = at(k, "Nat"), x = var(k, 0), y = var(k, 1), zero = at(k, "Nat.zero");
    LeanTerm v = LEAN_NODE(k, L_PARAM, lean_name(k, "v")), some = app(k, at(k, "Some"), lam(k, nat, at(k, "True")));
    struct {
        const char *name;
        LeanTerm make, type;
        uint32_t fields;
        bool good;
    } cases[] = {
        {"Pair", at(k, "Pair.mk"), at(k, "Pair"), 2, true},
        {"Typed", at(k, "Typed.mk"), at(k, "Typed"), 2, true},
        {"Both", at(k, "Both.mk"), at(k, "Both"), 2, true},
        {"True", at(k, "True.intro"), at(k, "True"), 0, true},
        {"Box", app(k, at_one(k, "Box.mk"), nat), app(k, at_one(k, "Box"), nat), 1, true},
        {"Box", app(k, constant(k, lean_name(k, "Box.mk"), LEAN_TUPLE(k, v)), zero),
            app(k, constant(k, lean_name(k, "Box"), LEAN_TUPLE(k, v)), zero), 1, true},
        {"Lifted", constant(k, lean_name(k, "Lifted.mk"), LEAN_TUPLE(k, v)), constant(k, lean_name(k, "Lifted"), LEAN_TUPLE(k, v)), 1, true},
        {"Nonempty", app(k, at_one(k, "Nonempty.intro"), nat), app(k, at_one(k, "Nonempty"), nat), 1, false},
        {"Some", app(k, at(k, "Some.mk"), lam(k, nat, at(k, "True"))), some, 2, false},
        {"Later", at(k, "Later.mk"), at(k, "Later"), 3, false},
        {"Chain", at(k, "Chain.mk"), at(k, "Chain"), 2, false},
        {"At", at(k, "At.mk"), app(k, at(k, "At"), zero), 1, false},
        {"At", app(k, at(k, "At.mk"), zero), app(k, at(k, "At"), zero), 1, false},
        {"Bool", at(k, "Bool.true"), at(k, "Bool"), 0, false},
    };
    for (size_t i = 0; i < sizeof cases / sizeof *cases; ++i) {
        LeanTerm g = extend(k, nil, cases[i].type), whole = cases[i].make;
        for (uint32_t j = 0; j < cases[i].fields; ++j) whole = app(k, whole, field_of(k, cases[i].name, j, x));
        LeanStep step = STEP(LE_STRUCT, g, x, whole, TYPED(g, x));
        if (cases[i].good ? !holds(k, step) : !fails(k, step)) {
            fprintf(stderr, "%s: the fields of a record\n", cases[i].name);
            return false;
        }
    }
    LeanTerm pair = at(k, "Pair"), g = extend(k, extend(k, nil, pair), pair), make = at(k, "Pair.mk");
    LeanTerm first_field = field_of(k, "Pair", 0, x), last = field_of(k, "Pair", 1, x);
    FAILS(LE_STRUCT, g, x, app2(k, make, last, first_field), TYPED(g, x));
    FAILS(LE_STRUCT, g, x, app2(k, make, first_field, last), TYPED(g, y));
    FAILS(LE_STRUCT, g, x, app2(k, make, first_field, last), 0);

    /* Were the first field of a proof a term, 5 would equal 7. */
    LeanTerm ne = app(k, at_one(k, "Nonempty"), nat), e = extend(k, nil, ne), hidden = field_of(k, "Nonempty", 0, x);
    LeanProof path[2];
    for (uint32_t i = 0; i < 2; ++i) {
        LeanTerm number = literal(k, i ? 7 : 5), proof = app2(k, at_one(k, "Nonempty.intro"), nat, number);
        LeanTerm shown = field_of(k, "Nonempty", 0, proof);
        LeanProof equal = lean_issue(k, STEP(LE_IRREL, e, x, proof, TYPED(e, x), TYPED(e, proof), SAME(e, ne), TYPED(e, ne)));
        equal = lean_issue(k, STEP(LE_PROJ, e, hidden, shown, equal));
        path[i] = lean_issue(k, STEP(LE_TRANS, e, hidden, number, equal, lean_issue(k, STEP(LE_FIELD, e, shown, number, SAME(e, proof)))));
        CHECK(path[i]);
    }
    FAILS(LE_TRANS, e, literal(k, 5), literal(k, 7), lean_symm(k, path[0]), path[1]);
    FAILS(LE_TRANS, e, literal(k, 5), literal(k, 7), lean_symm(k, path[0]), path[1], TYPED(e, literal(k, 5)));
    return true;
}

static bool computation_steps(LeanKernel *k) {
    LeanTerm nil = k->nil, nat = at(k, "Nat"), boolean = at(k, "Bool"), x = var(k, 0), y = var(k, 1);
    LeanTerm zero = at(k, "Nat.zero"), next = at(k, "Nat.succ"), two = at(k, "two"), given = at(k, "given");
    LeanTerm yes = at(k, "Bool.true"), no = at(k, "Bool.false"), g = extend(k, nil, nat), h = extend(k, g, nat);
    LeanTerm one = literal(k, 1), three = literal(k, 3), make = at(k, "Pair.mk"), pair = app2(k, make, two, zero);

    /* two equals (fun _ : Bool => two) 0, which has no type. */
    LeanTerm absurd = app(k, lam(k, boolean, two), zero);
    LeanProof worse = lean_symm(k, lean_issue(k, STEP(LE_BETA, nil, absurd, two, 0)));
    LeanProof half = lean_issue(k, STEP(LE_APP, nil, app(k, make, two), app(k, make, absurd), SAME(nil, make), worse));
    LeanProof spoiled = lean_issue(k, STEP(LE_APP, nil, pair, app2(k, make, absurd, zero), half, SAME(nil, zero)));
    LeanTerm got = field_of(k, "Pair", 0, pair);
    HOLDS(LE_FIELD, nil, got, two, SAME(nil, pair));
    FAILS(LE_FIELD, nil, got, zero, SAME(nil, pair));
    FAILS(LE_FIELD, nil, got, two, 0);
    FAILS(LE_FIELD, nil, got, zero, SAME(nil, app2(k, make, zero, zero)));
    FAILS(LE_FIELD, nil, got, absurd, spoiled);
    FAILS(LE_FIELD, nil, field_of(k, "At", 0, pair), two, SAME(nil, pair));
    FAILS(LE_FIELD, nil, field_of(k, "Pair", 2, pair), zero, SAME(nil, pair));

    LeanTerm rec = app3(k, at_one(k, "Nat.rec"), lam(k, nat, boolean), yes, lam(k, nat, lam(k, boolean, no)));
    LeanTerm step = second(k, rec), more = app(k, next, two);
#define AFTER(n) app2(k, step, n, app(k, rec, n))
    HOLDS(LE_IOTA, nil, app(k, rec, zero), yes, SAME(nil, zero));
    FAILS(LE_IOTA, nil, app(k, rec, zero), no, SAME(nil, zero));
    HOLDS(LE_IOTA, nil, app(k, rec, more), AFTER(two), SAME(nil, more));
    FAILS(LE_IOTA, nil, app(k, rec, more), AFTER(zero), SAME(nil, more));
    FAILS(LE_IOTA, nil, app(k, rec, more), yes, SAME(nil, zero));
    FAILS(LE_IOTA, nil, app(k, rec, more), AFTER(two), 0);
    HOLDS(LE_IOTA, nil, app(k, rec, three), AFTER(literal(k, 2)), SAME(nil, three));
    FAILS(LE_IOTA, nil, app(k, rec, three), AFTER(three), SAME(nil, three));
    FAILS(LE_IOTA, nil, app(k, rec, given), yes, SAME(nil, given));
    FAILS(LE_IOTA, nil, app(k, rec, yes), yes, SAME(nil, yes));
    FAILS(LE_IOTA, nil, rec, yes, SAME(nil, step));
    LeanProof grown = lean_issue(k, STEP(LE_APP, nil, more, app(k, next, absurd), SAME(nil, next), worse));
    FAILS(LE_IOTA, nil, app(k, rec, more), AFTER(absurd), grown);

    /* A proof of an equation is reflexivity when the two sides agree. */
    LeanTerm level = succ(k, k->zero), equation = app(k, at_one(k, "Eq"), nat), refl = app2(k, at_one(k, "Eq.refl"), nat, y);
    LeanTerm same = app2(k, equation, y, y), differ = app2(k, equation, y, x);
    LeanTerm cast = app2(k, app3(k, constant(k, lean_name(k, "Eq.rec"), LEAN_TUPLE(k, level, level)), nat, y,
                                 lam(k, nat, lam(k, app2(k, equation, var(k, 2), x), nat))), zero, y);
    LeanTerm hold = extend(k, h, same), apart = extend(k, h, differ);
    cast = lift(k, cast, 1);
    LeanTerm shown_same = lift(k, same, 1), shown_differ = lift(k, differ, 1), given_refl = lift(k, refl, 1);
    LeanProof unique = lean_issue(k, STEP(LE_IRREL, hold, x, given_refl, TYPED(hold, x), TYPED(hold, given_refl),
                                          SAME(hold, shown_same), TYPED(hold, shown_same)));
    HOLDS(LE_IOTA, hold, app(k, cast, x), zero, unique);
    FAILS(LE_IOTA, hold, app(k, cast, x), zero, SAME(hold, x));
    FAILS(LE_IOTA, hold, app(k, cast, x), y, unique);
    FAILS(LE_IRREL, apart, x, given_refl, TYPED(apart, x), TYPED(apart, given_refl), SAME(apart, shown_differ), TYPED(apart, shown_differ));

    LeanTerm relation = lam(k, nat, lam(k, nat, at(k, "True")));
    LeanTerm cls = app3(k, at_one(k, "Quot.mk"), nat, relation, zero), respects = at(k, "fact");
    LeanTerm to = app3(k, constant(k, lean_name(k, "Quot.lift"), LEAN_TUPLE(k, level, level)), nat, relation, nat);
    LeanTerm lifted = app(k, app2(k, to, next, respects), cls);
    LeanTerm shown = app(k, app(k, app3(k, at_one(k, "Quot.ind"), nat, relation, given), next), cls);
    HOLDS(LE_QUOT, nil, lifted, app(k, next, zero), SAME(nil, cls));
    FAILS(LE_QUOT, nil, lifted, app(k, next, two), SAME(nil, cls));
    FAILS(LE_QUOT, nil, lifted, app(k, respects, zero), SAME(nil, cls));
    FAILS(LE_QUOT, nil, app(k, app2(k, to, next, respects), given), app(k, next, zero), SAME(nil, cls));
    /* Not every term with three arguments is the class of the last one. */
    LeanTerm other = app3(k, at_one(k, "Quot"), nat, relation, zero);
    FAILS(LE_QUOT, nil, app(k, app2(k, to, next, respects), other), app(k, next, zero), SAME(nil, other));
    HOLDS(LE_QUOT, nil, shown, app(k, next, zero), SAME(nil, cls));
    FAILS(LE_QUOT, nil, shown, app(k, given, zero), SAME(nil, cls));
    FAILS(LE_QUOT, nil, app(k, rec, cls), app(k, next, zero), SAME(nil, cls));

    LeanTerm text = LEAN_NODE(k, L_STRING, tc_string(k->terms, "ab", 2)), low = LEAN_TUPLE(k, k->zero);
    LeanTerm letter = at(k, "Char"), cons = app(k, constant(k, lean_name(k, "List.cons"), low), letter);
    LeanTerm a = app(k, at(k, "Char.ofNat"), literal(k, 'a')), b = app(k, at(k, "Char.ofNat"), literal(k, 'b'));
    LeanTerm end = app(k, constant(k, lean_name(k, "List.nil"), low), letter), string = at(k, "String.ofList");
    HOLDS(LE_LITERAL, nil, three, app(k, next, literal(k, 2)), 0);
    FAILS(LE_LITERAL, nil, three, app(k, next, three), 0);
    HOLDS(LE_LITERAL, nil, literal(k, 0), zero, 0);
    FAILS(LE_LITERAL, nil, literal(k, 0), app(k, next, literal(k, 0)), 0);
    HOLDS(LE_LITERAL, nil, text, app(k, string, app2(k, cons, a, app2(k, cons, b, end))), 0);
    FAILS(LE_LITERAL, nil, text, app(k, string, app2(k, cons, b, app2(k, cons, a, end))), 0);
    FAILS(LE_LITERAL, nil, text, app(k, string, app2(k, cons, a, end)), 0);

    LeanTerm plus = at(k, "Nat.add"), product = at(k, "Nat.mul"), sum = app2(k, plus, literal(k, 2), three);
    HOLDS(LE_COMPUTE, nil, sum, literal(k, 5), SAME(nil, literal(k, 2)), SAME(nil, three));
    FAILS(LE_COMPUTE, nil, sum, literal(k, 6), SAME(nil, literal(k, 2)), SAME(nil, three));
    FAILS(LE_COMPUTE, nil, sum, literal(k, 6), SAME(nil, three), SAME(nil, three));
    FAILS(LE_COMPUTE, nil, sum, literal(k, 5), SAME(nil, literal(k, 2)));
    FAILS(LE_COMPUTE, nil, app2(k, product, literal(k, 2), three), literal(k, 6), SAME(nil, literal(k, 2)), SAME(nil, three));
    HOLDS(LE_COMPUTE, nil, app(k, next, three), literal(k, 4), SAME(nil, three));
    FAILS(LE_COMPUTE, nil, app(k, next, three), three, SAME(nil, three));
    const char *const operations[] = {"Nat.add", "Nat.sub", "Nat.beq", "Nat.ble"};
    for (uint32_t m = 0; m < 4; ++m)
        for (uint32_t n = 0; n < 4; ++n) {
            LeanTerm answers[] = {literal(k, m+n), literal(k, m > n ? m-n : 0), m == n ? yes : no, m <= n ? yes : no};
            LeanTerm wrong[] = {literal(k, m+n+1), literal(k, m+1), m == n ? no : yes, m <= n ? no : yes};
            for (unsigned i = 0; i < 4; ++i) {
                LeanTerm query = app2(k, at(k, operations[i]), literal(k, m), literal(k, n));
                HOLDS(LE_COMPUTE, nil, query, answers[i], SAME(nil, literal(k, m)), SAME(nil, literal(k, n)));
                FAILS(LE_COMPUTE, nil, query, wrong[i], SAME(nil, literal(k, m)), SAME(nil, literal(k, n)));
                HOLDS(LE_OBSERVE, nil, query, answers[i], 0);
                FAILS(LE_OBSERVE, nil, query, wrong[i], 0);
            }
        }
    HOLDS(LE_OFFSET, h, app2(k, plus, y, app(k, next, x)), app(k, next, app2(k, plus, y, x)), SAME(h, app(k, next, x)));
    FAILS(LE_OFFSET, h, app2(k, plus, y, app(k, next, x)), app(k, next, app2(k, plus, x, y)), SAME(h, app(k, next, x)));
    FAILS(LE_OFFSET, h, app2(k, plus, y, x), app(k, next, app2(k, plus, y, x)), SAME(h, x));
    HOLDS(LE_OFFSET, h, app2(k, plus, y, zero), y, SAME(h, zero));
    FAILS(LE_OFFSET, h, app2(k, plus, y, zero), zero, SAME(h, zero));
    HOLDS(LE_OFFSET, h, app2(k, plus, y, three), app(k, next, app2(k, plus, y, literal(k, 2))), SAME(h, three));
    FAILS(LE_OFFSET, h, app2(k, plus, y, three), app(k, next, app2(k, plus, y, three)), SAME(h, three));
    FAILS(LE_OFFSET, h, app2(k, product, y, app(k, next, x)), app(k, next, app2(k, product, y, x)), SAME(h, app(k, next, x)));

    LeanTerm test = at(k, "isZero"), is_zero = define_local(k, nil, nat, zero), is_one = define_local(k, nil, nat, one);
    HOLDS(LE_OBSERVE, nil, app(k, test, zero), yes, 0);
    FAILS(LE_OBSERVE, nil, app(k, test, zero), no, 0);
    FAILS(LE_OBSERVE, g, app(k, test, x), yes, 0);
    FAILS(LE_OBSERVE, g, app(k, test, x), no, 0);
    HOLDS(LE_OBSERVE, is_zero, app(k, test, x), yes, 0);
    FAILS(LE_OBSERVE, is_one, app(k, test, x), yes, 0);
    HOLDS(LE_OBSERVE, is_one, app(k, test, x), no, 0);
    /* Observation reads a delayed local even in the absence of an
     * explicit lookup. Preserve that dependency through symmetry. */
    LeanProof seen = lean_issue(k, STEP(LE_OBSERVE, is_zero, app(k, test, x), yes, 0));
    CHECK(seen);
    FAILS(LE_CONTEXT, is_one, app(k, test, x), yes, seen);
    FAILS(LE_CONTEXT, is_one, yes, app(k, test, x), lean_symm(k, seen));
    /* Combine an observation with a distant lookup under the same
     * binder. Only the distant lookup appears in the index list. */
    LeanTerm old = define_local(k, nil, nat, zero);
    for (unsigned j = 0; j < 65; ++j) old = extend(k, old, nat);
    LeanTerm deep = define_local(k, old, nat, zero);
    LeanTerm changed = define_local(k, old, nat, one);
    LeanTerm v = var(k, 66), left = app2(k, plus, v, app2(k, plus, x, zero));
    LeanProof distant = lean_issue(k, STEP(LE_LOOKUP, deep, v, zero, 0));
    LeanProof partial = lean_issue(k, STEP(LE_APP, deep, first(k, left), app(k, plus, zero),
                                          SAME(deep, plus), distant));
    CHECK(distant && partial);
    HOLDS(LE_CONTEXT, changed, first(k, left), app(k, plus, zero), partial);
    LeanTerm closed = app2(k, plus, zero, literal(k, 0));
    LeanProof observed = lean_issue(k, STEP(LE_OBSERVE, deep, second(k, left), literal(k, 0), 0));
    LeanProof joined = lean_issue(k, STEP(LE_APP, deep, left, closed, partial, observed));
    CHECK(observed && joined);
    FAILS(LE_CONTEXT, changed, left, closed, joined);
    /* A local definition can use the ones before it. */
    LeanTerm both = define_local(k, is_zero, nat, one), first_one = define_local(k, both, nat, y), last = define_local(k, both, nat, x);
    HOLDS(LE_OBSERVE, first_one, app(k, test, x), yes, 0);
    FAILS(LE_OBSERVE, first_one, app(k, test, x), no, 0);
    HOLDS(LE_OBSERVE, last, app(k, test, x), no, 0);
    FAILS(LE_OBSERVE, last, app(k, test, x), yes, 0);
    FAILS(LE_OBSERVE, nil, app(k, test, at(k, "secret")), no, 0);
    FAILS(LE_OBSERVE, nil, app(k, test, given), no, 0);
    /* An evaluation that ran out of its allowance can be taken up again. */
    LeanTerm goal = app(k, test, app2(k, plus, two, two));
    for (uint64_t left = 1; left < 80; ++left) {
        k->remaining = left;
        CHECK(lean_observation(k, nil, goal, no) || k->status == LEAN_RESOURCE);
        k->status = LEAN_ACCEPT;
        k->reason = NULL;
        k->limit = LEAN_NO_LIMIT;
        k->remaining = UINT64_MAX;
        CHECK(lean_observation(k, nil, goal, no));
        lean_end_evaluation(k);
    }
    HOLDS(LE_OBSERVE, nil, sum, literal(k, 5), 0);
    FAILS(LE_OBSERVE, nil, sum, literal(k, 6), 0);
    FAILS(LE_OBSERVE, nil, app2(k, product, literal(k, 2), three), literal(k, 5), 0);
    HOLDS(LE_OBSERVE, nil, app2(k, product, literal(k, 2), three), literal(k, 6), 0);
    FAILS(LE_OBSERVE, nil, app2(k, plus, two, zero), two, 0);
    FAILS(LE_OBSERVE, nil, app(k, test, zero), yes, SAME(nil, zero));
    FAILS(LE_COUNT, nil, zero, zero, 0);
    return true;
}

/* One polymorphic definition, two demands. The numeric observer may
 * force a data major but leaves a proof major to the typed rules in the
 * later releases. Test both orders within the same evaluation cache. */
static bool observation_instances(const char *path, bool proof_major) {
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_OPEN};
    LeanHistory h;
    CHECK(lean_history_open(&h, &opts));
    FILE *input = fopen(path, "rb");
    CHECK(input);
    LeanVerdict verdict = lean_history_read(&h, input, &opts);
    CHECK(!fclose(input) && verdict == LEAN_ACCEPT);
    LeanKernel *k = &h.kernel;
    CHECK(k->version->evaluates_proof_major == proof_major);
    lean_begin(k, k->nil);
    LeanTerm one = succ(k, k->zero), zero = k->zero;
    LeanTerm positive = LEAN_NODE(k, L_MAX, zero, one);
    LeanTerm empty = LEAN_NODE(k, L_IMAX, one, zero);
    LeanTerm levels[] = {one, zero, positive, empty};
    LeanTerm answer = lean_name(k, "answer"), result = literal(k, 17);
    for (unsigned reverse = 0; reverse < 2; ++reverse) {
        lean_end_evaluation(k);
        for (unsigned j = 0; j < 4; ++j) {
            unsigned n = reverse ? 3 - j : j;
            LeanTerm t = constant(k, answer, LEAN_TUPLE(k, levels[n]));
            CHECK(!!lean_observation(k, k->nil, t, result) == (proof_major || n % 2 == 0));
            CHECK(!lean_observation(k, k->nil, t, literal(k, 18)) && !k->status);
        }
    }
    CHECK(listed(k, NULL));
    if (!proof_major) {
        LeanTerm hidden = constant(k, answer, LEAN_TUPLE(k, zero));
        FAILS(LE_OBSERVE, k->nil, hidden, result, 0);
    }
    lean_history_close(&h);
    return true;
}

/* One numeric observation stops when its major premise becomes a proof.
 * The same equation still has a derivation by congruence. Unfold the
 * alias, use the admitted recursor rule, apply the identity and compare
 * the resulting constructor with the expansion of the literal. */
static bool expanded_zero(LeanKernel *k, const LeanDecl *claim) {
    LeanTerm g = k->nil;
    lean_begin(k, claim->params);
    LeanProof typed = lean_infer(k, g, claim->value);
    LeanTerm a = result(k, typed), b = claim->type;
    LeanTerm l = first(k, a), r = first(k, b), t = second(k, r), numeral = second(k, l);
    LeanTerm alias = second(k, t), body = lean_unfold(k, alias);
    CHECK(typed && first(k, l) == first(k, r) && second(k, b) == numeral &&
          second(k, a) == numeral && body);
    LeanProof delta = lean_issue(k, STEP(LE_DELTA, g, alias, body, 0));
    LeanProof iota = lean_computation(k, LE_IOTA, g, t, delta, 0);
    LeanTerm redex = result(k, iota), zero = at(k, "Nat.zero");
    CHECK(delta && iota && lean_beta(k, redex) == zero);
    LeanProof beta = lean_issue(k, STEP(LE_BETA, g, redex, zero, 0));
    LeanProof unpack = lean_issue(k, STEP(LE_LITERAL, g, numeral, zero, 0));
    LeanProof eq = lean_trans(k, unpack, lean_symm(k, lean_trans(k, iota, beta)));
    CHECK(eq && lean_converted(k, eq, g, numeral) == t);
    LeanProof left = lean_issue(k, STEP(LE_APP, g, l, r, SAME(g, first(k, l)), eq));
    LeanProof both = lean_issue(k, STEP(LE_APP, g, a, b, left, SAME(g, numeral)));
    LeanProof root = lean_cast(k, typed, both);
    LeanEvidence e = lean_evidence(k, root);
    CHECK(root && lean_replay(k, &e, g, claim->value, claim->type));
    CHECK(!lean_replay(k, &e, g, claim->value, at(k, "Nat")));
    return true;
}

/* Source and target have separate declarations, versions, binders and
 * evaluation states. They share only immutable term identities. Neither
 * history may recycle ids while the other one is borrowing them. */
static bool exchange_controls(char **paths, bool observed) {
    CettaLeanCliOpts opts = {.max_steps=CETTA_LEAN_DECLARATION_WORK, .per_declaration=true,
                            .profile=CETTA_LEAN_PROFILE_OPEN};
    LeanHistory src;
    CHECK(lean_history_open(&src, &opts));
    src.collect_at = UINT32_MAX;
    FILE *input = fopen(paths[0], "rb");
    CHECK(input && lean_history_read(&src, input, &opts) == LEAN_ACCEPT && !fclose(input));
    LeanKernel *k = &src.kernel;
    CHECK(k->count && k->graph.witness);
    LeanDecl claim = k->decls[k->count-1];
    CHECK(claim.kind == LD_THM && claim.value);
    LeanEvidence e = lean_evidence(k, k->graph.witness);
    CHECK(lean_replay(k, &e, k->nil, claim.value, claim.type));

    LeanHistory dst = {.budget=opts.max_steps, .per_declaration=true,
                       .pinned=tc_terms_extent(k->terms), .collect_at=UINT32_MAX};
    LeanKernel *other = &dst.kernel;
    CHECK(lean_init_shared(other, &opts, k->terms));
    /* Fresh search finds an explicit derivation even when the
     * release comparison did not. Roll it back before checking
     * the earlier graph in an independently built target prefix. */
    LeanObservation result;
    input = fopen(paths[1], "rb");
    CHECK(input && lean_history_check(&dst, input, false, &result) == LEAN_ACCEPT);
    CHECK(!fclose(input) && !dst.size && !other->count);
    lean_observation_free(&result);
    input = fopen(paths[2], "rb");
    CHECK(input && lean_history_read(&dst, input, &opts) == LEAN_ACCEPT && !fclose(input));
    CHECK(other->version != k->version && other->count + 1 == k->count);
    CHECK(!lean_find(other, claim.name));
    lean_begin(other, claim.params);
    /* The borrowed view cannot change its prefix or release. A
     * proposed derivation in the target must validate every step
     * again, including its endpoint against the requested type. */
    e.declarations = other->count;
    CHECK(!lean_replay(other, &e, other->nil, claim.value, claim.type));
    e.version = other->version;
    CHECK(lean_replay(other, &e, other->nil, claim.value, claim.type) == !observed);
    CHECK(!lean_replay(other, &e, other->nil, claim.value, other->prop));
    if (observed) CHECK(expanded_zero(other, &claim));
    CHECK(!other->status);
    lean_history_close(&dst);

    /* Once a history has a declaration, neither a branch nor
     * a committed suffix can switch its interpretation. */
    size_t roots = src.size;
    const LeanVersion *version = k->version;
    for (unsigned extend = 0; extend < 2; ++extend) {
        input = fopen(paths[1], "rb");
        CHECK(input && lean_history_check(&src, input, extend, &result) == LEAN_DECLINE);
        CHECK(!fclose(input) && result.reason && !strcmp(result.reason, "export version"));
        CHECK(!result.added && src.size == roots && k->version == version);
        lean_observation_free(&result);
    }
    lean_history_close(&src);
    return true;
}

static bool no_additions(TcRetainer *r, const void *context) {
    (void)r;
    (void)context;
    return true;
}

static bool save_theorem(TcRetainer *r, const void *context) {
    LeanDecl *const *d = context;
    return tc_retain_stored(r, (*d)->value, &(*d)->stored);
}

/* For any A, P : A → Prop, a : A and h : P a the theorem supplies a
 * record of two proofs. Its first field uses P a and h under a binder. */
static LeanTerm body_of_pair(LeanKernel *k, LeanTerm level, bool wrong) {
    LeanTerm x = var(k, 0), y = var(k, 1);
    LeanTerm argument = app(k, var(k, 2), y);
    LeanTerm field = app(k, lam(k, argument, at(k, wrong ? "Nat.zero" : "True.intro")), x);
    LeanTerm pair = app2(k, at(k, "Both.mk"), field, at(k, "fact"));
    return lam(k, sort(k, level), lam(k, pi(k, x, k->prop), lam(k, y, lam(k, app(k, y, x), pair))));
}

static bool stored_projections(LeanHistory *h) {
    LeanKernel *k = &h->kernel;
    if (!k->version->reveals_theorems) return true;
    LeanTerm x = var(k, 0), y = var(k, 1), u = lean_name(k, "storedU");
    LeanTerm level = LEAN_NODE(k, L_PARAM, u), params = LEAN_TUPLE(k, u);
    LeanTerm name = lean_name(k, "storedPair");
    LeanTerm type = pi(k, sort(k, level), pi(k, pi(k, x, k->prop),
                    pi(k, y, pi(k, app(k, y, x), at(k, "Both")))));
    lean_release_scratch(k);
    CHECK(tc_terms_collect_append(k->terms, tc_terms_extent(k->terms), no_additions, NULL, &h->prefix));
    LeanDecl theorem = {.kind=LD_THM, .name=name, .params=params, .type=type,
                        .value=body_of_pair(k, level, false)};
    CHECK(lean_admit(k, &(LeanBlock){.decls=&theorem, .size=1}));
    LeanDecl *installed = k->decls + k->count - 1;
    CHECK(installed->value == theorem.value && !installed->stored);
    for (unsigned pass = 0; pass <= 4; ++pass) {
        if (pass) {
            lean_release_scratch(k);
            if (pass == 1) {
                CHECK(tc_terms_collect_append(k->terms, 1, save_theorem, &installed, &h->prefix));
                CHECK(installed->stored);
                installed->value = 0;
            } else CHECK(tc_terms_collect_append(k->terms, 1, no_additions, NULL, &h->prefix));
            for (unsigned j = 0; j < 256; ++j) CHECK(small(k, 9000+256*pass+j));
        }
        lean_begin(k, k->nil);
        LeanTerm worlds[] = {k->zero, succ(k, k->zero)};
        for (unsigned j = 0; j < 2; ++j) {
            LeanTerm v = worlds[(pass+j)%2];
            LeanTerm head = constant(k, name, LEAN_TUPLE(k, v));
            LeanTerm body = lean_theorem_body(k, head);
            CHECK(body && body == body_of_pair(k, v, false));
            CHECK(body != body_of_pair(k, v, true));
            CHECK(!lean_theorem_body(k, mono(k, name)));
        }
        LeanTerm nat = at(k, "Nat"), truth = at(k, "True"), intro = at(k, "True.intro");
        LeanTerm head = constant(k, name, LEAN_TUPLE(k, worlds[1]));
        LeanTerm args[] = {nat, lam(k, nat, truth), at(k, "Nat.zero"), intro};
        LeanTerm call = lean_apply(k, head, args, 4);
        CHECK(lean_check(k, k->nil, call, at(k, "Both")));
        for (unsigned j = 0; j < 2; ++j) {
            LeanTerm field = field_of(k, "Both", j, call);
            LeanProof typed = lean_check(k, k->nil, field, truth);
            CHECK(typed && lean_value(k, k->nil, field) == (j ? at(k, "fact") : intro));
            LeanEvidence e = lean_evidence(k, typed);
            CHECK(lean_replay(k, &e, k->nil, field, truth));
            CHECK(!lean_replay(k, &e, k->nil, field, nat));
        }
        lean_begin(k, params);
        CHECK(!lean_check(k, k->nil, body_of_pair(k, level, true), type));
        CHECK(!k->status && lean_check(k, k->nil, body_of_pair(k, level, false), type));
    }
    return true;
}

/* A source argument is free under the body's last lambda. Reduction
 * must lift it, while the binder in the second argument stays local.
 * Changing the resulting index captures a variable and breaks replay. */
static bool suspension_steps(LeanKernel *k) {
    LeanTerm prop = k->prop, nil = k->nil, g = extend(k, nil, prop);
    LeanTerm x = var(k, 0), y = var(k, 1);
    LeanTerm fn = lam(k, prop, lam(k, prop, lam(k, prop, var(k, 2))));
    LeanTerm witness = pi(k, prop, x);
    LeanTerm source = app2(k, fn, x, witness), target = lam(k, prop, y);
    LeanTerm type = pi(k, prop, prop);
    CHECK(lean_check(k, g, source, type) && lean_check(k, g, target, type));
    CHECK(lean_suspended_head(k,source,true) == target);
    LeanProof path = lean_suspended_contraction(k, g, source);
    CHECK(path && result(k, path) == target && lean_step(k, path)->directions == LE_FORWARD);
    CHECK(lean_validate(k, lean_step(k, path)));
    HOLDS(LE_SUSPENDED, g, source, target, 0);
    FAILS(LE_SUSPENDED, g, source, lam(k, prop, x), 0);
    FAILS(LE_SUSPENDED, g, target, source, 0);
    FAILS(LE_SUSPENDED, g, source, target, path);
    LeanTerm local = let(k, prop, x, app(k, lam(k, prop, y), witness));
    CHECK(lean_check(k, g, local, prop));
    CHECK(result(k, lean_suspended_contraction(k, g, local)) == x);
    HOLDS(LE_SUSPENDED, g, local, x, 0);
    FAILS(LE_SUSPENDED, g, local, witness, 0);

    LeanTerm nat = at(k, "Nat"), zero = at(k, "Nat.zero");
    LeanTerm pair = at(k, "Pair"), turn = at(k, "Pair.mk");
    LeanTerm a = app(k, at(k, "Nat.succ"), zero);
    LeanTerm reverse = lam(k, nat, lam(k, nat, app2(k, turn, x, y)));
    LeanTerm typed = pi(k, nat, pi(k, nat, pair));
    LeanDecl d = {.kind=LD_DEF, .name=lean_name(k, "turnPair"), .params=nil,
                  .type=typed, .value=reverse};
    CHECK(lean_admit(k, &(LeanBlock){.decls=&d,.size=1}));
    LeanTerm object = app2(k, at(k, "turnPair"), zero, a);
    /* A strict demand receives the original pending bindings. Here the
     * first argument is supplied and the second is in the caller's
     * context. Opening the two lambdas must not capture that variable. */
    LeanTerm outer = extend(k, nil, nat), major = app2(k, at(k,"turnPair"), x, y);
    for (unsigned j = 0; j < 2; ++j) {
        LeanTerm capture = app(k, lam(k, nat, field_of(k,"Pair", j, major)), a);
        CHECK(lean_check(k, outer, capture, nat));
        CHECK(lean_suspended_head(k,capture,true) == (j ? a : x));
        HOLDS(LE_SUSPENDED, outer, capture, j ? a : x, 0);
        FAILS(LE_SUSPENDED, outer, capture, j ? x : a, 0);
        LeanTerm field = field_of(k, "Pair", j, object), answer = j ? zero : a;
        CHECK(lean_check(k, nil, field, nat));
        CHECK(result(k, lean_suspended_contraction(k, nil, field)) == answer);
        HOLDS(LE_SUSPENDED, nil, field, answer, 0);
        FAILS(LE_SUSPENDED, nil, field, j ? a : zero, 0);
        FAILS(LE_SUSPENDED, nil, field_of(k, "At", j, object), answer, 0);
        FAILS(LE_SUSPENDED, nil, field_of(k, "Pair", 2, object), answer, 0);
    }
    LeanTerm same = app2(k, at_one(k, "same"), nat, a);
    CHECK(lean_check(k, nil, same, nat));
    CHECK(result(k, lean_suspended_contraction(k, nil, same)) == a);
    HOLDS(LE_SUSPENDED, nil, same, a, 0);
    FAILS(LE_SUSPENDED, nil, same, zero, 0);
    FAILS(LE_SUSPENDED, nil, app2(k, at(k, "same"), nat, a), a, 0);
    CHECK(!lean_check(k, nil, app2(k, constant(k, lean_name(k, "same"),
                      LEAN_TUPLE(k, k->zero)), nat, a), nat));
    return true;
}

/* Use a computed field or branch in both endpoints of a dependent
 * type. The other branch must remain distinguishable. */
static bool placed_computation(LeanKernel *k, LeanTerm type, LeanTerm from,
                               LeanTerm to, LeanTerm other) {
    LeanTerm eq = app(k, at_one(k,"Eq"), type);
    LeanTerm proof = app2(k, at_one(k,"Eq.refl"), type, from);
    LeanTerm target = app2(k, eq, to, to), wrong = app2(k, eq, other, other);
    lean_begin(k, k->nil);
    CHECK(lean_formation(k, target, NULL, NULL) && lean_formation(k, wrong, NULL, NULL));
    lean_begin(k, k->nil);
    CHECK(lean_check(k, k->nil, proof, target));
    CHECK(!lean_check(k, k->nil, proof, wrong) && !k->status);
    return true;
}

static bool placed_steps(LeanKernel *k) {
    LeanTerm nat = at(k,"Nat"), zero = at(k,"Nat.zero"), one = app(k, at(k,"Nat.succ"), zero);
    LeanTerm boolean = at(k,"Bool"), yes = at(k,"Bool.true"), no = at(k,"Bool.false");
    LeanTerm record = app2(k, at(k,"Pair.mk"), one, zero);
    LeanTerm fst = field_of(k,"Pair", 0, record), snd = field_of(k,"Pair", 1, record);
    LeanTerm rec = app3(k, at_one(k,"Nat.rec"), lam(k, nat, boolean), yes, lam(k, nat, lam(k, boolean, no)));
    LeanTerm op = at_one(k,"Nat.rec");
    const LeanDecl *decl = lean_find(k, first(k, op));
    unsigned arity = 0;
    CHECK(decl && lean_strict_recursor(k, decl, op, 4, &arity) && arity == 4);
    CHECK(!lean_strict_recursor(k, decl, op, 3, &arity));
    CHECK(!lean_strict_recursor(k, decl, at(k,"Nat.rec"), 4, &arity));
    CHECK(!lean_strict_recursor(k, decl, at_one(k,"Eq"), 4, &arity));
    LeanDecl altered = *decl;
    altered.nested = 1;
    CHECK(!lean_strict_recursor(k, &altered, op, 4, &arity));
    altered = *decl;
    ++altered.indices;
    CHECK(!lean_strict_recursor(k, &altered, op, 5, &arity));
    altered = *decl;
    altered.singleton = true;
    CHECK(!lean_strict_recursor(k, &altered, op, 4, &arity));
    altered = *decl;
    ++altered.minors;
    CHECK(!lean_strict_recursor(k, &altered, op, 5, &arity));
    altered = *decl;
    ++altered.motives;
    CHECK(!lean_strict_recursor(k, &altered, op, 5, &arity));
    altered = *decl;
    altered.members = LEAN_TUPLE(k, decl->family, decl->family);
    CHECK(!lean_strict_recursor(k, &altered, op, 4, &arity));
    LeanTerm first_case = app(k, rec, fst), second_case = app(k, rec, snd);
    CHECK(lean_suspended_head(k, first_case, true) == no && lean_suspended_head(k, second_case, true) == yes);
    CHECK(!lean_suspended_head(k, app(k, rec, yes), true));
    CHECK(!lean_suspended_head(k, app(k, rec, field_of(k,"At", 0, record)), true));
    CHECK(!lean_suspended_head(k, app(k, rec, field_of(k,"Pair", 2, record)), true));
    /* A receiver needs several steps. Its strict demand defers when
     * the declared result type depends on the changing major. The
     * evidence reader can still reconstruct the individual steps. */
    LeanTerm computed = app2(k, at(k, "turnPair"), zero, one);
    LeanTerm member = field_of(k, "Pair", 0, computed);
    LeanTerm repeated = app(k, rec, member);
    CHECK(!lean_suspended_head(k, repeated, true));
    HOLDS(LE_SUSPENDED, k->nil, repeated, no, 0);
    CHECK(lean_value(k, k->nil, repeated) == no);
    LeanTerm x = var(k, 0), y = var(k, 1);
    LeanTerm family = at(k, "At"), intro = at(k, "At.mk"), next = at(k, "Nat.succ");
    LeanTerm motive = lam(k, nat, app(k, family, x));
    LeanTerm base = app(k, intro, zero);
    LeanTerm step = lam(k, nat, lam(k, app(k, family, x), app(k, intro, app(k, next, y))));
    LeanTerm dependent = app(k, app3(k, op, motive, base, step), member);
    LeanTerm expected = app(k, intro, one);
    CHECK(lean_check(k, k->nil, dependent, app(k, family, one)));
    CHECK(lean_agree(k, k->nil, dependent, expected));
    HOLDS(LE_SUSPENDED, k->nil, dependent, expected, 0);
    FAILS(LE_SUSPENDED, k->nil, dependent, base, 0);
    /* A bare family as motive has no lambda head. */
    LeanTerm direct = app(k, app3(k, op, family, base, step), member);
    CHECK(!lean_suspended_head(k, direct, true));
    /* Ordinary WHNF compacts the major to a numeral before choosing
     * the successor method. Its predecessor is therefore literal 0. */
    LeanTerm ordinary = lean_value(k, k->nil, direct);
    CHECK(ordinary == app(k, intro, app(k, next, literal(k, 0))));
    CHECK(lean_agree(k, k->nil, ordinary, expected));
    CHECK(!lean_agree(k, k->nil, ordinary, base));

    /* The motive is supplied through an outer binder, followed by
     * two newer method slots. Slot lookup must recover its own scope. */
    LeanTerm z = var(k, 2), type = sort(k, succ(k, k->zero));
    LeanTerm step_type = pi(k, nat, pi(k, app(k, z, x), app(k, var(k, 3), app(k, next, y))));
    LeanTerm wrapped = lam(k, pi(k, nat, type), lam(k, app(k, x, zero), lam(k, step_type,
                             app(k, app3(k, op, z, y, x), member))));
    LeanTerm supplied = app3(k, wrapped, motive, base, step);
    CHECK(lean_check(k, k->nil, supplied, app(k, family, one)));
    HOLDS(LE_SUSPENDED, k->nil, supplied, expected, 0);
    FAILS(LE_SUSPENDED, k->nil, supplied, base, 0);

    /* At level one this polymorphic family carries data. A changed
     * level cannot also type the same supplied fields. */
    LeanTerm boxed = app2(k, at_one(k, "Box.mk"), nat, one);
    LeanTerm projected = app(k, rec, field_of(k, "Box", 0, boxed));
    CHECK(lean_check(k, k->nil, projected, boolean));
    CHECK(lean_value(k, k->nil, projected) == no);
    HOLDS(LE_SUSPENDED, k->nil, projected, no, 0);
    LeanTerm low = constant(k, lean_name(k, "Box.mk"), LEAN_TUPLE(k, k->zero));
    LeanTerm forged = app(k, rec, field_of(k, "Box", 0, app2(k, low, nat, one)));
    CHECK(!lean_suspended_head(k, forged, true));
    CHECK(!lean_check(k, k->nil, forged, boolean));
    HOLDS(LE_SUSPENDED, k->nil, first_case, no, 0);
    FAILS(LE_SUSPENDED, k->nil, first_case, yes, 0);
    HOLDS(LE_SUSPENDED, k->nil, second_case, yes, 0);
    FAILS(LE_SUSPENDED, k->nil, second_case, no, 0);
    /* A projected major can make progress privately and still be a
     * variable. Only the outer beta belongs to the resulting term. */
    LeanTerm neutral = app2(k, at_one(k, "same"), nat, var(k, 0));
    LeanTerm open_pair = app2(k, at(k, "Pair.mk"), neutral, zero);
    LeanTerm body = app(k, rec, field_of(k, "Pair", 0, var(k, 0)));
    LeanTerm blocked = app(k, lam(k, at(k, "Pair"), body), open_pair);
    LeanTerm outer = extend(k, k->nil, nat);
    CHECK(lean_check(k, outer, blocked, boolean));
    uint64_t before_work = k->work;
    LeanTerm prefix = lean_suspended_head(k, blocked, true);
    CHECK(!prefix || prefix == lean_beta(k, blocked));
    CHECK(k->work > before_work + 1);
    CHECK(!prefix);
    CHECK(!lean_suspended_contraction(k, outer, blocked) && !k->status);
    CHECK(placed_computation(k, nat, fst, one, zero));
    CHECK(placed_computation(k, nat, snd, zero, one));
    CHECK(placed_computation(k, boolean, app(k, rec, fst), no, yes));
    CHECK(placed_computation(k, boolean, app(k, rec, snd), yes, no));
    CHECK(placed_computation(k, boolean, app(k, rec, literal(k, 3)), no, yes));
    CHECK(!lean_check(k, k->nil, field_of(k,"At", 0, record), nat));
    CHECK(!lean_check(k, k->nil, field_of(k,"Pair", 2, record), nat));
    CHECK(!lean_check(k, k->nil, app(k, rec, yes), boolean));
    CHECK(!k->status);
    return true;
}

/* The distant lookup crosses the binder. An observation in the other
 * argument also reads a local definition without a lookup edge. Both
 * facts must survive the same deep-list merge, discharge and symmetry. */
static bool observation_support(LeanKernel *k) {
    bool document = k->document, grouped = k->group_products, retained = k->retain_history;
    bool support_only = k->support_only;
    k->document = k->group_products = k->retain_history = true;
    LeanTerm nil = k->nil, nat = at(k, "Nat"), zero = at(k, "Nat.zero");
    LeanTerm one = app(k, at(k, "Nat.succ"), zero), plus = at(k, "Nat.add");
    LeanTerm old = define_local(k, nil, nat, zero), unused = old;
    for (unsigned j = 0; j < 65; ++j) {
        old = extend(k, old, nat);
        unused = extend(k, unused, j == 38 ? k->prop : nat);
    }
    LeanTerm g = define_local(k, old, nat, zero), other = define_local(k, old, nat, one);
    LeanTerm same = define_local(k, unused, nat, zero), inner = extend(k, g, nat);
    LeanTerm far = var(k, 67), near = var(k, 1);
    LeanTerm a = app2(k, plus, far, app2(k, plus, near, zero));
    LeanTerm b = app2(k, plus, zero, literal(k, 0));
    LeanTerm left = lam(k, nat, a), right = lam(k, nat, b);
    LeanDecl probe = {.kind=LD_DEF, .name=lean_name(k, "supportProbe"), .params=nil,
                      .type=nat, .value=zero};
    for (unsigned mode = 0; mode < 2; ++mode) {
        lean_begin(k, nil);
        k->support_only = mode;
        lean_start_value(k, &probe);
        CHECK(k->graph.support_only == !!mode);
        LeanProof lookup = lean_mk_lookup(k, inner, far);
        LeanProof part = lean_mk_app_eq(k, inner, first(k,a), first(k,b),
                                       lean_refl(k, inner, plus), lookup);
        CHECK(lookup && part);
        LeanStep allowed = STEP(LE_CONTEXT, extend(k, other, nat), first(k, a), first(k, b), part);
        CHECK(lean_validate(k, &allowed) && lean_issue(k, allowed));
        LeanProof seen = lean_observation(k, inner, second(k,a), second(k,b));
        LeanProof child = lean_mk_app_eq(k, inner, a, b, part, seen);
        LeanComparedEdge edges[] = {{a,b,seen,false}, {first(k,a),first(k,b),lookup,false}};
        LeanProof composed = lean_mk_spine_eq(k, inner, lean_spine_scope(k), 0, edges, 2);
        if (mode) {
            CHECK(child && composed && lean_step(k, child)->directions == lean_step(k, composed)->directions);
            child = composed;
        } else CHECK(!composed);
        LeanProof eq = lean_mk_binder_eq(k, LE_LAM, g, left, right, lean_refl(k,g,nat), child);
        CHECK(seen && child && eq);
        allowed = STEP(LE_CONTEXT, same, left, right, eq);
        CHECK(lean_validate(k, &allowed) && lean_issue(k, allowed));
        LeanStep denied = STEP(LE_CONTEXT, other, left, right, eq);
        CHECK(!lean_validate(k, &denied));
        LeanStep reverse = STEP(LE_CONTEXT, other, right, left, lean_symm(k,eq));
        CHECK(!lean_validate(k, &reverse));
        if (!mode) CHECK(listed(k, NULL) && !listed(k, &denied) && !listed(k, &reverse));
    }
    /* F : Nat → Type, y : Nat := zero, x : F (y + zero). Checking x
     * at F 0 uses an observation even though every explicit local read
     * fits in the mask. Only ordinary checking may repeat that demand. */
    lean_start_value(k, &probe);
    LeanTerm family = extend(k, nil, pi(k, nat, sort(k, succ(k, k->zero))));
    LeanTerm x = var(k, 0), f = var(k, 2);
    LeanTerm tx = app(k, near, app2(k, plus, x, zero));
    LeanTerm ctx = extend(k, define_local(k, family, nat, zero), tx);
    LeanTerm wrong = extend(k, define_local(k, family, nat, one), tx);
    LeanTerm target = app(k, f, literal(k, 0));
    LeanTerm fn = lam(k, target, x), call = app(k, fn, x);
    LeanProof var_ok = lean_infer(k, ctx, x), fn_ok = lean_infer(k, ctx, fn);
    LeanTerm from = result(k, var_ok);
    CHECK(fn_ok && var_ok && first(k, from) == f);
    LeanProof seen = lean_observation(k, ctx, second(k, from), second(k, target));
    LeanProof change = lean_mk_app_eq(k, ctx, from, target, lean_refl(k, ctx, f), seen);
    LeanProof cast = lean_mk_conv(k, var_ok, change, 0);
    CHECK(seen && change && cast);
    LeanProof source = lean_application(k, ctx, call, target, (LeanProof[]){fn_ok, cast}, 2);
    CHECK(source && lean_remember_typing(k, ctx, call, source));
    for (unsigned j = 1; j <= 160; ++j) CHECK(lift(k, call, j));
    tc_binder_forget_recycled(k->binder);
    LeanTerm moved = lift(k, call, 1), deeper = extend(k, ctx, nat);
    uint32_t shift = 0;
    CHECK(tc_binder_shift_origin(k->binder, k->terms, moved, &shift) == call && shift == 1);
    CHECK(!lean_reuse_typing(k, deeper, moved));
    LeanProof ordinary = lean_infer(k, deeper, moved);
    CHECK(lean_justify(k, ordinary, deeper, moved, lift(k, target, 1)));
    CHECK(lean_step(k, ordinary)->why == LT_APP);
    CHECK(!lean_infer(k, extend(k, wrong, nat), moved));
    k->document = document;
    k->group_products = grouped;
    k->retain_history = retained;
    k->support_only = support_only;
    lean_begin(k, nil);
    return !k->status;
}

/* Two uses of one dependent application may have different local
 * meanings. A later consumer must see the exact instantiated type and
 * the complete dependence on the surrounding context. */
static bool application_consumers(LeanKernel *k) {
    bool document = k->document, grouped = k->group_products, retained = k->retain_history;
    bool support_only = k->support_only;
    k->document = k->group_products = k->retain_history = true;
    LeanTerm nil = k->nil, nat = at(k, "Nat"), x = var(k, 0), y = var(k, 1);
    LeanTerm g = extend(k, extend(k, nil, nat), nat);
    LeanTerm changed = extend(k, extend(k, nil, nat), at(k, "Bool"));
    LeanTerm eq = app(k, at_one(k, "Eq"), nat);
    LeanTerm proof = app2(k, at_one(k, "Eq.refl"), nat, x);
    LeanTerm family = app2(k, eq, x, x), other = app2(k, eq, y, y);
    LeanTerm fn = lam(k, nat, lam(k, family, x));
    LeanTerm good = app2(k, fn, x, proof), bad = app2(k, fn, y, proof);
    LeanTerm twice = lam(k, nat, lam(k, family, lam(k, other, y)));
    LeanTerm two = app3(k, twice, x, proof, proof);
    LeanDecl probe = {.kind=LD_DEF, .name=lean_name(k, "useProbe"), .params=nil,
                      .type=nat, .value=at(k, "Nat.zero")};
    for (unsigned mode = 0; mode < 2; ++mode) {
        k->support_only = mode;
        lean_begin(k, nil);
        lean_start_value(k, &probe);
        CHECK(lean_check(k, g, good, family));
        LeanProof used = lean_infer(k, g, proof);
        CHECK(lean_justify(k, used, g, proof, family));
        CHECK(!lean_justify(k, used, g, proof, other));
        CHECK(lean_check(k, g, two, family));
        CHECK(!lean_infer(k, changed, proof));
        CHECK(!lean_check(k, g, bad, other) && !k->status);
        lean_begin(k, nil);
        lean_start_value(k, &probe);
        CHECK(!lean_check(k, g, bad, other) && !k->status);
        CHECK(lean_check(k, g, good, family));
        CHECK(lean_check(k, g, two, family));
    }
    k->document = document;
    k->group_products = grouped;
    k->retain_history = retained;
    k->support_only = support_only;
    lean_begin(k, nil);
    return !k->status;
}

static bool retained_prefix(const LeanKernel *k, LeanTerm body, unsigned count) {
    for (unsigned i = 0; i < LEAN_HEAD_PLANS; ++i) {
        const LeanHeadPlan *p = k->graph.history->plans+i;
        if (p->stamp == k->graph.stamp && p->body == body)
            return p->captures == count;
    }
    return false;
}

static LeanProof different_argument(LeanKernel *k, LeanTerm g, LeanTerm arg, LeanTerm type) {
    (void)arg;
    (void)type;
    return lean_infer(k, g, at(k, "Nat.zero"));
}

/* Run the same instantiated body with different current arguments.
 * The saved syntax must never retain an argument or a previous scope. */
static bool forwarding_steps(LeanKernel *k) {
    bool document = k->document, grouped = k->group_products, retained = k->retain_history;
    size_t before = k->count, checked = k->checked;
    LeanTerm nil = k->nil, nat = at(k,"Nat"), zero = at(k,"Nat.zero"), succ = at(k,"Nat.succ");
    LeanTerm pair = at(k,"Pair"), mk = at(k,"Pair.mk");
    LeanTerm x = var(k, 0), y = var(k, 1), one = app(k, succ, zero);
    LeanTerm signature = pi(k, nat, pi(k, nat, pair));
    LeanTerm twice = lam(k, nat, lam(k, nat, app2(k, mk, y, y)));
    LeanTerm image = app(k, succ, x);
    LeanTerm local = lam(k, nat, lam(k, nat, app2(k, mk, image, image)));
    LeanTerm both = lam(k, nat, lam(k, nat, app2(k, mk, image, app(k, succ, y))));
    LeanTerm pick = lam(k, pair, field_of(k,"Pair", 1, x));
    CHECK(add_checked(k,"twice", nil, signature, twice, LD_DEF));
    CHECK(add_checked(k,"localPair", nil, signature, local, LD_DEF));
    CHECK(add_checked(k,"bothSlots", nil, signature, both, LD_DEF));
    CHECK(add_checked(k,"pick", nil, pi(k, pair, nat), pick, LD_DEF));
    k->document = k->group_products = k->retain_history = true;
    LeanDecl probe = {.kind=LD_DEF, .name=lean_name(k,"probe"), .params=nil,
                      .type=nat, .value=zero};
    lean_start_value(k, &probe);
    CHECK(k->graph.history && k->graph.history->active);
    LeanTerm g = extend(k, nil, nat);
    /* A callback that supplies a different natural number has the
     * correct type but still cannot justify this application. */
    LeanTerm fn = at(k, "twice"), sample = app2(k, fn, one, zero);
    CHECK(!lean_build_application(k, nil, sample, 0, lean_check, NULL));
    CHECK(!lean_build_application(k, nil, sample, LEAN_SPINE+1, lean_check, NULL));
    CHECK(!lean_build_application(k, nil, LEAN_NODE(k,L_APP,fn,one,zero), 2, lean_check, NULL));
    CHECK(!lean_build_application(k, nil, sample, 2, different_argument, NULL));
    LeanProof grouped_sample = lean_build_application(k, nil, sample, 2, lean_check, NULL);
    CHECK(grouped_sample && lean_justify(k, grouped_sample, nil, sample, pair));
    CHECK(lean_validate(k, lean_step(k, grouped_sample)));
    for (unsigned i = 0; i < 2; ++i) {
        LeanTerm a = i ? x : zero, b = i ? zero : x;
        LeanTerm left = app2(k, at(k,"twice"), a, b);
        LeanTerm right = app2(k, at(k,"localPair"), a, b);
        LeanTerm mixed = app2(k, at(k,"bothSlots"), a, b);
        LeanTerm target = app2(k, mk, a, a);
        LeanTerm nested = app(k, succ, b);
        CHECK(lean_check(k, g, left, pair) && lean_check(k, g, right, pair) && lean_check(k, g, mixed, pair));
        CHECK(lean_suspended_head(k, left, true) == target);
        CHECK(retained_prefix(k, twice, 0));
        CHECK(lean_suspended_head(k, right, true) == app2(k, mk, nested, nested));
        CHECK(retained_prefix(k, local, 1));
        LeanTerm selected_pair = app2(k, mk, nested, app(k, succ, a));
        CHECK(lean_suspended_head(k, mixed, true) == selected_pair);
        CHECK(retained_prefix(k, both, 2));
        HOLDS(LE_SUSPENDED, g, mixed, selected_pair, 0);
        FAILS(LE_SUSPENDED, g, mixed, app2(k, mk, nested, nested), 0);
        HOLDS(LE_SUSPENDED, g, left, target, 0);
        FAILS(LE_SUSPENDED, g, left, app2(k, mk, b, b), 0);
        HOLDS(LE_SUSPENDED, g, right, app2(k, mk, nested, nested), 0);
        FAILS(LE_SUSPENDED, g, right, app2(k, mk, one, image), 0);
        LeanTerm selected = app(k, at(k,"pick"), left);
        LeanProof path = lean_suspended_contraction(k, g, selected);
        CHECK(path && result(k, path) == a && lean_validate(k, lean_step(k, path)));
        FAILS(LE_SUSPENDED, g, selected, b, 0);
    }
    /* An open motive can use a closed, previously demanded field.
     * Its witness is in the empty context, just as in demand_head. */
    LeanTerm closed_pair = app2(k, mk, zero, one);
    LeanTerm major = field_of(k, "Pair", 0, closed_pair);
    LeanTerm eliminator = app3(k, at_one(k, "Nat.rec"), lam(k, nat, nat), x,
                               lam(k, nat, lam(k, nat, x)));
    LeanTerm open_case = app(k, eliminator, major);
    LeanProof warm = lean_whnf(k, g, major);
    CHECK(warm && lean_step(k, warm)->context == nil && result(k, warm) == zero);
    LeanTerm force = 0;
    LeanProof consumed = lean_head_step(k, g, open_case, true, &force);
    CHECK(consumed && !force && result(k, consumed) == x);
    const LeanStep *step = lean_step(k, consumed);
    CHECK(step->why == LE_IOTA && step->premise[0] == warm && lean_validate(k, step));
    /* Two ordinary head steps expose a list. A further contraction
     * is needed in its first field. The whole parameter vector and
     * the unchanged tail are part of the proof. */
    LeanTerm lv = LEAN_TUPLE(k, k->zero);
    LeanTerm cons = constant(k, lean_name(k,"List.cons"), lv);
    LeanTerm empty = app(k, constant(k, lean_name(k,"List.nil"), lv), nat);
    LeanTerm same = at_one(k,"same"), identity = app2(k, same, nat, y);
    LeanTerm call = app2(k, lam(k, nat, lam(k, nat, app3(k, cons, nat, identity, empty))), one, zero);
    LeanTerm result_list = app3(k, cons, nat, one, empty);
    LeanTerm list_type = app(k, constant(k, lean_name(k,"List"), lv), nat);
    CHECK(lean_check(k, nil, call, list_type) && lean_check(k, nil, result_list, list_type));
    CHECK(lean_suspended_head(k, call, true) != result_list);
    LeanProof composed = lean_compare(k, nil, call, result_list);
    CHECK(composed && result(k, composed) == result_list);
    CHECK(lean_validate(k, lean_step(k, composed)));
    FAILS(LE_SUSPENDED, nil, call, result_list, 0);
    FAILS(LE_SUSPENDED, nil, result_list, call, 0);
    LeanTerm changed[] = {
        app3(k, cons, at(k,"Bool"), one, empty),
        app3(k, cons, nat, zero, empty),
        app3(k, cons, nat, one, result_list),
        app3(k, at_one(k,"List.cons"), nat, one, empty),
        app2(k, cons, nat, one),
        app(k, result_list, zero)
    };
    for (unsigned i = 0; i < sizeof changed/sizeof *changed; ++i) {
        CHECK(!lean_compare(k, nil, call, changed[i]));
        FAILS(LE_SUSPENDED, nil, call, changed[i], 0);
    }
    uint32_t stamp = k->graph.stamp;
    lean_restore(k, before, k->quot_seen);
    k->checked = checked;
    CHECK(k->graph.stamp != stamp);
    /* Reinstall the spelling with the other projection. */
    LeanTerm other = lam(k, pair, field_of(k,"Pair", 0, x));
    CHECK(add_checked(k,"pick", nil, pi(k, pair, nat), other, LD_DEF));
    lean_start_value(k, &probe);
    LeanTerm selected = app(k, at(k,"pick"), app2(k, mk, one, zero));
    CHECK(lean_suspended_head(k, selected, true) == one);
    HOLDS(LE_SUSPENDED, nil, selected, one, 0);
    FAILS(LE_SUSPENDED, nil, selected, zero, 0);
    lean_restore(k, before, k->quot_seen);
    k->checked = checked;
    k->document = document;
    k->group_products = grouped;
    k->retain_history = retained;
    return !k->status;
}

/* Read the declarations in one document, or in one document each. Then the
 * store is emptied after each of them of all that nobody needs. */
static bool step_controls(int documents, char **paths) {
    CettaLeanCliOpts opts = {.max_steps=UINT64_MAX, .profile=CETTA_LEAN_PROFILE_OPEN};
    LeanHistory h;
    CHECK(lean_history_open(&h, &opts));
    for (int j = 0; j < documents; ++j) {
        FILE *f = fopen(paths[j], "rb");
        CHECK(f);
        h.collect_at = 1;
        LeanVerdict v = lean_history_read(&h, f, &opts);
        CHECK(!fclose(f) && v == LEAN_ACCEPT && h.collect_at > 1);
    }
    LeanKernel *k = &h.kernel;
    bool (*const groups[])(LeanKernel *) = {typing_steps, conversion_steps, record_steps, computation_steps,
                                            suspension_steps, forwarding_steps, placed_steps,
                                            observation_support, application_consumers};
    for (size_t j = 0; j < sizeof groups / sizeof *groups; ++j) {
        lean_begin(k, k->nil);
        CHECK(groups[j](k) && !k->status);
    }
    CHECK(stored_projections(&h));
    lean_history_close(&h);
    return true;
}

int main(int argc, char **argv) {
    if (!shifted_typing_controls()) return 1;
    bool ok = output_budget() && lambda_domain_controls() && supplied_domain_controls() &&
              grouped_congruence_controls() && read_bound_controls(false) &&
              read_bound_controls(true) && place_controls() &&
              support_controls(false) && support_controls(true) && kernel_controls();
    CettaNameDomain names;
    if (!ok || !cetta_name_domain_try_init(&names)) return 1;
    CettaNameContext current = cetta_name_domain_context(&names), saved = cetta_name_context_current();
    cetta_name_context_install(&current);
    ok = interleaved_parameters() && check_positive_history() && history_controls();
    /* --instances HISTORICAL INTERMEDIATE DECLARED for numeric observation,
     * --steps FILE... for the declarations that single steps refer to, and
     * then --exports FILE... */
    int i = 1, n = argc;
    while (i < argc && (!strcmp(argv[i], "--exchange") || !strcmp(argv[i], "--observed"))) {
        ok = ok && argc - i >= 4 && exchange_controls(argv+i+1, !strcmp(argv[i], "--observed"));
        i += 4;
    }
    if (i < argc && !strcmp(argv[i], "--instances")) {
        if (argc - i < 4) ok = false;
        for (int j = 0; ok && j < 3; ++j) ok = observation_instances(argv[i+1+j], j == 0);
        i += 4;
    }
    if (i < argc && !strcmp(argv[i], "--steps")) {
        for (n = ++i; n < argc && strcmp(argv[n], "--exports"); ++n) {}
        ok = ok && step_controls(1, argv+i) && step_controls(n-i-1, argv+i+1);
        i = n;
    }
    if (i < argc && !strcmp(argv[i], "--exports"))
        while (ok && ++i < argc) ok = export_controls(argv[i]);
    cetta_name_context_install(&saved);
    cetta_name_domain_free(&names);
    if (!ok) return 1;
    puts("PASS: universe comparisons, capture, replay, formation, recycling and prefix dependencies");
    return 0;
}
