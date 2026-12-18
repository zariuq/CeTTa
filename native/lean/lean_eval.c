/* A proof-producing evaluator. Inference synthesizes a type. Checking
 * fits that type to an expected one, exposing only a demanded head.
 * The evaluator can choose how to find a conversion. lean_issue checks
 * the resulting evidence before a parent can use it. */
#include "lean_operations.h"

#define PROVE(why,g,a,b,...) lean_issue(k,(LeanStep){why,0,g,a,b,{__VA_ARGS__}})

static LeanProof formation(LeanKernel *, LeanTerm, LeanTerm);

LeanProof lean_cast(LeanKernel *k, LeanProof p, LeanProof eq) {
    if (!p || !eq) return 0;
    LeanStep h = *lean_step(k, p);
    LeanTerm type = result(k, eq);
    if (h.b == type) return p;
    if (lean_step(k, eq)->directions & LE_FORWARD)
        return PROVE(LT_CONV, h.context, h.a, type, p, eq);
    LeanProof formed = formation(k, h.context, type);
    return formed ? PROVE(LT_CONV, h.context, h.a, type, p, eq, formed) : 0;
}

LeanProof lean_check(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm expected) {
    if (k->program.terms) return lean_derive(k, LP_CHECK, g, a, expected);
    LeanProof p = lean_infer(k, g, a);
    if (!p || !expected) return 0;
    LeanTerm type = result(k, p);
    if (type == expected) return p;
    return lean_cast(k, p, lean_compare(k, g, type, expected));
}

/* L_NONE means expose the head without demanding a particular form. */
LeanProof lean_expose(LeanKernel *k, LeanProof p, LeanTag want) {
    if (!p) return 0;
    LeanStep h = *lean_step(k, p);
    if (k->program.terms) {
        LeanQuestion q = want == L_SORT ? LP_AS_SORT : want == L_PI ? LP_AS_PI : LP_EXPOSE;
        LeanProof out = lean_procedure(k, q, h.context, h.a, 0, p, 0);
        return out && (want == L_NONE || tag(k, result(k, out)) == want) ? out : 0;
    }
    if (want != L_NONE && tag(k, h.b) == want) return p;
    LeanProof eq = lean_whnf(k, h.context, h.b);
    if (!eq || (want != L_NONE && tag(k, result(k, eq)) != want)) return 0;
    return lean_cast(k, p, eq);
}

static LeanProof formation(LeanKernel *k, LeanTerm g, LeanTerm a) {
    return lean_expose(k, lean_infer(k, g, a), L_SORT);
}

/* A visible telescope can supply several domains before the remaining
 * type is needed. Open each domain in the preceding arguments and the
 * result in all of them. Stop at a shared prefix or a change of scope. */
static LeanProof infer_application(LeanKernel *k, LeanTerm g, LeanTerm a) {
    LeanTerm spine[LEAN_ARGUMENTS], head = a;
    unsigned n = 0;
    do {
        spine[n++] = head;
        head = first(k, head);
    } while (n < LEAN_ARGUMENTS && tag(k, head) == L_APP &&
             !tc_memo_get(&k->graph.inferred, lean_key(g, head)) &&
             (g == k->nil || tc_locally_closed(k->terms, head) != TC_DECIDED_ADMITTED));

    LeanProof p = lean_infer(k, g, head);
    while (n && p) {
        LeanProof f = lean_expose(k, p, L_PI);
        if (!f) return 0;
        LeanTerm type = result(k, f), args[LEAN_ARGUMENTS];
        LeanStep step = {LT_APP,0,g,0,0,{f}};
        unsigned count = 0;
        do {
            LeanTerm expected = lean_term(k, tc_binder_instantiate(k->binder, domain(k, type), args, count));
            LeanTerm term = spine[--n], arg = second(k, term);
            if (!expected) return 0;
            LeanProof q = lean_check(k, g, arg, expected);
            if (!q) {
                /* The diagnostic walk needs the type of the prefix
                 * immediately preceding the failed argument. */
                if (!k->status && count) lean_infer(k, g, first(k, term));
                return 0;
            }
            args[count++] = arg;
            step.a = term;
            step.premise[count] = q;
            type = body_of(k, type);
        } while (n && tag(k, type) == L_PI);
        step.b = lean_term(k, tc_binder_instantiate(k->binder, type, args, count));
        if (!step.b) return 0;
        p = lean_issue(k, step);
        if (n && p && !lean_remember_typing(k, g, step.a, p)) return 0;
    }
    return p;
}

static LeanProof infer_projection(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof p, LeanProof q) {
    LeanTerm obj = third(k, a);
    if (!p || !q) return 0;
    LeanTerm type = result(k, p);
    LeanProof r = 0, prior = 0;
    bool proof = !lean_level_positive(k, first(k, result(k, q)));
    uint32_t dep = UINT32_MAX;
    LeanTerm field = lean_field_type(k, obj, type, first(k, a), index_of(k, second(k, a)),
                                     proof ? &dep : NULL);
    if (!field) return 0;
    if (proof) {
        if (dep != UINT32_MAX) {
            prior = lean_infer(k, g, projection(k, first(k, a), dep, obj));
            if (!prior) return 0;
        }
        r = lean_check(k, g, field, k->prop);
        if (!r) return 0;
    }
    return PROVE(LT_PROJ, g, a, field, p, q, r, prior);
}

const LeanDecl *lean_reference(LeanKernel *k, LeanTerm name) {
    const LeanDecl *d = lean_find(k, name);
    if (!d)
        for (unsigned i = 0; i < 4; ++i)
            if (name == k->quot[i]) lean_fail(k, LEAN_REFUSE, "missing Quot declaration");
    return d;
}

static LeanProof synthesize(LeanKernel *k, LeanTerm g, LeanTerm a) {
    LeanTerm x = first(k, a), y = second(k, a);
    switch (tag(k, a)) {
    case L_VAR: {
        LeanTerm type = lean_lookup(k, g, index_of(k, x), false);
        return type ? PROVE(LT_VAR, g, a, type, 0) : 0;
    }
    case L_SORT: return PROVE(LT_SORT, g, a, sort(k, succ(k, x)), 0);
    case L_CONST: {
        const LeanDecl *d = lean_reference(k, x);
        LeanTerm type = d ? lean_instantiate(k, d->type, d->params, y) : 0;
        return type ? PROVE(LT_CONST, g, a, type, 0) : 0;
    }
    case L_APP:
        return infer_application(k, g, a);
    case L_PI: case L_LAM: {
        LeanProof dom = formation(k, g, x);
        if (!dom) return 0;
        LeanProof body = lean_infer(k, extend(k, g, x), body_of(k, a));
        if (!body) return 0;
        if (tag(k, a) == L_LAM)
            return PROVE(LT_LAM, g, a, pi(k, x, result(k, body)), dom, body);
        body = lean_expose(k, body, L_SORT);
        if (!body) return 0;
        LeanTerm level = lean_product_level(k, first(k, result(k, dom)), first(k, result(k, body)));
        return PROVE(LT_PI, g, a, sort(k, level), dom, body);
    }
    case L_LET: {
        LeanProof dom = formation(k, g, x);
        if (!dom) return 0;
        LeanProof value = lean_check(k, g, y, x);
        if (!value) return 0;
        LeanProof body = lean_infer(k, define_local(k, g, x, y), body_of(k, a));
        if (!body) return 0;
        LeanTerm type = lean_term(k, tc_binder_substitute(k->binder, result(k, body), y));
        return PROVE(LT_LET, g, a, type, dom, value, body);
    }
    case L_PROJ: {
        LeanProof p = lean_expose(k, lean_infer(k, g, third(k, a)), L_NONE);
        return p ? infer_projection(k, g, a, p, formation(k, g, result(k, p))) : 0;
    }
    case L_NAT: case L_STRING: {
        LeanTerm type = lean_literal_type(k, a);
        return type ? PROVE(LT_LITERAL, g, a, type, 0) : 0;
    }
    default: return 0;
    }
}

LeanProof lean_infer(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!a || !lean_tick(k)) return 0;
    uint64_t key = lean_key(g, a);
    LeanProof p = tc_memo_get(&k->graph.inferred, key);
    if (p) return p;
    if (k->program.terms) return lean_synthesize(k, g, a);
    if (g != k->nil && tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED) {
        LeanProof root = lean_infer(k, k->nil, a);
        p = root ? PROVE(LT_WEAKEN, g, a, result(k, root), root) : 0;
    } else {
        if (g != k->nil) p = lean_reuse_typing(k, g, a);
        if (!p) p = synthesize(k, g, a);
    }
    if (p) lean_remember_typing(k, g, a, p);
    return p;
}

LeanProof lean_computation(LeanKernel *k, LeanJustification step,
                             LeanTerm g, LeanTerm a, LeanProof p, LeanProof q) {
    LeanTerm b = lean_reduct(k, step, g, a, p, q);
    return b && b != a ? PROVE(step, g, a, b, p, q) : 0;
}

LeanTerm lean_constructor(LeanKernel *k, LeanTerm ty, bool singleton) {
    uint32_t n;
    LeanTerm h = lean_spine(k, ty, &n);
    const LeanDecl *d = tag(k, h) == L_CONST ? lean_find(k, first(k, h)) : NULL;
    if (!d) return 0;
    if (!singleton) {
        if (d->kind != LD_FAMILY || d->recursive || d->indices || n != d->num_params ||
            width(k, d->ctors) != 1) return 0;
        return constant(k, part(k, d->ctors, 0), second(k, h));
    }
    if (d->kind != LD_REC || !d->singleton || d->rule_count != 1 || d->rules[0].fields) return 0;
    const LeanDecl *ctor = lean_find(k, d->rules[0].constructor);
    if (!ctor) return 0;
    LeanTerm actuals = second(k, h);
    uint32_t size = width(k, actuals), count = width(k, ctor->params);
    if (size < count) return 0;
    LeanTerm *ls = count ? malloc(count * sizeof(*ls)) : NULL;
    if (count && !ls) { lean_fail(k, LEAN_RESOURCE, "constructor parameters"); return 0; }
    for (uint32_t j = 0; j < count; ++j) ls[j] = part(k, actuals, size - count + j);
    LeanTerm out = constant(k, ctor->name, lean_vector(k, ls, count));
    free(ls);
    return out;
}

LeanProof lean_demand_head(LeanKernel *k, LeanTerm g, LeanTerm t, LeanTerm *force) {
    if (!force) return lean_whnf(k, g, t);
    LeanProof p = tc_memo_get(&k->graph.weak, lean_key(g, t));
    if (!p && !*force) *force = t;
    return p;
}

/* Reflexive transitive closure of a supplied function. Keep the
 * accumulated witness on the heap and share an already checked tail. */
LeanProof lean_head_closure(LeanKernel *k, LeanTerm g, LeanTerm x, TcTerm fn) {
    typedef struct { LeanTerm source, term; LeanProof prefix; } Request;
    LeanTerm need = 0;
    Request goal = {x,x,0}, *parents = NULL;
    size_t size = 0, cap = 0;
    LeanProof result_id = 0;
    while (!k->status) {
        need = 0;
        LeanProof p = fn ? lean_program_apply(k, g, x, goal.term, fn, &need) :
                           lean_head_step(k, g, goal.term, true, &need);
        if (k->status) break;
        if (need) {
            if (g != k->nil && tc_locally_closed(k->terms, need) == TC_DECIDED_ADMITTED) {
                if (!lean_whnf(k, g, need)) break;
                continue;
            }
            if (!lean_reserve(k, (void **)&parents, &cap, size+1, sizeof(*parents))) break;
            parents[size++] = goal;
            goal = (Request){need,need,0};
            continue;
        }
        if (p) {
            if (result(k, p) == goal.term) break;
            goal.prefix = goal.prefix ? lean_trans(k, goal.prefix, p) : p;
            if (!goal.prefix) break;
            goal.term = result(k, goal.prefix);
            LeanProof tail = tc_memo_get(&k->graph.weak, lean_key(g, goal.term));
            if (!tail) continue;
            goal.prefix = lean_trans(k, goal.prefix, tail);
        } else if (!goal.prefix) goal.prefix = lean_refl(k, g, goal.term);
        if (!goal.prefix) break;
        if (!size) { result_id = goal.prefix; break; }
        if (!lean_put(k, &k->graph.weak, lean_key(g, goal.source), goal.prefix)) break;
        goal = parents[--size];
    }
    free(parents);
    return result_id;
}

static uint32_t eliminator_arity(const LeanDecl *d) {
    if (!d) return 0;
    if (d->kind == LD_REC) return d->num_params + d->motives + d->minors + d->indices + 1;
    if (d->kind == LD_QUOT && d->ordinal == 2) return 6;
    if (d->kind == LD_QUOT && d->ordinal == 3) return 5;
    return 0;
}

bool lean_saturated(const LeanDecl *d, uint32_t n) {
    return n && n == eliminator_arity(d);
}

/* Numeric constructors are immediate. A string expands to an application
 * of ofList, which must itself be evaluated to expose the data fields. */
LeanProof lean_data_head(LeanKernel *k, LeanTerm g, LeanTerm term, LeanTerm *force) {
    LeanProof p = lean_demand_head(k, g, term, force);
    LeanTerm literal = result(k, p);
    if (!p || tag(k, literal) != L_STRING) return p;
    LeanProof q = k->program.terms ? lean_derive(k, LP_UNPACK, g, literal, 0) :
                                    lean_computation(k, LE_LITERAL, g, literal, 0, 0);
    if (!q) return 0;
    LeanProof head = lean_demand_head(k, g, result(k, q), force);
    return head ? lean_trans(k, p, lean_trans(k, q, head)) : 0;
}

/* A case split can use succ without forcing the predecessor. An
 * arithmetic operand can need the entire number. Keep the two demands
 * separate so a weak-head cache hit never forces a unary computation. */
LeanProof lean_operand(LeanKernel *k, LeanTerm g, LeanTerm t, LeanTerm *force) {
    LeanProof p = lean_demand_head(k, g, t, force);
    LeanTerm v = result(k, p);
    if (!p || tag(k, v) != L_APP || first(k, v) != mono(k, k->nat_succ)) return p;
    LeanTerm n = lean_observed_number(k, g, v);
    if (!n) return p;
    LeanProof value = lean_observation(k, g, v, n);
    return value ? lean_trans(k, p, value) : 0;
}

static LeanProof numeric_call(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm *force) {
    uint32_t n;
    LeanTerm h = lean_spine(k, a, &n);
    const LeanDecl *d = tag(k, h) == L_CONST ? lean_find(k, first(k, h)) : NULL;
    if (!d || !lean_natural_operation(k, d, n)) return 0;
    LeanProof y = n == 2 ? lean_operand(k, g, second(k, a), force) : 0;
    if (n == 2 && !y) return 0;
    LeanTerm right = result(k, y);
    if (n == 1 || (tag(k, right) == L_NAT && first(k, right) != small(k, 0)) ||
        (lean_zero_numeral(k, right) && lean_right_unit_zero(d->arithmetic))) {
        LeanProof x = lean_operand(k, g, lean_arg(k, a, n-1), force);
        if (!x) return 0;
        LeanProof p = lean_computation(k, LE_COMPUTE, g, a, x, y);
        if (p || k->status) return p;
    }
    return d->arithmetic == ADD ? lean_computation(k, LE_OFFSET, g, a, y, 0) : 0;
}

/* Reduce one redex on the spine and put back every pending argument.
 * Normalizing a partially applied field first would unfold the operation
 * before its actual arguments become visible, for example HPow.hPow. */
LeanProof lean_under_application(LeanKernel *k, LeanTerm g, LeanTerm a, bool unfold, LeanTerm *force) {
    uint32_t n;
    LeanTerm h = lean_spine(k, a, &n);
    if (tag(k, h) == L_LAM && n > 1) {
        if (k->program.terms) return lean_derive(k, LP_APPLIED_LAMBDA, g, a, 0);
        LeanTerm body = lean_beta(k, a);
        return body ? PROVE(LE_BETA, g, a, body, 0) : 0;
    }
    uint32_t arity = tag(k, h) == L_LAM ? 1 : 0;
    if (tag(k, h) == L_CONST) {
        arity = eliminator_arity(lean_find(k, first(k, h)));
        if (!arity) return 0;
    }
    if (n <= arity) return 0;
    uint32_t pending = n - arity;
    LeanTerm local[16], *spine = pending <= 16 ? local : malloc(pending * sizeof(*spine));
    if (!spine) { lean_fail(k, LEAN_RESOURCE, "application spine"); return 0; }
    for (uint32_t j = pending; j; --j) {
        spine[j-1] = a;
        a = first(k, a);
    }
    LeanProof p = lean_head_step(k, g, a, unfold, force);
    if (result(k, p) == a) p = 0;
    for (uint32_t j = 0; p && j < pending; ++j) {
        LeanTerm x = second(k, spine[j]);
        LeanProof q = lean_refl(k, g, x);
        p = q ? lean_issue(k, (LeanStep){LE_APP,0,g,spine[j],app(k,result(k,p),x),{p,q}}) : 0;
    }
    if (spine != local) free(spine);
    return p;
}

bool lean_can_unfold(LeanKernel *k, LeanTerm g, LeanTerm term, bool unfold, LeanTerm *force) {
    if (!unfold) return false;
    uint32_t n;
    LeanTerm h = lean_spine(k, term, &n);
    const LeanDecl *d = tag(k, h) == L_CONST ? lean_find(k, first(k, h)) : NULL;
    /* A neutral last argument cannot choose a branch, so keep the
     * potentially expensive first argument suspended. */
    if (d && d->arithmetic == BEQ && n == 2) {
        LeanProof p = lean_demand_head(k, g, second(k, term), force);
        if (!p || tag(k, result(k, p)) == L_VAR) return false;
    }
    /* A successor already exposes a constructor. Compact a literal
     * predecessor, but do not evaluate a suspended one to find a head. */
    if (d && d->name == k->nat_succ && d->kind == LD_CTOR && n == 1)
        return tag(k, second(k, term)) == L_NAT || second(k, term) == mono(k, k->nat_zero);
    return d && d->kind == LD_DEF;
}

static LeanProof recursor(LeanKernel *k, LeanTerm g, LeanTerm a,
                           const LeanDecl *d, uint32_t n, LeanTerm *force) {
    bool quot = d->kind == LD_QUOT;
    LeanTerm major = second(k, a);
    uint32_t count;
    LeanTerm head = lean_spine(k, major, &count);
    const LeanDecl *decl = tag(k, head) == L_CONST ? lean_find(k, first(k, head)) : NULL;
    LeanProof p = decl && decl->kind == LD_CTOR ? lean_refl(k, g, major) : lean_data_head(k, g, major, force);
    if (!p) return 0;
    LeanProof q = lean_computation(k, quot ? LE_QUOT : LE_IOTA, g, a, p, 0);
    if (q || quot) return q;
    if (d->singleton && d->rule_count == 1 && !d->rules[0].fields) {
        /* K is justified by proof irrelevance at this very instance.
         * A stuck index must agree with the constructor's index. */
        LeanTerm ctor = lean_constructor(k, a, true);
        if (!ctor) return 0;
        for (uint32_t j = n; j > n - d->num_params; --j) ctor = app(k, ctor, lean_arg(k, a, j-1));
        LeanProof eq = lean_proof_equality(k, g, major, ctor);
        return eq ? lean_computation(k, LE_IOTA, g, a, eq, 0) : 0;
    }
    const LeanDecl *family = lean_find(k, d->family);
    if (family && !family->recursive && !family->indices && width(k, family->ctors) == 1) {
        LeanProof ty = lean_expose(k, lean_infer(k, g, major), L_NONE);
        LeanProof eta = ty ? lean_computation(k, LE_STRUCT, g, major, ty, 0) : 0;
        if (eta) return lean_computation(k, LE_IOTA, g, a, eta, 0);
    }
    return 0;
}

LeanProof lean_head_step(LeanKernel *k, LeanTerm g, LeanTerm a, bool unfold, LeanTerm *force) {
    if (k->program.terms) return lean_program_head(k, g, a, unfold, force);
    if (!a || !lean_tick(k)) return 0;
    LeanTerm x = first(k, a), y = second(k, a);
    switch (tag(k, a)) {
    case L_VAR: {
        LeanTerm v = lean_lookup(k, g, index_of(k, x), true);
        return v ? PROVE(LE_LOOKUP, g, a, v, 0) : 0;
    }
    case L_LET:
        return PROVE(LE_ZETA, g, a, lean_open(k, a, y), 0);
    case L_CONST: {
        if (!unfold) return 0;
        const LeanDecl *d = lean_find(k, x);
        if (!d || d->kind != LD_DEF) return 0;
        LeanTerm rhs = lean_unfold(k, a);
        return rhs ? PROVE(LE_DELTA, g, a, rhs, 0) : 0;
    }
    case L_PROJ: {
        LeanTerm obj = third(k, a);
        LeanProof p = lean_data_head(k, g, obj, force);
        if (!p) return 0;
        LeanProof step = lean_computation(k, LE_FIELD, g, a, p, 0);
        if (step || result(k, p) == obj) return step;
        LeanTerm out = LEAN_NODE(k, L_PROJ, x, y, result(k, p));
        return PROVE(LE_PROJ, g, a, out, p);
    }
    case L_APP: {
        if (tag(k, x) == L_LAM)
            return PROVE(LE_BETA, g, a, lean_open(k, x, y), 0);
        uint32_t n;
        LeanTerm h = lean_spine(k, a, &n);
        if (tag(k, h) == L_CONST) {
            const LeanDecl *d = lean_find(k, first(k, h));
            if (lean_saturated(d, n)) return recursor(k, g, a, d, n, force);
            if (lean_can_unfold(k, g, a, unfold, force)) {
                LeanProof p = numeric_call(k, g, a, force);
                if (p || (force && *force)) return p;
                LeanTerm body = lean_unfold(k, a);
                return body ? PROVE(LE_DELTA, g, a, body, 0) : 0;
            }
        }
        return lean_under_application(k, g, a, unfold, force);
    }
    default: return 0;
    }
}

LeanProof lean_whnf(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!lean_tick(k)) return 0;
    uint64_t key = lean_key(g, a);
    LeanProof cached = tc_memo_get(&k->graph.weak, key);
    if (cached) return cached;
    LeanProof proof = 0;
    if (g != k->nil && tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED) {
        LeanProof p = lean_whnf(k, k->nil, a);
        if (!p) return 0;
        proof = result(k, p) == a ? lean_refl(k, g, a) : PROVE(LE_WEAKEN, g, a, result(k, p), p);
    } else {
        proof = k->program.terms ? lean_derive(k, LP_WHNF, g, a, 0) : lean_head_closure(k, g, a, 0);
    }
    if (proof) lean_put(k, &k->graph.weak, key, proof);
    return proof;
}

const LeanDecl *lean_root_decl(LeanKernel *k, LeanTerm a) {
    uint32_t n;
    LeanTerm h = lean_spine(k, a, &n);
    return tag(k, h) == L_CONST ? lean_find(k, first(k, h)) : NULL;
}

bool lean_data_family(LeanKernel *k, const LeanDecl *family) {
    if (!family || family->kind != LD_FAMILY) return false;
    LeanTerm type = family->type;
    while (tag(k, type) == L_PI) type = body_of(k, type);
    return tag(k, type) == L_SORT && lean_level_positive(k, first(k, type));
}

/* Stop comparing a constructor spine as soon as two rigid fields
 * visibly disagree. In a proof-valued family distinct constructors need
 * not be distinct proofs. */
static bool distinct_data(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (a == b) return false;
    const LeanDecl *x = lean_root_decl(k, a), *y = lean_root_decl(k, b);
    if (!x || !y || x->kind != LD_CTOR || y->kind != LD_CTOR ||
        x->family != y->family || x->name == y->name) return false;
    return lean_data_family(k, lean_find(k, x->family));
}

bool lean_clash(LeanKernel *k, LeanTerm a, LeanTerm b, LeanTerm *conflict) {
    const LeanDecl *d = lean_root_decl(k, a);
    if (!d || d->kind != LD_CTOR || lean_root_decl(k, b) != d) return false;
    while (tag(k, a) == L_APP && tag(k, b) == L_APP) {
        if (distinct_data(k, second(k, a), second(k, b))) {
            if (conflict) *conflict = LEAN_TUPLE(k, second(k, a), second(k, b));
            return true;
        }
        a = first(k, a);
        b = first(k, b);
    }
    return false;
}

static bool argument_of(LeanKernel *k, LeanTerm arg, LeanTerm t) {
    while (tag(k, t) == L_APP) {
        if (second(k, t) == arg) return true;
        t = first(k, t);
    }
    return false;
}

bool lean_preferred(LeanKernel *k, const LeanDecl *f, LeanTerm a, const LeanDecl *h, LeanTerm b) {
    if (!f || f->kind != LD_DEF) return false;
    if (!h || h->kind != LD_DEF || argument_of(k, b, a)) return true;
    if (argument_of(k, a, b)) return false;
    if (!!f->arithmetic != !!h->arithmetic) return !f->arithmetic;
    if (tag(k, a) != tag(k, b)) return tag(k, a) == L_APP;
    return f->height >= h->height;
}

/* A primitive equality on variables is already neutral. An opposing
 * Boolean elimination could expose that same equality if a branch
 * were selected. First ask for the discriminant by need, to avoid
 * materializing both sides of a long, open fold. */
bool lean_blocked_case(LeanKernel *k, LeanTerm g, const LeanDecl *f, LeanTerm a,
                         const LeanDecl *h, LeanTerm b) {
    if (!f || f->arithmetic != BEQ || !h || h->kind != LD_REC || h->family != k->boolean ||
        tag(k, a) != L_APP || tag(k, second(k, a)) != L_VAR ||
        lean_lookup(k, g, index_of(k, first(k, second(k, a))), true)) return false;
    uint32_t n;
    lean_spine(k, b, &n);
    if (!lean_saturated(h, n)) return false;
    return !lean_decides_bool(k, g, second(k, b));
}

LeanProof lean_compare(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm b) {
    if (!a || !b || !lean_tick(k)) return 0;
    if (a == b) return lean_refl(k, g, a);
    LeanTerm pair = LEAN_TUPLE(k, a, b);
    uint64_t key = lean_key(g, pair);
    LeanProof found = tc_memo_get(&k->graph.compared, key);
    if (found) return found;
    if (k->graph.blocked.used && tc_memo_get(&k->graph.blocked, key)) return 0;
    LeanTerm residual = pair;
    LeanProof eq;
    if (g != k->nil && tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED &&
        tc_locally_closed(k->terms, b) == TC_DECIDED_ADMITTED) {
        LeanProof root = lean_compare(k, k->nil, a, b);
        eq = root ? PROVE(LE_WEAKEN, g, a, b, root) : 0;
        if (!root) residual = tc_memo_get(&k->graph.blocked, lean_key(k->nil, pair));
    } else {
        eq = g == k->nil ? 0 : lean_reuse_conversion(k, g, a, b);
        if (!eq) {
            eq = lean_conversion(k, g, a, b, &residual);
            if (eq && g != k->nil) lean_put(k, &k->graph.reusable, lean_key(a, b), eq);
        }
    }
    if (!k->status) {
        if (eq) lean_put(k, &k->graph.compared, key, eq);
        else lean_put(k, &k->graph.blocked, key, residual);
    }
    return eq;
}
