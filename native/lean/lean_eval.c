/* A proof-producing evaluator. Inference synthesizes a type. Checking
 * fits that type to an expected one, exposing only a demanded head.
 * The evaluator can choose how to find a conversion. lean_issue checks
 * the resulting evidence before a parent can use it. */
#include "lean_operations.h"
#include "native/mam/cetta_mam_context_strengthen.h"

#define PROVE(why,g,a,b,...) lean_issue(k,(LeanStep){why,0,g,a,b,{__VA_ARGS__}})

static LeanProof formation(LeanKernel *, LeanTerm, LeanTerm);

LeanProof lean_cast(LeanKernel *k, LeanProof p, LeanProof eq) {
    if (!p || !eq) return 0;
    LeanStep h = *lean_step(k, p);
    const LeanStep *sq = lean_step(k, eq);
    LeanTerm type = sq->b;
    if (h.b == type) return p;
    if (sq->directions & LE_FORWARD)
        return lean_mk_conv(k, p, eq, 0);
    LeanTerm ctx = h.context != k->nil ? h.context : sq->context;
    LeanProof formed = formation(k, ctx, type);
    return formed ? lean_mk_conv(k, p, eq, formed) : 0;
}

static LeanProof check_lambda(LeanKernel *, LeanTerm, LeanTerm, LeanTerm, const LeanFilling *, unsigned);
static LeanProof infer_fresh(LeanKernel *, LeanTerm, LeanTerm, bool);

LeanProof lean_check(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm expected) {
    return lean_check_domain(k, g, a, expected, NULL, 0);
}

LeanProof lean_check_domain(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm expected,
                            const LeanFilling *filling, unsigned depth) {
    LeanTypingLookup lookup = filling && !depth ? lean_filling_lookup(filling) : (LeanTypingLookup){0};
    if (tag(k, a) == L_LAM && tag(k, expected) == L_PI &&
        domain(k, a) == domain(k, expected) && k->graph.history &&
        k->graph.history->active && !k->expanding && !k->graph.replay) {
        LeanProof exact = check_lambda(k, g, a, expected, filling, depth);
        if (exact || k->status) return exact;
        /* Checking the lambda may have added a typing to this graph. */
        lookup.context = 0;
    }
    LeanProof p;
    if (lookup.context) {
        if (!a || !lean_tick(k)) return 0;
        p = lookup.answer ? lookup.answer : infer_fresh(k, lookup.context, a, lean_fuse_closed_weaken(k));
    } else p = lean_infer(k, g, a);
    if (!p || !expected) return 0;
    LeanTerm type = result(k, p);
    if (type == expected) return p;
    LeanProof eq = lean_compare(k, g, type, expected);
    if (filling && eq && !(lean_step(k, eq)->directions & LE_FORWARD)) {
        LeanProof cast = lean_filled_cast(k, g, p, eq, filling, depth);
        if (cast || k->status) return cast;
    }
    return lean_cast(k, p, eq);
}

/* L_NONE means expose the head without demanding a particular form. */
LeanProof lean_expose(LeanKernel *k, LeanProof p, LeanTag want) {
    if (!p) return 0;
    LeanStep h = *lean_step(k, p);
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
static void infer_app_fail(LeanKernel *k, LeanTerm g, LeanTerm term, unsigned count) {
    if (!k->status && count) lean_infer(k, g, first(k, term));
}

static LeanProof infer_application(LeanKernel *k, LeanTerm g, LeanTerm a) {
    /* Explicit work, receipts and explanations keep
     * the original proof boundaries. Every group uses the same rule. */
    unsigned limit = !k->group_products ? LEAN_ARGUMENTS :
        k->retain_history && !k->trace ? LEAN_SPINE : LEAN_OBSERVED_SPINE;
    return lean_build_application(k, g, a, limit, lean_check, infer_app_fail);
}

static LeanProof infer_projection(LeanKernel *k, LeanTerm g, LeanTerm a, LeanProof p, LeanProof q) {
    LeanTerm obj = third(k, a);
    if (!p || !q) return 0;
    LeanTerm type = result(k, p);
    LeanProof r = 0, prior = 0;
    bool proof = lean_gives_proofs_only(k, first(k, result(k, q)));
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
    if (!d && lean_quotient_name(k, name)) lean_fail(k, LEAN_REFUSE, "missing Quot declaration");
    if (d && d->hidden) k->hidden = true;
    return d;
}

static LeanProof synthesize(LeanKernel *k, LeanTerm g, LeanTerm a) {
    LeanTag op = tag(k, a);
    switch (op) {
    case L_VAR: return lean_mk_var(k, g, a);
    case L_SORT: return lean_mk_sort(k, g, a);
    case L_CONST: return lean_mk_const(k, g, a);
    case L_APP:
        return infer_application(k, g, a);
    case L_PI: case L_LAM: {
        LeanTerm x = first(k, a);
        LeanProof dom = formation(k, g, x);
        if (!dom) return 0;
        LeanProof body = lean_infer(k, extend(k, g, x), body_of(k, a));
        if (!body) return 0;
        if (op == L_LAM)
            return lean_mk_lam(k, g, a, dom, body);
        body = lean_expose(k, body, L_SORT);
        return body ? lean_mk_pi(k, g, a, dom, body) : 0;
    }
    case L_LET: {
        LeanTerm x = first(k, a), y = second(k, a);
        LeanProof dom = formation(k, g, x);
        if (!dom) return 0;
        LeanProof value = lean_check(k, g, y, x);
        if (!value) return 0;
        LeanProof body = lean_infer(k, define_local(k, g, x, y), body_of(k, a));
        if (!body) return 0;
        return lean_mk_let(k, g, a, dom, value, body);
    }
    case L_PROJ: {
        LeanProof p = lean_expose(k, lean_infer(k, g, third(k, a)), L_NONE);
        return p ? infer_projection(k, g, a, p, formation(k, g, result(k, p))) : 0;
    }
    case L_NAT: case L_STRING: case L_BYTES:
        return lean_mk_literal(k, g, a);
    default: return 0;
    }
}

LeanProof lean_infer(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!a || !lean_tick(k)) return 0;
    LeanTypingLookup lookup = lean_lookup_typing(k, g, a);
    return lookup.answer ? lookup.answer : infer_fresh(k, lookup.context, a, lean_fuse_closed_weaken(k));
}

static LeanProof infer_fresh(LeanKernel *k, LeanTerm g, LeanTerm a, bool fuse) {
    LeanProof p = 0;
    if (g != k->nil && !fuse && lean_is_closed(k, a)) {
        LeanProof root = lean_infer(k, k->nil, a);
        p = root ? lean_mk_weaken(k, g, root, false) : 0;
    } else {
        if (g != k->nil && tag(k, a) != L_VAR) p = lean_reuse_typing(k, g, a);
        if (!p) p = synthesize(k, g, a);
    }
    if (p) lean_remember_typing(k, g, a, p);
    return p;
}

/* For a visible product using exactly the lambda domain, the ordinary
 * abstraction rule can check the body directly in that context. */
static LeanProof check_lambda(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm expected,
                              const LeanFilling *filling, unsigned depth) {
    LeanProof known = lean_memo_get(k, &k->graph.inferred, lean_key(g, a));
    if (known) return result(k, known) == expected ? known : 0;
    if (g != k->nil && tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED) return 0;
    if (!lean_tick(k)) return 0;
    LeanTerm dom = domain(k, a);
    LeanProof domain_ok = formation(k, g, dom);
    if (!domain_ok) return 0;
    LeanTerm inner = extend(k, g, dom), body = body_of(k, a);
    if (!inner || !body) return 0;
    LeanProof value = lean_check_domain(k, inner, body, body_of(k, expected),
                                        depth < LEAN_SPINE ? filling : NULL, depth + 1);
    if (!value) return 0;
    LeanProof out = lean_mk_lam_at(k, g, a, domain_ok, value, expected);
    /* A converted body suffices for checking. Only a synthesized
     * body supplies the usual result of inference for this lambda. */
    LeanTerm body_g = (lean_fuse_closed_weaken(k) && lean_is_closed(k, body)) ? k->nil : inner;
    if (out && lean_memo_get(k, &k->graph.inferred, lean_key(body_g, body)) == value) {
        if (!lean_remember_typing(k, g, a, out)) return 0;
    }
    return out;
}

LeanProof lean_encoding_proof(LeanKernel *k, LeanTerm src) {
    LeanTerm from, to;
    return lean_encoding_check(k, src, &from, &to) ? lean_compare(k, k->nil, from, to) : 0;
}

LeanProof lean_computation(LeanKernel *k, LeanJustification step,
                             LeanTerm g, LeanTerm a, LeanProof p, LeanProof q) {
    if (step == LE_FIELD && !q) q = lean_encoding_proof(k, result(k, p));
    return lean_mk_computation(k, step, g, a, p, q);
}

/* The constructor without fields that takes the place of the major
 * premise. Its universes are those of the call, without the motive's. */
static LeanTerm sole_constructor(LeanKernel *k, const LeanDecl *rec, LeanTerm levels) {
    const LeanDecl *ctor = lean_find(k, rec->rules[0].constructor);
    if (!ctor) return 0;
    uint32_t size = width(k, levels), count = width(k, ctor->params);
    if (size < count) return 0;
    LeanTerm *ls = count ? malloc(count * sizeof(*ls)) : NULL;
    if (count && !ls) { lean_fail(k, LEAN_RESOURCE, "constructor parameters"); return 0; }
    for (uint32_t j = 0; j < count; ++j) ls[j] = part(k, levels, size - count + j);
    LeanTerm out = constant(k, ctor->name, lean_vector(k, ls, count));
    free(ls);
    return out;
}

/* A closed operand uses its empty-context witness at every demand
 * site, including the test before a suspended reduction. */
static inline uint64_t demand_key(LeanKernel *k, LeanTerm g, LeanTerm t) {
    if (g != k->nil && lean_fuse_closed_weaken(k) && lean_is_closed(k, t)) g = k->nil;
    return lean_key(g, t);
}

static LeanProof demand_head(LeanKernel *k, LeanTerm g, LeanTerm t, LeanTerm *force) {
    if (!force) return lean_whnf(k, g, t);
    LeanProof p = lean_memo_get(k, &k->graph.weak, demand_key(k, g, t));
    if (!p && !*force) *force = t;
    return p;
}

/* Repeat steps at the head until there is none. Keep the accumulated
 * witness on the heap and share an already checked tail. */
static LeanProof head_closure(LeanKernel *k, LeanTerm g, LeanTerm x) {
    typedef struct { LeanTerm source, term; LeanProof prefix; } Request;
    LeanTerm need = 0;
    Request goal = {x,x,0}, *parents = NULL;
    size_t size = 0, cap = 0;
    LeanProof result_id = 0;
    while (!k->status) {
        need = 0;
        /* A path to an earlier normal form is still a path. Test its
         * endpoint again instead of reusing any stopping decision. */
        LeanProof p = lean_head_step(k, g, goal.term, true, &need);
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
            LeanProof tail = lean_memo_get(k, &k->graph.weak, lean_key(g, goal.term));
            if (!tail && g != k->nil && lean_fuse_closed_weaken(k) &&
                lean_is_closed(k, goal.term))
                tail = lean_memo_get(k, &k->graph.weak, lean_key(k->nil, goal.term));
            if (!tail) continue;
            goal.prefix = lean_trans(k, goal.prefix, tail);
        } else if (!goal.prefix) goal.prefix = lean_refl(k, g, goal.term);
        if (!goal.prefix) break;

        if (!size) { result_id = goal.prefix; break; }
        if (k->expanding) k->graph.weak_dirty = true;
        if (!lean_memo_put(k, &k->graph.weak, lean_key(g, goal.source), goal.prefix)) break;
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

/* Earlier strings expand through ofList. With byte literals the data
 * projection computes directly, even on a structure without eta. */
static LeanProof data_head(LeanKernel *k, LeanTerm g, LeanTerm term, LeanTerm *force) {
    LeanProof p = demand_head(k, g, term, force);
    LeanTerm literal = result(k, p);
    if (!p || k->version->has_byte_arrays || tag(k, literal) != L_STRING) return p;
    LeanProof q = lean_computation(k, LE_LITERAL, g, literal, 0, 0);
    if (!q) return 0;
    LeanProof head = demand_head(k, g, result(k, q), force);
    return head ? lean_trans(k, p, lean_trans(k, q, head)) : 0;
}

/* A case split can use succ without forcing the predecessor. An
 * arithmetic operand can need the entire number. Keep the two demands
 * separate so a weak-head cache hit never forces a unary computation. */
static LeanProof operand(LeanKernel *k, LeanTerm g, LeanTerm t, LeanTerm *force) {
    LeanProof p = demand_head(k, g, t, force);
    LeanTerm v = result(k, p);
    if (!p || tag(k, v) != L_APP || first(k, v) != mono(k, k->nat_succ)) return p;
    LeanTerm n = lean_observed_number(k, g, v);
    if (!n) return p;
    LeanProof value = lean_observation(k, g, v, n);
    return value ? lean_trans(k, p, value) : 0;
}

static LeanProof numeric_call(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm *force,
                              const LeanDecl *d, uint32_t n) {
    if (!d || !lean_natural_operation(k, d, n)) return 0;
    LeanProof y = n == 2 ? operand(k, g, second(k, a), force) : 0;
    if (n == 2 && !y) return 0;
    LeanTerm right = result(k, y);
    if (n == 1 || (tag(k, right) == L_NAT && first(k, right) != small(k, 0)) ||
        (lean_zero_numeral(k, right) && (d->name == k->byte_get || lean_right_unit_zero(d->arithmetic)))) {
        LeanProof x = operand(k, g, lean_arg(k, a, n-1), force);
        if (!x) return 0;
        LeanProof p = lean_computation(k, LE_COMPUTE, g, a, x, y);
        if (p || k->status) return p;
    }
    return d->arithmetic == ADD ? lean_computation(k, LE_OFFSET, g, a, y, 0) : 0;
}

/* Reduce one redex on the spine and put back every pending argument.
 * Normalizing a partially applied field first would unfold the operation
 * before its actual arguments become visible, for example HPow.hPow. */
static LeanProof under_application(LeanKernel *k, LeanTerm g, LeanTerm a, bool unfold,
                                   LeanTerm *force, uint32_t n, uint32_t arity) {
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
        p = q ? lean_mk_app_eq(k, g, spine[j], app(k, result(k, p), x), p, q) : 0;
    }
    if (spine != local) free(spine);
    return p;
}

static bool can_unfold(LeanKernel *k, LeanTerm g, LeanTerm term, bool unfold, LeanTerm *force,
                       const LeanDecl *d, uint32_t n) {
    if (!unfold) return false;
    /* A neutral last argument cannot choose a branch, so keep the
     * potentially expensive first argument suspended. */
    if (d && d->arithmetic == BEQ && n == 2) {
        LeanProof p = demand_head(k, g, second(k, term), force);
        if (!p || tag(k, result(k, p)) == L_VAR) return false;
    }
    /* A successor already exposes a constructor. Compact a literal
     * predecessor, but do not evaluate a suspended one to find a head. */
    if (d && d->name == k->nat_succ && d->kind == LD_CTOR && n == 1)
        return tag(k, second(k, term)) == L_NAT || second(k, term) == mono(k, k->nat_zero);
    return d && d->kind == LD_DEF;
}

/* A historical proof can itself be the argument of an elimination.
 * Read the checked value at exactly the requested universes and
 * arguments. Prove the change by irrelevance at the instantiated
 * proposition. The next elimination sees the real fields of the
 * constructor. An opaque value or a stuck major supplies no fields. */
static LeanProof reveal(LeanKernel *k, LeanTerm g, LeanProof p) {
    LeanProof path = p;
    while (path && !k->status) {
        LeanTerm x = result(k, path);
        const LeanDecl *d = lean_root_decl(k, x);
        if (!d || d->kind != LD_THM) break;
        if (!lean_tick(k)) return 0;
        LeanTerm body = lean_theorem_body(k, x);
        if (!body) return 0;
        LeanProof proof = lean_proof_equality(k, g, x, body);
        if (!proof) return 0;
        LeanProof reduced = lean_whnf(k, g, body);
        if (!reduced) return 0;
        path = lean_trans(k, path, lean_trans(k, proof, reduced));
    }
    return path != p ? path : 0;
}

/* A constructor whose fields occur as indices has an image fixed
 * by the fibre. Build it from the actual type of the major premise,
 * including its universe arguments and uniform parameters. This only
 * proposes a term. Proof irrelevance still requires both typings at
 * the same proposition, and computation needs the admitted rule. */
static LeanProof indexed_proof(LeanKernel *k, LeanTerm g, LeanTerm call,
                               const LeanDecl *rec, LeanTerm levels) {
    if (!rec->indices || rec->rule_count != 1 || !rec->rules[0].fields ||
        rec->rules[0].fields > rec->indices || !lean_recursor_computes(k, rec) ||
        !lean_eliminates_proof(k, rec, levels)) return 0;
    const LeanDecl *ctor = lean_find(k, rec->rules[0].constructor);
    if (!ctor || ctor->kind != LD_CTOR || ctor->family != rec->family ||
        ctor->fields != rec->rules[0].fields) return 0;
    LeanTerm major = second(k, call);
    LeanProof typed = lean_expose(k, lean_infer(k, g, major), L_NONE);
    if (!typed) return 0;
    LeanTerm type = result(k, typed), image = ctor->type;
    while (tag(k, image) == L_PI) {
        if (!lean_tick(k)) return 0;
        image = body_of(k, image);
    }
    uint32_t n, m;
    LeanTerm head = lean_spine(k, type, &n), target = lean_spine(k, image, &m);
    if (tag(k, head) != L_CONST || first(k, head) != rec->family ||
        tag(k, target) != L_CONST || first(k, target) != rec->family || m != n ||
        n < rec->indices || n - rec->indices != ctor->num_params ||
        width(k, second(k, head)) != width(k, ctor->params)) return 0;
    uint32_t count = ctor->num_params + ctor->fields;
    LeanTerm local[8] = {0}, *xs = count <= 8 ? local : calloc(count, sizeof(*xs));
    if (!xs) { lean_fail(k, LEAN_RESOURCE, "constructor fields"); return 0; }
    /* The final field has de Bruijn index zero. A repeated position
     * only supplies a candidate. Its other occurrences are checked
     * by conversion of the entire result type. */
    for (uint32_t j = 0; j < rec->indices; ++j) {
        LeanTerm index = second(k, image);
        if (tag(k, index) == L_VAR) {
            uint32_t i = index_of(k, first(k, index));
            if (i < ctor->fields) xs[count-1-i] = second(k, type);
        }
        type = first(k, type);
        image = first(k, image);
    }
    lean_arguments(k, type, xs, ctor->num_params);
    LeanTerm candidate = 0;
    for (uint32_t j = ctor->num_params; j < count; ++j) if (!xs[j]) goto done;
    candidate = lean_apply(k, constant(k, ctor->name, second(k, head)), xs, count);
done:
    if (xs != local) free(xs);
    return candidate ? lean_proof_equality(k, g, major, candidate) : 0;
}

static LeanProof proof_form(LeanKernel *k, LeanTerm g, LeanTerm call) {
    uint32_t n;
    LeanTerm head = lean_spine(k, call, &n);
    const LeanDecl *d = tag(k, head) == L_CONST ? lean_find(k, first(k, head)) : NULL;
    if (!d || !lean_saturated(d, n)) return 0;
    if (d->kind == LD_REC) {
        LeanProof p = indexed_proof(k, g, call, d, second(k, head));
        if (p || k->status) return p;
    }
    if (!k->version->reveals_theorems) return 0;
    if (d->kind != LD_QUOT && !k->version->evaluates_proof_major) {
        /* The historical recursor can have fields not determined by
         * its indices. Try a conversion of this particular proof to a
         * constructor. The caller checks the resulting equation against
         * the admitted rule. Numeric observation still cannot force it. */
        if (d->kind != LD_REC || !lean_recursor_computes(k, d) ||
            !lean_eliminates_proof(k, d, second(k, head))) return 0;
        LeanTerm major = second(k, call);
        LeanProof path = lean_whnf(k, g, major);
        if (!path || k->status) return 0;
        LeanTerm value = result(k, path);
        const LeanDecl *ctor = lean_root_decl(k, value);
        if (ctor && ctor->kind == LD_CTOR) return path;
        return reveal(k, g, path);
    }
    return reveal(k, g, lean_whnf(k, g, second(k, call)));
}

/* Projection observes its receiver independently of the recursor
 * major policy. Historical theorem projections can reduce. */
LeanProof lean_field_head(LeanKernel *k, LeanTerm g, LeanTerm term, LeanTerm *force) {
    LeanProof p = data_head(k, g, term, force);
    if (!p || !k->version->reveals_theorems) return p;
    LeanProof q = reveal(k, g, p);
    return q ? q : p;
}

/* Every member of a block has the same result universe, including
 * specialized nested containers. The motive level, when present,
 * precedes the levels of the block. */
LeanTerm lean_major_level(LeanKernel *k, const LeanDecl *rec, LeanTerm levels) {
    const LeanDecl *family = rec->kind == LD_REC ? lean_find(k, part(k, rec->members, 0)) : NULL;
    uint32_t n = family ? width(k, family->params) : 0, size = width(k, levels);
    if (!family || size < n) return 0;
    LeanTerm local[8] = {0}, *ls = n <= 8 ? local : malloc(n * sizeof(*ls));
    if (!ls) { lean_fail(k, LEAN_RESOURCE, "universe arguments"); return 0; }
    for (uint32_t j = 0; j < n; ++j) ls[j] = part(k, levels, size - n + j);
    LeanTerm level = lean_instantiate(k, family->level, family->params, lean_vector(k, ls, n));
    if (ls != local) free(ls);
    return level;
}

bool lean_eliminates_proof(LeanKernel *k, const LeanDecl *rec, LeanTerm levels) {
    LeanTerm level = lean_major_level(k, rec, levels);
    return level && lean_level_eq(k, level, k->zero);
}

/* The recursor belongs to its mutual block, but may be for a nested
 * container declared much earlier. The extra universe belongs to the
 * motive, so compare against the block's parameters, not the container's. */
bool lean_record_elimination(LeanKernel *k, const LeanDecl *rec, LeanTerm levels) {
    const LeanDecl *major = lean_find(k, rec->family);
    if (!major || !(major->features & LEAN_ETA)) return false;
    switch (k->version->record_elimination) {
    case LEAN_RECORD_DATA_OR_LARGE:
        if (!lean_eliminates_proof(k, rec, levels)) return true;
        /* In a proof-valued record, the typed projection check and
         * record eta can still supply an explicit constructor. */
        /* fall through */
    case LEAN_RECORD_LARGE: {
        const LeanDecl *first_family = lean_find(k, part(k, rec->members, 0));
        return first_family && width(k, rec->params) > width(k, first_family->params);
    }
    case LEAN_RECORD_DECLARED: return major->features & LEAN_LARGE;
    }
    return false;
}

static LeanProof recursor(LeanKernel *k, LeanTerm g, LeanTerm a, LeanTerm op,
                           const LeanDecl *d, uint32_t n, LeanTerm *force) {
    bool quot = d->kind == LD_QUOT;
    if (!quot && !lean_recursor_computes(k, d)) return 0;
    LeanTerm major = second(k, a);
    uint32_t count;
    LeanTerm head = lean_spine(k, major, &count);
    const LeanDecl *decl = tag(k, head) == L_CONST ? lean_find(k, first(k, head)) : NULL;
    /* Every proof agrees with the constructor form that the type gives. */
    LeanTerm levels = second(k, op);
    bool proof_given = !k->version->evaluates_proof_major && lean_eliminates_proof(k, d, levels);
    LeanProof p = decl && decl->kind == LD_CTOR ? lean_refl(k, g, major) :
                  proof_given ? 0 : data_head(k, g, major, force);
    if (!p && !proof_given) return 0;
    LeanProof q = p ? lean_computation(k, quot ? LE_QUOT : LE_IOTA, g, a, p, 0) : 0;
    if (q) return q;
    if (quot) {
        LeanProof class = proof_form(k, g, a);
        return class ? lean_computation(k, LE_QUOT, g, a, class, 0) : 0;
    }
    if (d->singleton && d->rule_count == 1 && !d->rules[0].fields) {
        /* K is justified by proof irrelevance at this very instance.
         * A stuck index must agree with the constructor's index. */
        LeanTerm ctor = sole_constructor(k, d, levels);
        if (!ctor) return 0;
        for (uint32_t j = n; j > n - d->num_params; --j) ctor = app(k, ctor, lean_arg(k, a, j-1));
        LeanProof eq = lean_proof_equality(k, g, major, ctor);
        return eq ? lean_computation(k, LE_IOTA, g, a, eq, 0) : 0;
    }
    if (lean_record_elimination(k, d, levels)) {
        LeanProof ty = lean_expose(k, lean_infer(k, g, major), L_NONE);
        LeanProof eta = ty ? lean_computation(k, LE_STRUCT, g, major, ty, 0) : 0;
        if (eta) return lean_computation(k, LE_IOTA, g, a, eta, 0);
    }
    LeanProof proof = proof_form(k, g, a);
    return proof ? lean_computation(k, LE_IOTA, g, a, proof, 0) : 0;
}

/* Keep a projection available to receiver comparison. If it is used
 * as a function, the trailing arguments can instead feed the field
 * directly. A weak-head demand needs the head of the entire call. */
static bool field_application(LeanKernel *k, const LeanDecl *d, uint32_t n) {
    LeanTerm body;
    uint32_t prefix = lean_lambda_prefix(k, d->value, n, &body);
    return prefix < n && tag(k, body) == L_PROJ;
}

static LeanProof head_step(LeanKernel *k, LeanTerm g, LeanTerm a, bool unfold,
                           LeanTerm *force, bool delayed, const LeanEndpoint *view) {
    LeanTerm x = first(k, a), y = second(k, a);
    switch (view ? (view->arity ? L_APP : view->op) : tag(k, a)) {
    case L_VAR: return lean_mk_lookup(k, g, a);
    case L_LET: return lean_mk_zeta(k, g, a);
    case L_CONST: {
        if (!unfold) return 0;
        const LeanDecl *d = view ? view->decl : lean_find(k, x);
        if (!d || d->kind != LD_DEF) return 0;
        return lean_mk_delta(k, g, a);
    }
    case L_PROJ: {
        LeanTerm obj = third(k, a);
        if (delayed && !lean_memo_get(k, &k->graph.weak, demand_key(k, g, obj))) {
            LeanProof path = lean_suspended_contraction_mode(k, g, a, force != NULL);
            if (path || k->status) return path;
        }
        LeanProof p = lean_field_head(k, g, obj, force);
        if (!p) return 0;
        LeanProof step = lean_computation(k, LE_FIELD, g, a, p, 0);
        if (step || result(k, p) == obj) return step;
        LeanTerm out = LEAN_NODE(k, L_PROJ, x, y, result(k, p));
        return lean_mk_proj_eq(k, g, a, out, p);
    }
    case L_APP: {
        if (tag(k, x) == L_LAM) {
            if (delayed && unfold && force) {
                LeanProof path = lean_suspended_contraction_mode(k, g, a, force != NULL);
                if (path || k->status) return path;
            }
            return lean_mk_beta(k, g, a);
        }
        uint32_t n = view ? view->arity : 0;
        LeanTerm h = view ? view->head : lean_spine(k, a, &n);
        LeanTag op = view ? view->op : tag(k, h);
        if (op == L_CONST) {
            const LeanDecl *d = view ? view->decl : lean_find(k, first(k, h));
            uint32_t arity = eliminator_arity(d);
            if (n && n == arity) {
                unsigned need;
                if (delayed && force && !k->checking_equations && tag(k, y) == L_PROJ &&
                    !lean_memo_get(k, &k->graph.weak, demand_key(k, g, y)) &&
                    lean_strict_recursor(k, d, h, n, &need) && need == n) {
                    LeanProof p = lean_suspended_contraction(k, g, a);
                    if (p || k->status) return p;
                }
                return recursor(k, g, a, h, d, n, force);
            }
            if (can_unfold(k, g, a, unfold, force, d, n)) {
                if (delayed && d && d->kind == LD_DEF && !d->arithmetic && !d->lookup.arity &&
                    (force || field_application(k, d, n))) {
                    LeanProof path = lean_suspended_contraction_mode(k, g, a, force != NULL);
                    if (path || k->status) return path;
                }
                LeanProof p = numeric_call(k, g, a, force, d, n);
                if (p || (force && *force)) return p;
                return lean_mk_delta(k, g, a);
            }
            return arity ? under_application(k, g, a, unfold, force, n, arity) : 0;
        } else if (delayed && unfold && force && op != L_VAR) {
            LeanProof path = lean_suspended_contraction_mode(k, g, a, force != NULL);
            if (path || k->status) return path;
        }
        if (op == L_LAM) return n > 1 ? lean_mk_beta(k, g, a) : 0;
        return under_application(k, g, a, unfold, force, n, 0);
    }
    default: return 0;
    }
}

/* Only reuse a successful transition issued by this proof graph.
 * Re-read the complete question from the checked step. A blocked or
 * exhausted search never grants a negative lookup. A proof replay
 * checks each premise directly and cannot use this table. */
static LeanProof request_head(LeanKernel *k, LeanTerm g, LeanTerm a, bool unfold,
                              LeanTerm *force, const LeanEndpoint *view) {
    if (!a || !lean_tick(k)) return 0;
    if (!k->retain_history || !k->group_products || k->graph.replay || k->retain_equations ||
        (force && *force))
        return head_step(k, g, a, unfold, force, false, view);
    LeanGraph *graph = &k->graph;
    LeanPositiveHistory *h = graph->history;
    if (!h) return head_step(k, g, a, unfold, force, false, view);
    uint32_t key = (a ^ (g * 0x9e3779b9u)) & (LEAN_POSITIVE_SLOTS - 1);
    LeanTransition *slot = h->transitions + key;
    if (slot->stamp == graph->stamp && slot->unfold == unfold && slot->forcing == (force != NULL)) {
        const LeanStep *step = lean_step(k, slot->id);
        if (step && step->context == g && step->a == a &&
            (slot->id > h->before || (h->active && (!slot->hidden || k->hidden))))
            return slot->id;
    }
    bool delayed = h->active && !k->expanding && !k->trace;
    LeanProof p = head_step(k, g, a, unfold, force, delayed, view);
    if (p && !k->status && (!force || !*force))
        *slot = (LeanTransition){graph->stamp, p, unfold, force != NULL, k->hidden};
    return p;
}

LeanProof lean_head_step(LeanKernel *k, LeanTerm g, LeanTerm a, bool unfold, LeanTerm *force) {
    return request_head(k, g, a, unfold, force, NULL);
}

LeanProof lean_step_endpoint(LeanKernel *k, LeanTerm g, const LeanEndpoint *e, bool unfold) {
    /* Before unfolding only an eliminator can step at a constant
     * head. Charge the ordinary head question in either case. */
    if (!unfold && e->op == L_CONST && lean_compact_search(k) &&
        (!e->decl || (e->decl->kind != LD_REC && e->decl->kind != LD_QUOT))) {
        lean_tick(k);
        return 0;
    }
    return request_head(k, g, e->term, unfold, NULL, e);
}

LeanProof lean_whnf(LeanKernel *k, LeanTerm g, LeanTerm a) {
    if (!lean_tick(k)) return 0;
    bool fuse = lean_fuse_closed_weaken(k);
    if (g != k->nil && fuse && lean_is_closed(k, a))
        g = k->nil;
    uint64_t key = lean_key(g, a);
    LeanProof cached = lean_memo_get(k, &k->graph.weak, key);
    if (cached) return cached;
    LeanProof proof = 0;
    if (g != k->nil && !fuse && lean_is_closed(k, a)) {
        LeanProof p = lean_whnf(k, k->nil, a);
        if (!p) return 0;
        proof = result(k, p) == a ? lean_refl(k, g, a) : lean_mk_weaken(k, g, p, true);
    } else {
        proof = head_closure(k, g, a);
    }
    if (proof) { if (k->expanding) k->graph.weak_dirty = true; lean_memo_put(k, &k->graph.weak, key, proof); }
    return proof;
}



bool lean_data_family(LeanKernel *k, const LeanDecl *family) {
    return family && family->kind == LD_FAMILY && lean_level_positive(k, family->level);
}

/* A call can return one of its arguments, or what a branch returns. */
static bool argument_of(LeanKernel *k, LeanTerm arg, LeanTerm t) {
    bool closed = tc_locally_closed(k->terms, arg) == TC_DECIDED_ADMITTED;
    for (;;) {
        TcLeadingItems fields = tc_leading_items(k->terms, t);
        if (fields.label != k->tags[L_APP]) break;
        LeanTerm x = fields.second;
        while (closed && tag(k, x) == L_LAM) x = body_of(k, x);
        if (x == arg) return true;
        t = fields.first;
    }
    return false;
}

bool lean_preferred(LeanKernel *k, const LeanDecl *f, LeanTerm a, const LeanDecl *h, LeanTerm b) {
    if (!f || f->kind != LD_DEF) return false;
    if (!h || h->kind != LD_DEF || argument_of(k, b, a)) return true;
    if (argument_of(k, a, b)) return false;
    if (!!f->arithmetic != !!h->arithmetic) return !f->arithmetic;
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
    bool fuse = lean_fuse_closed_weaken(k);
    if (g != k->nil && fuse &&
        lean_is_closed(k, a) && lean_is_closed(k, b))
        g = k->nil;
    if (a == b) return lean_refl(k, g, a);
    LeanProof found = lean_triple_get(k, &k->graph.compared, g, a, b);
    if (found) return found;
    if (k->expanding && lean_expanding(k, g, a, b)) return 0;
    if (k->retain_history && !k->trace && !k->expanding) {
        LeanProof reverse = g == k->nil && lean_compact_search(k) ?
            lean_triple_get(k, &k->graph.compared, g, b, a) :
            lean_memo_get(k, &k->graph.reusable, lean_key(b, a));
        const LeanStep *prior = lean_step(k, reverse);
        if (prior && prior->why >= LE_REFL && prior->a == b && prior->b == a) {
            if (prior->context != g) reverse = lean_reuse_conversion(k, g, b, a);
            if (reverse && (found = lean_symm(k, reverse))) {
                lean_triple_put(k, &k->graph.compared, g, a, b, found);
                return found;
            }
        }
    }
    /* A failure holds for the pair, whichever side is named first. */
    if (k->graph.blocked.used && (tc_triple_get(&k->graph.blocked, g, a, b) ||
                                  tc_triple_get(&k->graph.blocked, g, b, a))) return 0;
    uint64_t spent = 0;
    if (k->graph.unfinished.used) {
        uint64_t s1 = tc_triple_get(&k->graph.unfinished, g, a, b);
        uint64_t s2 = tc_triple_get(&k->graph.unfinished, g, b, a);
        spent = s1 > s2 ? s1 : s2;
    }
    uint64_t start = k->work;
    if (k->attempts && 2 * spent > k->remaining) {
        lean_give_up(k, LEAN_SPENT, "work");
        return 0;
    }
    if (g != k->nil && lean_can_strengthen(k)) {
        uint64_t decl_work = k->work - k->graph.history->work_before;
        CettaMamStrengthenMode smode = cetta_mam_strengthen_mode(
            (CettaMamStrengthenPolicy){2048, 32768}, decl_work);
        if (smode != CETTA_MAM_STRENGTHEN_SKIP) {
            uint32_t d = lean_unused_prefix_2(k, a, b);
            if (d) {
                LeanTerm g0 = lean_ancestor_ctx(k, g, d);
                if (g0) {
                    LeanTerm a0 = 0, b0 = 0;
                    if (smode == CETTA_MAM_STRENGTHEN_FULL_UNSHIFT) {
                        a0 = lean_unshift(k, a, d);
                        b0 = a0 ? lean_unshift(k, b, d) : 0;
                    } else {
                        bool va = false, vb = false;
                        LeanTerm ha = lean_unshift_hint(k, a, d, &va);
                        LeanTerm hb = ha ? lean_unshift_hint(k, b, d, &vb) : 0;
                        if (hb && (va || lift(k, ha, d) == a) && (vb || lift(k, hb, d) == b)) {
                            a0 = ha;
                            b0 = hb;
                        }
                    }
                    if (b0) {
                        LeanProof eq0 = lean_compare(k, g0, a0, b0);
                        if (eq0) {
                            LeanProof eq = lean_weaken_conv_n(k, g, a, b, eq0, d);
                            if (eq) {
                                lean_triple_put(k, &k->graph.compared, g, a, b, eq);
                                return eq;
                            }
                        } else if (!k->status) {
                            lean_triple_put_raw(k, &k->graph.blocked, g, a, b, LEAN_TUPLE(k, a, b));
                            return 0;
                        } else {
                            return 0;
                        }
                    }
                }
            }
        }
    }
    LeanTerm residual = 0;
    LeanProof eq = 0;
    if (g != k->nil && !fuse && tc_locally_closed(k->terms, a) == TC_DECIDED_ADMITTED &&
        tc_locally_closed(k->terms, b) == TC_DECIDED_ADMITTED) {
        LeanProof root = lean_compare(k, k->nil, a, b);
        eq = root ? lean_mk_weaken(k, g, root, true) : 0;
        if (!root) residual = tc_triple_get(&k->graph.blocked, k->nil, a, b);
    } else {
        eq = g == k->nil ? 0 : lean_reuse_conversion(k, g, a, b);
        if (!eq) {
            eq = lean_conversion(k, g, a, b, &residual);
            if (eq && g != k->nil) lean_memo_put(k, &k->graph.reusable, lean_key(a, b), eq);
        }
    }
    if (!k->status) {
        if (eq) {
            lean_triple_put(k, &k->graph.compared, g, a, b, eq);
        } else if (!k->expanding) {
            if (!residual) residual = LEAN_TUPLE(k, a, b);
            lean_triple_put_raw(k, &k->graph.blocked, g, a, b, residual);
        }
    } else if (k->limit == LEAN_SPENT && k->work - start > spent && k->work - start < UINT32_MAX)
        tc_triple_put(&k->graph.unfinished, g, a, b, (uint32_t)(k->work - start));
    return eq;
}
