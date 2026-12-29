/* Explain a failed admission using the checked prefix of its derivation.
 * A failed attempt at congruence, for example, says nothing on its own:
 * the function might discard that argument. Start at the required
 * judgment and follow only its unsatisfied premises. A conversion
 * refusal describes the algorithm's residual terms. It makes no claim
 * that every derivation of declarative equality is impossible. */
#include "lean_operations.h"
#include "lean_arithmetic.h"

static LeanTerm inferred(const LeanKernel *k, LeanTerm g, LeanTerm e) {
    LeanProof p = tc_memo_get(&k->graph.inferred, lean_key(g, e));
    if (!p && g != k->nil && lean_is_closed(k, e))
        p = tc_memo_get(&k->graph.inferred, lean_key(k->nil, e));
    return result(k, p & ~LEAN_MEMO_HIDDEN);
}

static LeanTerm exposed(const LeanKernel *k, LeanTerm g, LeanTerm t) {
    LeanProof p = tc_memo_get(&k->graph.weak, lean_key(g, t));
    if (!p && g != k->nil && lean_is_closed(k, t))
        p = tc_memo_get(&k->graph.weak, lean_key(k->nil, t));
    return result(k, p & ~LEAN_MEMO_HIDDEN);
}

static bool variable(LeanKernel *k, LeanTerm g, LeanTerm x) {
    return tag(k, x) == L_VAR && !lean_lookup(k, g, index_of(k, first(k, x)), true);
}

/* A parameter that returns a sort after exactly this many arguments
 * is a neutral type family. Reject a local definition as a witness to
 * rigidity, since its value might forget any of those arguments. */
static bool local_type_family(LeanKernel *k, LeanTerm g, LeanTerm head, uint32_t argc) {
    if (!variable(k, g, head)) return false;
    LeanTerm type = lean_lookup(k, g, index_of(k, first(k, head)), false);
    for (uint32_t i = 0; i < argc; ++i) {
        if (!type || tag(k, type) != L_PI || !lean_tick(k)) return false;
        type = body_of(k, type);
    }
    return type && tag(k, type) == L_SORT;
}

static bool applied_family(const LeanDecl *d, uint32_t argc) {
    return d && d->kind == LD_FAMILY && argc >= d->num_params &&
           argc - d->num_params == d->indices;
}

static const char *conflict(LeanKernel *k, LeanTerm rest, const char *why) {
    k->conflict = rest;
    return why;
}

static LeanTerm expansion(LeanKernel *k, LeanTerm g, LeanTerm x, LeanJustification step) {
    for (size_t i = k->graph.size; i; --i) {
        if (!lean_tick(k)) return 0;
        const LeanStep *s = lean_step(k, (LeanProof)i);
        if (s->why == step && (s->context == g || s->context == k->nil) && s->a == x) return s->b;
    }
    return 0;
}

/* Numeric reduction can stop at an application of a projection of
 * a recursor. Report only the head observed after the comparison,
 * without asking the evaluator for any more reductions. */
static bool projected_case(LeanKernel *k, LeanTerm head) {
    if (tag(k, head) != L_PROJ) return false;
    LeanTerm receiver = third(k, head);
    uint32_t count;
    lean_spine(k, receiver, &count);
    return lean_saturated(lean_root_decl(k, receiver), count);
}

static bool partial_recursor(const LeanDecl *d, uint32_t n) {
    return d && d->kind == LD_REC &&
           n <= d->num_params + d->motives + d->minors + d->indices;
}

/* Return true only if the constant still needs an argument and the
 * installed profile offers no expansion at this head. */
static bool rigid_partial(LeanKernel *k, const LeanDecl *d, uint32_t n) {
    if (!d) return false;
    if (d->kind == LD_QUOT) return d->ordinal == 1 && n < 3;
    if (d->kind == LD_CTOR) {
        if (n >= d->num_params + d->fields) return false;
    } else {
        if (!partial_recursor(d, n)) return false;
        if (!k->version->extended_eta) return true;
        if (d->singleton) return false;
    }
    const LeanDecl *family = lean_find(k, d->family);
    return family && !(family->features & LEAN_ETA);
}

/* Official Lean reduces these names even when declared opaque or axiom.
 * CeTTa refuses to trust them by name without verified equations, so leave
 * failed comparisons on them declined rather than rejecting stock-accepted files. */
static bool stock_literal_builtin(LeanKernel *k, const LeanDecl *d) {
    static const char *const ops[] = {
        "add", "sub", "mul", "pow", "gcd", "mod", "div", "beq", "ble",
        "land", "lor", "xor", "shiftLeft", "shiftRight"
    };
    if (!d) return false;
    if (d->name == k->byte_size || d->name == k->byte_get) return true;
    for (size_t i = 0; i < sizeof ops / sizeof *ops; ++i)
        if (d->name == lean_suffix(k, k->nat, ops[i])) return true;
    return false;
}

static bool rigid_constant(LeanKernel *k, const LeanDecl *d) {
    return d && (d->kind == LD_OPAQUE || d->kind == LD_AXIOM) && !stock_literal_builtin(k, d);
}

static bool non_eta_data_ctor(LeanKernel *k, const LeanDecl *d, uint32_t n) {
    if (!d || d->kind != LD_CTOR || n != d->num_params + d->fields) return false;
    const LeanDecl *family = lean_find(k, d->family);
    return lean_data_family(k, family) && !(family->features & LEAN_ETA);
}

/* An arrested neutral elimination spine (free local parameter, rigid
 * opaque/axiom constant, projection of an arrested receiver, or a
 * saturated/over-applied eliminator of a non-singleton, non-eta family
 * whose major premise is arrested) cannot reduce to a non-eta data
 * constructor or numeral. Uses only recorded WHNF memos. */
static bool arrested_neutral(LeanKernel *k, LeanTerm g, LeanTerm t, unsigned depth) {
    if (!t || depth > 32 || !lean_tick(k)) return false;
    LeanTerm wh = exposed(k, g, t);
    if (wh && wh != t) t = wh;
    uint32_t argc = 0;
    LeanTerm head = lean_spine(k, t, &argc);
    LeanTag op = tag(k, head);
    if (op == L_VAR) return variable(k, g, head);
    if (op == L_PROJ) return arrested_neutral(k, g, third(k, head), depth + 1);
    if (op != L_CONST) return false;
    const LeanDecl *d = lean_find(k, first(k, head));
    if (!d) return false;
    if (rigid_constant(k, d)) return true;
    uint32_t arity = 0;
    if (d->kind == LD_REC && !d->singleton) {
        const LeanDecl *fam = lean_find(k, d->family);
        if (!fam || !(fam->features & LEAN_ETA))
            arity = d->num_params + d->motives + d->minors + d->indices + 1u;
    } else if (d->kind == LD_QUOT && (d->ordinal == 2 || d->ordinal == 3)) {
        arity = d->ordinal == 2 ? 6u : 5u;
    }
    if (arity && argc >= arity) {
        LeanTerm sat = t;
        for (uint32_t drop = argc - arity; drop; --drop) sat = first(k, sat);
        return arrested_neutral(k, g, second(k, sat), depth + 1);
    }
    return false;
}

/* A nonzero entry means the scheduler actually compared these operands
 * in this context. Never start a new conversion to decide a refusal.
 * Terms share their parts, so follow each entry once: leave a pair of
 * equal terms in its place, which has nothing to say. */
static const char *mismatch(LeanKernel *k, LeanTerm g, LeanTerm x, LeanTerm y) {
    if (!x || !y || x == y || !lean_tick(k)) return NULL;
    LeanTerm at = g, rest = k->graph.blocked.used ? tc_triple_get(&k->graph.blocked, g, x, y) : 0;
    if (!rest && k->graph.blocked.used && g != k->nil && lean_is_closed(k, x) && lean_is_closed(k, y))
        rest = tc_triple_get(&k->graph.blocked, at = k->nil, x, y);
    if (!rest) return NULL;
    tc_triple_put(&k->graph.blocked, at, x, y, LEAN_TUPLE(k, k->nil, k->nil));
    if (g != k->nil && tc_locally_closed(k->terms, x) == TC_DECIDED_ADMITTED &&
        tc_locally_closed(k->terms, y) == TC_DECIDED_ADMITTED) g = k->nil;
    LeanTerm a = part(k, rest, 0), b = part(k, rest, 1);
    LeanTag l = tag(k, a), r = tag(k, b);
    if (!a || !b || a == b) return NULL;
    if (l == L_SORT && r == L_SORT)
        return lean_level_eq(k, first(k, a), first(k, b)) ? NULL :
               conflict(k, rest, "conversion: different universes");
    if ((l == L_PI || l == L_LAM) && l == r) {
        const char *why = mismatch(k, g, domain(k, a), domain(k, b));
        if (why) return why;
        return mismatch(k, extend(k, g, domain(k, a)), body_of(k, a), body_of(k, b));
    }
    if (l == L_NAT && r == L_NAT) return conflict(k, rest, "conversion: different natural numbers");
    if (l == r && (l == L_STRING || l == L_BYTES)) return conflict(k, rest, "conversion: different literals");
    if ((l == L_NAT && r == L_APP) || (l == L_APP && r == L_NAT)) {
        const char *why = l == L_NAT ? lean_blocked_nat(k, b, a) : lean_blocked_nat(k, a, b);
        if (why) return conflict(k, rest, why);
    }
    if (lean_power_nonzero(k, a, b) || lean_power_nonzero(k, b, a))
        return conflict(k, rest, "conversion: positive natural power cannot equal zero");
    if ((l == L_NAT) != (r == L_NAT)) {
        LeanTerm literal = l == L_NAT ? a : b, other = literal == a ? b : a;
        const LeanDecl *c = lean_root_decl(k, other);
        if (c && c->kind == LD_CTOR && c->family == k->nat) {
            bool zero = first(k, literal) == small(k, 0);
            if (zero != (c->name == k->nat_zero))
                return conflict(k, rest, "conversion: different natural numbers");
            LeanTerm next = zero ? 0 : expansion(k, g, literal, LE_LITERAL);
            return next ? mismatch(k, g, second(k, next), second(k, other)) : NULL;
        }
    }
    /* A literal can be compared through its expansion. Use the actual
     * comparison, since the spelling alone says nothing about ofList. */
    if ((l == L_STRING || l == L_BYTES) != (r == L_STRING || r == L_BYTES)) {
        LeanTerm literal = l == L_STRING || l == L_BYTES ? a : b;
        LeanTerm other = literal == a ? b : a;
        if (k->version->has_byte_arrays) {
            const LeanDecl *d = lean_root_decl(k, other);
            LeanTerm name = tag(k, literal) == L_STRING ? k->string : k->byte_array;
            if (d && d->kind == LD_CTOR && d->family == name) {
                const LeanDecl *family = lean_find(k, name);
                if (family && !(family->features & LEAN_ETA))
                    return conflict(k, rest, "conversion: literal and constructor without eta");
                if (expansion(k, g, literal, LE_STRUCT))
                    return conflict(k, rest, "conversion: literal fields disagree after eta expansion");
            }
        }
        LeanTerm next = expansion(k, g, literal, LE_LITERAL);
        const char *why = mismatch(k, g, next, other);
        if (why) return why;
        /* When the expansion and the other side share a non-reducible head
         * (e.g. opaque String.ofList), expand() called structural() directly on
         * their arguments without recording (next, other) in blocked. */
        if (next && tag(k, next) == L_APP && tag(k, other) == L_APP && first(k, next) == first(k, other)) {
            const LeanDecl *of = tag(k, first(k, next)) == L_CONST ? lean_find(k, first(k, first(k, next))) : NULL;
            if (of && of->kind != LD_DEF)
                return mismatch(k, g, second(k, next), second(k, other));
        }
        return NULL;
    }
    if ((l == L_SORT && variable(k, g, b)) || (r == L_SORT && variable(k, g, a)))
        return conflict(k, rest, "conversion: sort and neutral variable");
    if (variable(k, g, a) && variable(k, g, b))
        return conflict(k, rest, "conversion: different local variables");
    uint32_t m, n;
    LeanTerm f = lean_spine(k, a, &m), h = lean_spine(k, b, &n);
    if (tag(k, f) == L_VAR && tag(k, h) == L_VAR &&
        index_of(k, first(k, f)) != index_of(k, first(k, h)) &&
        local_type_family(k, g, f, m) && local_type_family(k, g, h, n))
        return conflict(k, rest, "conversion: distinct local type families");
    const LeanDecl *d = tag(k, f) == L_CONST ? lean_find(k, first(k, f)) : NULL;
    const LeanDecl *e = tag(k, h) == L_CONST ? lean_find(k, first(k, h)) : NULL;
    if ((l == L_SORT && e && e->kind == LD_FAMILY) ||
        (r == L_SORT && d && d->kind == LD_FAMILY))
        return conflict(k, rest, "conversion: sort and inductive family");
    /* Both residuals denote types. A parameter returning a sort cannot
     * unfold to an inductive head. A local definition can, and a partial
     * application may still require an extensional comparison. */
    if ((applied_family(d, m) && local_type_family(k, g, h, n)) ||
        (applied_family(e, n) && local_type_family(k, g, f, m)))
        return conflict(k, rest, "conversion: local type family and inductive family");
    if (lean_saturated(d, m) || lean_saturated(e, n))
        return conflict(k, rest, "conversion: recursor blocked on its major premise");
    if ((l == L_NAT && projected_case(k, h)) || (r == L_NAT && projected_case(k, f)))
        return conflict(k, rest, "conversion: natural number and blocked recursor projection");
    if (d != e && rigid_partial(k, d, m) && rigid_partial(k, e, n))
        return conflict(k, rest, "conversion: distinct partial constants without eta");
    /* A constructor may invite an extensional comparison even where
     * the recursor has no right to reconstruct its major. Report the
     * blockage only after the two lambda expansions were recorded. */
    if (k->version->extended_eta && d && e &&
        ((d->kind == LD_CTOR && partial_recursor(e, n) && lean_saturated(e, n+1) &&
          rigid_partial(k, e, n)) ||
         (e->kind == LD_CTOR && partial_recursor(d, m) && lean_saturated(d, m+1) &&
          rigid_partial(k, d, m))) &&
        expansion(k, g, a, LE_ETA) && expansion(k, g, b, LE_ETA))
        return conflict(k, rest, "conversion: recursor blocked after function eta");
    if ((variable(k, g, f) && rigid_partial(k, e, n)) ||
        (variable(k, g, h) && rigid_partial(k, d, m)))
        return conflict(k, rest, "conversion: neutral application and partial constant without eta");
    if (l == L_APP && r == L_APP && m == n &&
        ((d && d == e && d->kind != LD_DEF) || f == h)) {
        for (uint32_t j = n; j; --j) {
            const char *why = mismatch(k, g, lean_arg(k, a, j-1), lean_arg(k, b, j-1));
            if (why) return why;
        }
        /* neutral_chain peels a common function off the weak heads of the
         * last arguments as often as it occurs, and compares what is left.
         * Follow it to that comparison. */
        LeanTerm fn = first(k, a), u = a, v = b;
        if (first(k, b) == fn && variable(k, g, f)) {
            while (u != v && tag(k, u) == L_APP && tag(k, v) == L_APP &&
                   first(k, u) == fn && first(k, v) == fn && lean_tick(k)) {
                LeanTerm left = second(k, u), right = second(k, v);
                if (!(u = exposed(k, g, left))) u = left;
                if (!(v = exposed(k, g, right))) v = right;
            }
            const char *why = mismatch(k, g, u, v);
            if (why) return why;
        }
    }
    if (d && d == e && d->kind == LD_FAMILY &&
        !lean_levels_eq(k, second(k, f), second(k, h)))
        return conflict(k, rest, "conversion: inductive family at different universes");
    if (d && e && d != e) {
        if (d->kind == LD_CTOR && e->kind == LD_CTOR && d->family == e->family &&
            lean_data_family(k, lean_find(k, d->family)))
            return conflict(k, rest, "conversion: different data constructors");
        if (d->kind == LD_FAMILY && e->kind == LD_FAMILY)
            return conflict(k, rest, "conversion: different inductive families");
        if (d->kind == LD_AXIOM && e->kind == LD_AXIOM)
            return conflict(k, rest, "conversion: different axiom constants");
    }
    if (tag(k, f) == L_PROJ && tag(k, h) == L_PROJ &&
        (third(k, f) != third(k, h) ||
         (first(k, f) == first(k, h) && second(k, f) != second(k, h) && variable(k, g, third(k, f)))))
        return conflict(k, rest, third(k, f) != third(k, h)
            ? "conversion: projections have different neutral receivers"
            : "conversion: projections select different fields of neutral receiver");
    if ((l == L_PI && (r == L_SORT || variable(k, g, b) || local_type_family(k, g, h, n) ||
                       (e && e->kind == LD_FAMILY) || rigid_constant(k, e))) ||
        (r == L_PI && (l == L_SORT || variable(k, g, a) || local_type_family(k, g, f, m) ||
                       (d && d->kind == LD_FAMILY) || rigid_constant(k, d))))
        return conflict(k, rest, "conversion: function type required on both sides");
    if ((rigid_constant(k, d) && ((r == L_NAT && lean_naturals_installed(k)) || non_eta_data_ctor(k, e, n))) ||
        (rigid_constant(k, e) && ((l == L_NAT && lean_naturals_installed(k)) || non_eta_data_ctor(k, d, m))))
        return conflict(k, rest, "conversion: opaque or axiom constant does not reduce to constructor");
    if ((variable(k, g, a) && e && e->kind == LD_REC) ||
        (variable(k, g, b) && d && d->kind == LD_REC))
        return conflict(k, rest, "conversion: local variable and stuck recursor");
    if ((variable(k, g, a) && e && e->kind == LD_CTOR) ||
        (variable(k, g, b) && d && d->kind == LD_CTOR))
        return conflict(k, rest, "conversion: local variable does not reduce to constructor");
    if ((((r == L_NAT && lean_naturals_installed(k)) || non_eta_data_ctor(k, e, n)) &&
         arrested_neutral(k, g, a, 0)) ||
        (((l == L_NAT && lean_naturals_installed(k)) || non_eta_data_ctor(k, d, m)) &&
         arrested_neutral(k, g, b, 0)))
        return conflict(k, rest, "conversion: neutral elimination does not reduce to constructor");
    if ((l == L_LAM && variable(k, g, b)) || (r == L_LAM && variable(k, g, a))) {
        LeanTerm fun = l == L_LAM ? b : a;
        LeanTerm body = expansion(k, g, fun, LE_ETA);
        if (body && tag(k, body) == L_LAM)
            return conflict(k, rest, "conversion: function bodies differ after eta expansion");
    }
    return NULL;
}

/* A literal is a value of Lean's own Nat, String or ByteArray. Is the document's
 * type of that name certainly another one? Nat is the same in every version of
 * Lean. The other two are structures in Type with at least one field, and an
 * axiom can stand for them. */
static bool foreign_literal_type(LeanKernel *k, LeanTag literal, const LeanDecl *type) {
    if (lean_find(k, k->nat) && !lean_naturals_installed(k)) return true;
    if (literal == L_NAT) return false;
    if (type->params != k->nil || type->type != sort(k, succ(k, k->zero))) return true;
    if (type->kind == LD_AXIOM || type->kind == LD_OPAQUE) return false;
    if (type->kind != LD_FAMILY) return true;
    if (width(k, type->ctors) != 1) return true;
    const LeanDecl *ctor = lean_find(k, part(k, type->ctors, 0));
    return ctor && !ctor->fields;
}

/* With no expected type, a declaration's type must inhabit a sort.
 * With an expected type, the inferred type must convert to it. */
static const char *requirement(LeanKernel *k, LeanTerm g, LeanTerm term, LeanTerm expected) {
    if (!term || !lean_tick(k)) return NULL;
    LeanTerm type = inferred(k, g, term);
    if (type) {
        if (expected) return mismatch(k, g, type, expected);
        if (tag(k, type) == L_SORT) return NULL;
        LeanTerm head = exposed(k, g, type);
        return head && tag(k, head) != L_SORT ? "type must inhabit a sort" : NULL;
    }
    if (g != k->nil && tc_locally_closed(k->terms, term) == TC_DECIDED_ADMITTED) g = k->nil;
    LeanTerm a = first(k, term), b = second(k, term);
    switch (tag(k, term)) {
    case L_NAT: case L_STRING: case L_BYTES: {
        LeanTag kind = tag(k, term);
        LeanTerm lit_type = kind == L_NAT ? k->nat : kind == L_STRING ? k->string : k->byte_array;
        const LeanDecl *type = lean_find(k, lit_type);
        if (type && foreign_literal_type(k, kind, type))
            return "literal type declared otherwise than in Lean";
        if (!type && (k->skipped_literals & (1u << kind)))
            return "literal type outside the safe prefix";
        if (expected) {
            uint32_t argc = 0;
            LeanTerm head = lean_spine(k, expected, &argc);
            if (tag(k, head) == L_CONST && (argc > 0 || first(k, head) != lit_type)) {
                const LeanDecl *wanted = lean_find(k, first(k, head));
                if (rigid_constant(k, wanted) || (wanted && wanted->kind == LD_FAMILY))
                    return kind == L_NAT ? "numeral at a different declared type"
                                         : "literal at a different declared type";
            }
        }
        return NULL;
    }
    case L_CONST: {
        const LeanDecl *decl = lean_find(k, a);
        if (!decl) return "constant not in the admitted prefix";
        return width(k, b) != width(k, decl->params) ? "constant universe arity" : NULL;
    }
    case L_APP: {
        LeanTerm fn = inferred(k, g, a);
        if (!fn) return requirement(k, g, a, 0);
        if (tag(k, fn) != L_PI) fn = exposed(k, g, fn);
        if (!fn) return NULL;
        if (tag(k, fn) != L_PI) return "application requires a function";
        return requirement(k, g, b, domain(k, fn));
    }
    case L_PI: case L_LAM: case L_LET: {
        const char *why = requirement(k, g, a, 0);
        if (why || !inferred(k, g, a)) return why;
        if (tag(k, term) == L_LET) {
            why = requirement(k, g, b, a);
            if (why || !inferred(k, g, b)) return why;
            g = define_local(k, g, a, b);
        } else g = extend(k, g, a);
        LeanTerm body = body_of(k, term);
        if (tag(k, term) != L_PI && inferred(k, g, body)) return NULL;
        return requirement(k, g, body, 0);
    }
    case L_PROJ: {
        LeanTerm obj = third(k, term), t = inferred(k, g, obj);
        if (!t) return requirement(k, g, obj, 0);
        t = exposed(k, g, t);
        if (!t) return NULL;
        const LeanDecl *family = lean_find(k, a);
        if (!family || family->kind != LD_FAMILY || width(k, family->ctors) != 1)
            return "projection requires a single-constructor family";
        if (!(family->features & LEAN_PROJECTIONS)) return "projection out of a type that declares none";
        if (lean_root_decl(k, t) != family) return "projection receiver has a different type";
        uint32_t i = index_of(k, b), dep;
        const LeanDecl *ctor = lean_find(k, part(k, family->ctors, 0));
        if (ctor && i >= ctor->fields) return "projection field out of range";
        LeanTerm field = lean_field_type(k, obj, t, a, i, &dep);
        if (!field) return NULL;
        LeanTerm sort = inferred(k, g, t);
        if (tag(k, sort) != L_SORT) sort = exposed(k, g, sort);
        if (sort && tag(k, sort) != L_SORT) return "type of a projection receiver must inhabit a sort";
        if (!sort || !lean_gives_proofs_only(k, first(k, sort))) return NULL;
        if (dep != UINT32_MAX) {
            LeanTerm prev = projection(k, a, dep, obj);
            if (!inferred(k, g, prev)) return requirement(k, g, prev, 0);
        }
        LeanTerm u = inferred(k, g, field);
        if (tag(k, u) != L_SORT) u = exposed(k, g, u);
        return tag(k, u) == L_SORT && !lean_level_eq(k, first(k, u), k->zero)
            ? "projection from Prop requires a proposition field" : NULL;
    }
    default: return NULL;
    }
}

bool lean_diagnose(LeanKernel *k, LeanTerm term, LeanTerm expected) {
    if (k->status) return false;
    const char *why = requirement(k, k->nil, term, expected);
    if (why) return lean_fail(k, LEAN_REFUSE, why);
    return lean_fail(k, LEAN_DECLINE, expected ? "value typing" : "type formation");
}
