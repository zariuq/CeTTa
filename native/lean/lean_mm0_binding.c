/* Opening in MM0 is a judgment. In particular, substituting a closed
 * lambda whose binder has the same spelling as an inner binder requires
 * explicit alpha transport. Only the local application is renamed. */
#include "lean_mm0.h"

static Proof substitution(LeanClaim *c, Form x, Form a, Form t) {
    if (t == x) return AX(c, "substVar", FORM(c, "subst", x, a, x, a));
    if (!(receipt_names(c, x) & receipt_names(c, t)))
        return AX(c, "substFresh", FORM(c, "subst", x, a, t, t));
    Form y = operand(c, t, 0), b = operand(c, t, 1), d = operand(c, t, 2);
    if (named(c, t, "app"))
        return USE(c, "substApp", 0, receipt_subst(c, x, a, y), receipt_subst(c, x, a, b));
    Proof p = receipt_subst(c, x, a, d);
    Form body = operand(c, claim_of(c, p), 3);
    if (named(c, t, "proj")) {
        Form r = FORM(c, "proj", y, b, body);
        return USE(c, "substProj", FORM(c, "subst", x, a, t, r), p);
    }
    if (!named(c, t, "lam") && !named(c, t, "pi")) return outside(c, "MMB substitution");
    if (y == x || (receipt_names(c, y) & receipt_names(c, a))) return outside(c, "MMB capture");
    Proof q = receipt_subst(c, x, a, b);
    Form r = FORM(c, symbol_of(c, t), y, operand(c, claim_of(c, q), 3), body);
    return USE(c, named(c, t, "lam") ? "substLam" : "substPi", FORM(c, "subst", x, a, t, r), q, p);
}

Proof receipt_subst(LeanClaim *c, Form x, Form a, Form t) {
    if (!x || !a || !t || !receipt_tick(c)) return 0;
    uint64_t key = lean_key(FORM(c, "app", x, a), t);
    Proof p = tc_memo_get(&c->subst, key);
    return p ? p : cached(c, &c->subst, key, substitution(c, x, a, t));
}

static Form replace(LeanClaim *c, Form x, Form y, Form body) {
    return operand(c, claim_of(c, receipt_subst(c, x, y, body)), 3);
}

/* Substitution stops at each subtree independent of x. The binder of
 * such a subtree can keep its spelling even if the argument uses it. */
Form receipt_prepare(LeanClaim *c, Form e, Form x, uint64_t avoid) {
    if (!e || !x || !receipt_tick(c)) return 0;
    uint64_t vars = receipt_names(c, e);
    uint64_t input = receipt_names(c, x);
    if (!(vars & input) || mmb_is_variable(&c->graph, e)) return e;
    /* A closed type from the environment can reuse the spelling of x
     * for an unrelated binder. Even substitution of a constant must
     * move that inner binder before invoking substPi or substLam. */
    avoid |= input;
    Form y = operand(c, e, 0), a = operand(c, e, 1), b = operand(c, e, 2);
    if (named(c, e, "app"))
        return FORM(c, "app", receipt_prepare(c, y, x, avoid), receipt_prepare(c, a, x, avoid));
    if (named(c, e, "proj")) return FORM(c, "proj", y, a, receipt_prepare(c, b, x, avoid));
    if (receipt_names(c, y) & avoid) {
        Form z = receipt_fresh(c, avoid | vars);
        b = replace(c, y, z, b);
        y = z;
    }
    avoid |= receipt_names(c, y);
    return FORM(c, symbol_of(c, e), y, receipt_prepare(c, a, x, avoid), receipt_prepare(c, b, x, avoid));
}

Form receipt_family(LeanClaim *c, Form t, Form g, Form lhs, Form rhs) {
    Form x = operand(c, t, 0), domain = operand(c, t, 1), body = operand(c, t, 2);
    uint64_t vars = receipt_names(c, lhs);
    uint64_t avoid = vars | receipt_names(c, rhs) | receipt_names(c, g);
    if (receipt_names(c, x) & avoid) {
        Form z = receipt_fresh(c, avoid | receipt_names(c, t));
        body = replace(c, x, z, body);
        x = z;
    }
    return FORM(c, "pi", x, domain, receipt_prepare(c, body, x, vars));
}

/* Avoid an argument's names in the binders crossed by substitution.
 * Free occurrences retain their names. No traversal of a disjoint
 * subtree is required. */
Form receipt_apart(LeanClaim *c, Form e, uint64_t avoid) {
    if (!e || !receipt_tick(c)) return 0;
    uint64_t vars = receipt_names(c, e);
    if (!(vars & avoid) || mmb_is_variable(&c->graph, e)) return e;
    Form x = operand(c, e, 0), a = operand(c, e, 1), b = operand(c, e, 2);
    if (named(c, e, "app"))
        return FORM(c, "app", receipt_apart(c, x, avoid), receipt_apart(c, a, avoid));
    if (named(c, e, "proj")) return FORM(c, "proj", x, a, receipt_apart(c, b, avoid));
    if (receipt_names(c, x) & avoid) {
        Form y = receipt_fresh(c, avoid | vars);
        b = replace(c, x, y, b);
        x = y;
    }
    uint64_t used = avoid | receipt_names(c, x);
    return FORM(c, symbol_of(c, e), x, receipt_apart(c, a, used), receipt_apart(c, b, used));
}

static Proof renamed(LeanClaim *c, Form t, Form u) {
    Proof p = receipt_subst(c, operand(c, t, 0), operand(c, u, 0), operand(c, t, 2));
    return USE(c, named(c, t, "lam") ? "alphaLamRename" : "alphaPiRename", FORM(c, "alpha", t, u), p);
}

static Proof structural_alpha(LeanClaim *c, Form t, Form u) {
    Form goal = FORM(c, "alpha", t, u);
    if (t == u) return AX(c, "alphaRefl", goal);
    if (mmb_head(&c->graph, t) != mmb_head(&c->graph, u))
        return outside(c, "MMB different alpha heads");
    Form x = operand(c, t, 0), a = operand(c, t, 1), b = operand(c, t, 2);
    Form y = operand(c, u, 0), d = operand(c, u, 1), f = operand(c, u, 2);
    if (named(c, t, "app")) return USE(c, "alphaApp", goal, receipt_alpha(c, x, y), receipt_alpha(c, a, d));
    if (named(c, t, "proj")) return USE(c, "alphaProj", goal, receipt_alpha(c, b, f));
    if (!named(c, t, "lam") && !named(c, t, "pi")) return outside(c, "MMB different atoms");
    if (x == y)
        return USE(c, named(c, t, "lam") ? "alphaLamCong" : "alphaPiCong", goal,
                   receipt_alpha(c, a, d), receipt_alpha(c, b, f));
    /* One spare name handles even the exchange of two nested binders. */
    Form z = !(receipt_names(c, b) & receipt_names(c, y)) ? y :
             !(receipt_names(c, f) & receipt_names(c, x)) ? x :
             receipt_fresh(c, receipt_names(c, b) | receipt_names(c, f) |
                               receipt_names(c, x) | receipt_names(c, y));
    Form l = z == x ? t : FORM(c, symbol_of(c, t), z, a, replace(c, x, z, b));
    Form r = z == y ? u : FORM(c, symbol_of(c, u), z, d, replace(c, y, z, f));
    if (l == u || t == r) return renamed(c, t, u);
    Proof p = receipt_alpha(c, l, r);
    if (l != t) p = USE(c, "alphaTrans", 0, renamed(c, t, l), p);
    if (r != u) p = USE(c, "alphaTrans", 0, p, renamed(c, r, u));
    return p;
}

Proof receipt_alpha(LeanClaim *c, Form a, Form b) {
    if (!a || !b || !receipt_tick(c)) return 0;
    uint64_t key = lean_key(a, b);
    Proof p = tc_memo_get(&c->alpha, key);
    return p ? p : cached(c, &c->alpha, key, structural_alpha(c, a, b));
}

Proof receipt_fit(LeanClaim *c, Proof p, Form target) {
    if (!p || !target || !receipt_tick(c)) return 0;
    Form h = claim_of(c, p);
    if (h == target) return p;
    Form a = operand(c, h, 5), b = operand(c, target, 5);
    if (a != b && named(c, a, "univ") && named(c, b, "univ")) {
        Form x = operand(c, a, 0), y = operand(c, b, 0);
        Form g = operand(c, h, 2);
        Form q = equality(c, g, a, b, FORM(c, "univ", FORM(c, "succ", x)));
        Proof levels = USE(c, "sortEq", q, receipt_universes(c, x, y));
        p = USE(c, "conv", 0, levels, p);
        h = claim_of(c, p);
        if (h == target) return p;
    } else if (a != b) {
        p = receipt_cast(c, p, b);
        if (!p) return 0;
        h = claim_of(c, p);
        if (h == target) return p;
    }
    return USE(c, "eqAlpha", target, p,
               receipt_alpha(c, operand(c, h, 3), operand(c, target, 3)),
               receipt_alpha(c, operand(c, h, 4), operand(c, target, 4)),
               receipt_alpha(c, operand(c, h, 5), operand(c, target, 5)));
}
