/* Translate universe comparisons and level instantiation into the small
 * derivations of the MM0 library. Structural reflexivity needs no case
 * split. For a genuine comparison, each parameter is zero or a successor
 * of an arbitrary residual parameter. */
#include "lean_mm0.h"

static Proof below(LeanClaim *c, Form i, Form n) {
    if (!receipt_tick(c)) return 0;
    if (i == c->zero) return AX(c, "belowZero", FORM(c, "below", i, n));
    if (n == c->zero) return outside(c, "MMB level parameter");
    return USE(c, "belowNext", 0, below(c, operand(c, i, 0), operand(c, n, 0)));
}

static Proof bit(LeanClaim *c, Form m, Form i) {
    if (!receipt_tick(c)) return 0;
    bool on = named(c, m, "on");
    if (i == c->zero) {
        Form v = on ? FORM(c, "succ", FORM(c, "param", i)) : c->base;
        return AX(c, on ? "bitOn" : "bitOff", FORM(c, "atBit", m, i, v));
    }
    Proof p = bit(c, operand(c, m, 0), operand(c, i, 0));
    bool zero = operand(c, claim_of(c, p), 2) == c->base;
    return USE(c, zero ? (on ? "onZero" : "offZero") : (on ? "onSucc" : "offSucc"), 0, p);
}

static Proof distribute(LeanClaim *c, Form u) {
    if (!receipt_tick(c)) return 0;
    if (named(c, u, "join"))
        return USE(c, "succJoin", 0, distribute(c, operand(c, u, 0)), distribute(c, operand(c, u, 1)));
    return AX(c, "succDirect", FORM(c, "successor", u, FORM(c, "succ", u)));
}

/* Return a proof of either vanishing or positivity, as determined by
 * the chosen case. A variable in a branch always lies below a successor. */
static Proof decide_zero(LeanClaim *c, Form u) {
    if (!receipt_tick(c)) return 0;
    if (u == c->base) return AX(c, "vanBase", FORM(c, "vanishes", u));
    Form pos = FORM(c, "positive", u);
    if (named(c, u, "succ")) return AX(c, "posSucc", pos);
    if (!named(c, u, "join")) return outside(c, "MMB universe case");
    Proof a = decide_zero(c, operand(c, u, 0));
    if (named(c, claim_of(c, a), "positive")) return USE(c, "posLeft", pos, a);
    Proof b = decide_zero(c, operand(c, u, 1));
    if (named(c, claim_of(c, b), "positive")) return USE(c, "posRight", pos, b);
    return USE(c, "vanJoin", 0, a, b);
}

static Proof branch(LeanClaim *c, Form m, Form u) {
    if (!receipt_tick(c)) return 0;
    Form x = operand(c, u, 0);
    if (u == c->base) return AX(c, "branchZero", FORM(c, "branch", m, u, u));
    if (named(c, u, "param")) return USE(c, "branchParam", 0, bit(c, m, x));
    Proof a = branch(c, m, x);
    if (named(c, u, "succ"))
        return USE(c, "branchSucc", 0, a, distribute(c, operand(c, claim_of(c, a), 2)));
    Proof b = branch(c, m, operand(c, u, 1));
    if (named(c, u, "join")) return USE(c, "branchJoin", 0, a, b);
    Proof h = decide_zero(c, operand(c, claim_of(c, b), 2));
    return USE(c, named(c, claim_of(c, h), "positive") ? "branchImpPos" : "branchImpZero", 0, a, b, h);
}

/* Both sides are maxima of successor chains. Each summand on the
 * left must be bounded by some summand on the right. */
static Proof le(LeanClaim *c, Form u, Form v) {
    if (!receipt_tick(c)) return 0;
    Form goal = FORM(c, "le", u, v);
    Proof p = tc_memo_get(&c->witnesses, goal);
    if (p) return p;
    Form a = operand(c, u, 0), b = operand(c, v, 0);
    if (u == c->base) p = AX(c, "leBase", goal);
    else if (named(c, u, "join")) {
        Proof x = le(c, a, v);
        if (!x) return 0;
        Proof y = le(c, operand(c, u, 1), v);
        if (y) p = USE(c, "leJoin", goal, x, y);
    } else if (named(c, v, "join")) {
        Proof h = le(c, u, b);
        if (h) p = USE(c, "leLeft", goal, h);
        else if ((h = le(c, u, operand(c, v, 1)))) p = USE(c, "leRight", goal, h);
    } else if (named(c, v, "succ")) {
        bool both = named(c, u, "succ");
        Proof h = le(c, both ? a : u, b);
        if (h) p = USE(c, both ? "leSucc" : "leRaise", goal, h);
    } else if (u == v) p = AX(c, "leParam", goal);
    return cached(c, &c->witnesses, goal, p);
}

static Proof split(LeanClaim *c, Form n, Form m, Form u, Form v) {
    if (!receipt_tick(c)) return 0;
    if (!n) return outside(c, "MMB universe count");
    if (n != c->zero) {
        Form rest = operand(c, n, 0);
        Proof p = split(c, rest, FORM(c, "off", m), u, v);
        Proof q = split(c, rest, FORM(c, "on", m), u, v);
        return USE(c, "fork", 0, p, q);
    }
    Proof p = branch(c, m, u), q = branch(c, m, v);
    Form a = operand(c, claim_of(c, p), 2), b = operand(c, claim_of(c, q), 2);
    Proof ab = le(c, a, b), ba = le(c, b, a);
    if (!ab || !ba) return outside(c, "MMB unequal universes");
    return USE(c, "leaf", 0, p, q, ab, ba);
}

Proof receipt_universes(LeanClaim *c, Form lhs, Form rhs) {
    if (!lhs || !rhs || !receipt_tick(c)) return 0;
    Form goal = FORM(c, "equiv", c->n, lhs, rhs);
    Proof p = tc_memo_get(&c->witnesses, goal);
    if (p) return p;
    if (lhs != rhs) {
        p = USE(c, "byCases", goal, split(c, c->n, CONST(c, "start"), lhs, rhs));
    } else if (lhs == c->base) p = AX(c, "levelZero", goal);
    else {
        Form x = operand(c, lhs, 0);
        if (named(c, lhs, "param")) p = USE(c, "levelParam", goal, below(c, x, c->n));
        else {
            Proof a = receipt_universes(c, x, x);
            if (named(c, lhs, "succ")) p = USE(c, "levelSucc", goal, a);
            else {
                Form y = operand(c, lhs, 1);
                p = USE(c, named(c, lhs, "join") ? "levelJoin" : "levelImp", goal, a,
                        receipt_universes(c, y, y));
            }
        }
    }
    return cached(c, &c->witnesses, goal, p);
}

Proof receipt_levels_eq(LeanClaim *c, Form xs, Form ys) {
    if (!receipt_tick(c)) return 0;
    if (xs == c->nil && ys == c->nil)
        return AX(c, "levelsNil", FORM(c, "sameLevels", c->n, c->zero, xs, ys));
    if (!xs || !ys || xs == c->nil || ys == c->nil) return outside(c, "MMB level arity");
    return USE(c, "levelsCons", 0, receipt_universes(c, operand(c, xs, 0), operand(c, ys, 0)),
               receipt_levels_eq(c, operand(c, xs, 1), operand(c, ys, 1)));
}

static Proof select_level(LeanClaim *c, Form ls, Form i) {
    if (!receipt_tick(c)) return 0;
    if (ls == c->nil) return AX(c, "selNil", FORM(c, "select", ls, i, c->base));
    if (i == c->zero) return AX(c, "selHere", FORM(c, "select", ls, i, operand(c, ls, 0)));
    Proof p = select_level(c, operand(c, ls, 1), operand(c, i, 0));
    return USE(c, "selNext", FORM(c, "select", ls, i, operand(c, claim_of(c, p), 2)), p);
}

static Proof instance(LeanClaim *c, Form ls, Form t) {
    if (t == c->base) return AX(c, "instBase", FORM(c, "inst", ls, t, t));
    if (t == c->nil) return AX(c, "instNil", FORM(c, "instList", ls, t, t));
    if (mmb_is_variable(&c->graph, t)) return AX(c, "instVar", FORM(c, "instExpr", ls, t, t));
    Form x = operand(c, t, 0), y = operand(c, t, 1), z = operand(c, t, 2);
    if (named(c, t, "param")) return USE(c, "instParam", 0, select_level(c, ls, x));
    if (named(c, t, "natLit") || named(c, t, "strLit"))
        return AX(c, named(c, t, "natLit") ? "instNatLit" : "instStrLit",
                  FORM(c, "instExpr", ls, t, t));
    if (named(c, t, "constant")) {
        Proof p = receipt_instance(c, ls, y);
        Form r = FORM(c, "constant", x, operand(c, claim_of(c, p), 2));
        return USE(c, "instConst", FORM(c, "instExpr", ls, t, r), p);
    }
    if (named(c, t, "proj")) {
        Proof p = receipt_instance(c, ls, z);
        Form r = FORM(c, "proj", x, y, operand(c, claim_of(c, p), 2));
        return USE(c, "instProj", FORM(c, "instExpr", ls, t, r), p);
    }
    if (named(c, t, "lam") || named(c, t, "pi")) {
        Proof a = receipt_instance(c, ls, y), b = receipt_instance(c, ls, z);
        Form r = FORM(c, symbol_of(c, t), x, operand(c, claim_of(c, a), 2), operand(c, claim_of(c, b), 2));
        return USE(c, named(c, t, "lam") ? "instLam" : "instPi", FORM(c, "instExpr", ls, t, r), a, b);
    }
    Proof p = receipt_instance(c, ls, x);
    if (named(c, t, "succ")) return USE(c, "instSucc", 0, p);
    if (named(c, t, "univ")) return USE(c, "instSort", 0, p);
    const char *law = named(c, t, "imax") ? "instImp" : named(c, t, "join") ? "instJoin" :
                      named(c, t, "cons") ? "instCons" : "instApp";
    return USE(c, law, 0, p, receipt_instance(c, ls, y));
}

Proof receipt_instance(LeanClaim *c, Form ls, Form t) {
    if (!ls || !t || !receipt_tick(c)) return 0;
    uint64_t key = lean_key(ls, t);
    Proof p = tc_memo_get(&c->instances, key);
    return p ? p : cached(c, &c->instances, key, instance(c, ls, t));
}
