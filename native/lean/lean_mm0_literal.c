/* Arithmetic and string certificates. The library supplies the equations
 * to prove for a particular operation. A name alone grants no permission
 * to reduce it. All binary calculations below build MM0 proofs. */
#include "lean_mm0.h"

static Form field(LeanClaim *c, Proof p, uint32_t i) {
    return operand(c, claim_of(c, p), i);
}

static Proof law(LeanClaim *, unsigned);

static Proof discharge(void *context, Form goal) {
    LeanClaim *c = context;
    if (!goal || !receipt_tick(c)) return 0;
    if (named(c, goal, "eq")) return receipt_judgment(c, goal);
    if (named(c, goal, "isStrNames")) return AX(c, "strNamesFixed", goal);
    if (named(c, goal, "isNatPred")) return law(c, PRED);
    if (named(c, goal, "isNatAdd")) return law(c, ADD);
    if (named(c, goal, "isNatMul")) return law(c, MUL);
    if (named(c, goal, "has") || named(c, goal, "natInduct")) return receipt_world(c, goal);
    return outside(c, "MMB literal premise");
}

static Form operation_name(LeanClaim *c, unsigned op) {
    size_t end = c->history->laws[op].end;
    if (!end || end > c->k->count) return outside(c, "MMB arithmetic prefix");
    return receipt_name(c, c->k->decls[end-1].name);
}

static Proof operation_law(LeanClaim *c, unsigned op) {
    static const char *const names[] = {
        [PRED]="mkNatPred", [ADD]="mkNatAdd", [SUB]="mkNatSub", [MUL]="mkNatMul",
        [POW]="mkNatPow", [SHL]="mkNatShl", [BEQ]="mkNatBeq", [BLE]="mkNatBle"
    };
    LeanKernel *k = c->k;
    Form a[10];
    uint32_t n = 0;
    a[n++] = variable(c, 1);
    if (op != PRED) a[n++] = variable(c, 2);
    a[n++] = c->world;
    a[n++] = receipt_name(c, k->nat);
    a[n++] = receipt_name(c, k->nat_zero);
    a[n++] = receipt_name(c, k->nat_succ);
    if (op == SUB) a[n++] = operation_name(c, PRED);
    if (op == MUL) a[n++] = operation_name(c, ADD);
    if (op == POW || op == SHL) a[n++] = operation_name(c, MUL);
    a[n++] = operation_name(c, op);
    if (op == BEQ || op == BLE) {
        a[n++] = receipt_name(c, k->boolean);
        a[n++] = receipt_name(c, k->yes);
        a[n++] = receipt_name(c, k->no);
    }
    /* The library uses these closed constants in its defining equations. */
    for (uint32_t j = 0; j <= 2; ++j)
        receipt_expr(c, LEAN_NODE(k, L_NAT, small(k, j)), k->nil, c->empty, 0);
    return mmb_derive(&c->graph, names[op], a, n, discharge, c);
}

static Proof string_law(LeanClaim *c) {
    LeanKernel *k = c->k;
    const LeanDecl *d = lean_find(k, k->string);
    if (!d) return outside(c, "MMB String declaration");
    Form args[] = {
        variable(c, 1), variable(c, 2), variable(c, 3), c->world,
        receipt_num(c, width(k, d->params)), receipt_expr(c, receipt_zeta(c, k->nil, d->type),
                                                        d->params, c->empty, 0),
        receipt_name(c, k->nat), receipt_name(c, k->nat_zero), receipt_name(c, k->nat_succ),
        receipt_name(c, k->string), receipt_name(c, k->string_of_list), receipt_name(c, k->character),
        receipt_name(c, k->char_of_nat), receipt_name(c, k->list), receipt_name(c, k->nil_ctor),
        receipt_name(c, k->cons)
    };
    return mmb_derive(&c->graph, "mkStrLit", args, sizeof args/sizeof *args, discharge, c);
}

typedef struct {
    size_t count;
    LeanGraph graph;
    LeanTerm parameters;
} Prefix;

/* Enter the proof graph saved at admission of this operation. Any
 * extra conversions needed for transport must succeed without assuming
 * the shortcut being justified. Graph indices are private to each law.
 * Slot zero serves the separate closed string obligations. */
static bool enter(LeanClaim *c, unsigned op, Prefix *saved) {
    LeanLaw *l = &c->history->laws[op];
    LeanKernel *k = c->k;
    if (l->active || (op && (!l->end || l->end > k->count)))
        return outside(c, "MMB circular or forward operation");
    l->active = true;
    *saved = (Prefix){k->count, k->graph, k->parameters};
    if (op) {
        k->count = l->end;
        k->decls[l->end-1].arithmetic = NONE;
    }
    k->graph = l->graph;
    k->parameters = k->nil;
    return true;
}

static void leave(LeanClaim *c, unsigned op, Prefix saved) {
    LeanLaw *l = &c->history->laws[op];
    LeanKernel *k = c->k;
    l->graph = k->graph;
    k->graph = saved.graph;
    k->parameters = saved.parameters;
    k->count = saved.count;
    if (op) k->decls[l->end-1].arithmetic = op;
    l->active = false;
}

static Proof law(LeanClaim *c, unsigned op) {
    if (op > BLE) return outside(c, "MMB natural operation");
    if (c->laws[op]) return c->laws[op];
    Prefix saved;
    if (!enter(c, op, &saved)) return 0;
    Form n = c->n;
    TcTermMemo typings = c->typings, conversions = c->conversions;
    bool was_in_law = c->in_law;
    c->in_law = true;
    c->n = c->zero;
    c->typings = c->conversions = (TcTermMemo){0};
    Proof p = op ? operation_law(c, op) : string_law(c);
    free(c->typings.slots);
    free(c->conversions.slots);
    c->typings = typings;
    c->conversions = conversions;
    c->n = n;
    c->in_law = was_in_law;
    leave(c, op, saved);
    c->laws[op] = p;
    return p;
}

/* Symbolic addition can occur under arbitrary binders. Prove the two
 * equations on functions once, before substituting actual arguments. */
Proof receipt_addition(LeanClaim *c, Form scope, bool successor) {
    LeanLemma **head = successor ? &c->history->add_succ : &c->history->add_zero;
    uint32_t levels = 0;
    for (Form n = c->n; n != c->zero; n = operand(c, n, 0)) {
        if (!n || !receipt_tick(c)) return outside(c, "MMB universe count");
        ++levels;
    }
    LeanLemma *lemma = *head;
    while (lemma && lemma->levels != levels) lemma = lemma->next;
    if (!lemma) {
        lemma = mm0_arena_alloc(&c->history->book.names, sizeof(*lemma));
        if (!lemma) return resource(c, "MMB equation cache");
        *lemma = (LeanLemma){.levels=levels, .next=*head};
        Prefix saved;
        if (!enter(c, ADD, &saved)) return 0;
        LeanKernel *k = c->k;
        LeanTerm add = mono(k, k->decls[k->count-1].name), nat = mono(k, k->nat);
        LeanTerm x = var(k, successor), y = var(k, 0), s = mono(k, k->nat_succ);
        LeanTerm a = app2(k, add, x, successor ? app(k, s, y) : mono(k, k->nat_zero));
        LeanTerm b = successor ? app(k, s, app2(k, add, x, y)) : x;
        LeanTerm type = nat;
        for (unsigned j = 0; j < (successor ? 2u : 1u); ++j) {
            a = lam(k, nat, a);
            b = lam(k, nat, b);
            type = pi(k, nat, type);
        }
        bool ok = receipt_abstract(c, lemma, a, b, type, 0);
        leave(c, ADD, saved);
        if (!ok) return 0;
        *head = lemma;
    }
    return receipt_specialize(c, scope, lemma);
}

/* A positive numeral has outermost constructor p1, pO or pI.
 * Its outer digit is its low bit. A binary natural additionally has b0. */
static Form bit(LeanClaim *c, Form x, bool odd) {
    return FORM(c, odd ? "pI" : "pO", x);
}

static Form positive(LeanClaim *c, Form x) {
    return FORM(c, "bpos", x);
}

static Form half(LeanClaim *c, Form x) { return operand(c, x, 0); }
static bool odd(LeanClaim *c, Form x) { return x && !named(c, x, "pO"); }

static Proof increment(LeanClaim *c, Form x) {
    if (!x || !receipt_tick(c)) return 0;
    if (named(c, x, "p1")) return AX(c, "pSucc1", 0);
    if (named(c, x, "pO"))
        return AX(c, "pSuccO", FORM(c, "pSucc", x, bit(c, half(c, x), true)));
    return USE(c, "pSuccI", 0, increment(c, half(c, x)));
}

Proof receipt_successor(LeanClaim *c, Form x) {
    if (!x) return 0;
    if (named(c, x, "b0")) return AX(c, "bSucc0", 0);
    return USE(c, "bSuccPos", 0, increment(c, half(c, x)));
}

static Proof sum(LeanClaim *c, Form x, Form y, bool carry) {
    if (!x || !y || !receipt_tick(c)) return 0;
    bool left = named(c, x, "p1");
    if (left || named(c, y, "p1")) {
        Proof a = increment(c, left ? y : x);
        if (!carry) return USE(c, left ? "pAdd1L" : "pAdd1R", 0, a);
        return USE(c, left ? "pAddC1L" : "pAddC1R", 0, a, increment(c, field(c, a, 1)));
    }
    unsigned a = odd(c, x), b = odd(c, y);
    const char *const cases[] = {
        "pAddOO", "pAddOI", "pAddIO", "pAddII", "pAddCOO", "pAddCOI", "pAddCIO", "pAddCII"
    };
    Proof rest = sum(c, half(c, x), half(c, y), a+b+carry >= 2);
    return USE(c, cases[4*carry + 2*a + b], 0, rest);
}

static Proof add(LeanClaim *c, Form a, Form b) {
    if (named(c, a, "b0")) return AX(c, "bAdd0L", FORM(c, "bAdd", a, b, b));
    if (named(c, b, "b0")) return AX(c, "bAdd0R", FORM(c, "bAdd", a, b, a));
    return USE(c, "bAddPos", 0, sum(c, half(c, a), half(c, b), false));
}

static Proof product(LeanClaim *c, Form x, Form y) {
    if (!x || !y || !receipt_tick(c)) return 0;
    if (named(c, x, "p1")) return AX(c, "pMul1", FORM(c, "pMul", x, y, y));
    Proof p = product(c, half(c, x), y);
    if (!odd(c, x)) return USE(c, "pMulO", 0, p);
    Form twice = bit(c, field(c, p, 2), false);
    return USE(c, "pMulI", 0, p, sum(c, twice, y, false));
}

static Proof multiply(LeanClaim *c, Form a, Form b) {
    if (named(c, a, "b0")) return AX(c, "bMul0L", FORM(c, "bMul", a, b, a));
    if (named(c, b, "b0")) return AX(c, "bMul0R", FORM(c, "bMul", a, b, b));
    return USE(c, "bMulPos", 0, product(c, half(c, a), half(c, b)));
}

static Proof power(LeanClaim *c, Form x, Form y) {
    if (!x || !y || !receipt_tick(c)) return 0;
    if (named(c, y, "p1")) return AX(c, "pPow1", FORM(c, "pPow", x, y, x));
    Proof p = power(c, x, half(c, y));
    Form r = field(c, p, 2);
    Proof square = product(c, r, r);
    if (!odd(c, y)) return USE(c, "pPowO", 0, p, square);
    return USE(c, "pPowI", 0, p, square, product(c, field(c, square, 2), x));
}

static Proof exponentiate(LeanClaim *c, Form x, Form y) {
    Form one = receipt_binary(c, 1);
    if (named(c, y, "b0")) return AX(c, "bPow0R", FORM(c, "bPow", x, y, one));
    if (named(c, x, "b0")) return AX(c, "bPow0L", FORM(c, "bPow", x, y, x));
    if (x == one) return AX(c, "bPow1L", FORM(c, "bPow", x, y, one));
    return USE(c, "bPowPos", 0, power(c, half(c, x), half(c, y)));
}

static Proof shift_left(LeanClaim *c, Form x, Form y, Form z) {
    if (named(c, x, "b0")) return AX(c, "bShl0L", FORM(c, "bShl", x, y, x));
    Form count = CONST(c, "b0");
    Proof p = AX(c, "bShl0R", FORM(c, "bShl", z, count, z));
    while (p && count != y && receipt_tick(c)) {
        if (!named(c, half(c, field(c, p, 0)), "pO")) return outside(c, "MMB shift result");
        Proof step = receipt_successor(c, count);
        p = USE(c, "bShlStep", 0, step, p);
        count = field(c, step, 1);
    }
    return p;
}

/* Construct a difference as a witness. The proof uses addition, so no
 * subtraction algorithm or external comparison is trusted by MM0. */
static int order(LeanClaim *c, Form x, Form y) {
    int result = 0;
    while ((x || y) && receipt_tick(c)) {
        if (odd(c, x) != odd(c, y)) result = odd(c, x) ? 1 : -1;
        x = half(c, x);
        y = half(c, y);
    }
    return result;
}

static Form difference(LeanClaim *c, Form x, Form y, unsigned borrow) {
    if (!receipt_tick(c)) return 0;
    if (!x) return y || borrow ? outside(c, "MMB natural difference") : CONST(c, "b0");
    unsigned low = 2u + odd(c, x) - odd(c, y) - borrow;
    Form rest = difference(c, half(c, x), half(c, y), low < 2);
    if (named(c, rest, "b0")) return low & 1 ? receipt_binary(c, 1) : rest;
    return positive(c, bit(c, half(c, rest), low & 1));
}

Proof receipt_arithmetic(LeanClaim *c, unsigned op, Form goal) {
    if (!goal || !op || !receipt_tick(c)) return 0;
    Proof licensed = law(c, op);
    if (!licensed) return 0;
    Form call = operand(c, goal, 3), z = half(c, operand(c, goal, 4));
    Form y = half(c, operand(c, call, 1));
    if (op == PRED) {
        if (named(c, y, "b0")) return USE(c, "natPred0", goal, licensed);
        return USE(c, "natPredSucc", goal, licensed, receipt_successor(c, z));
    }
    Form x = half(c, operand(c, half(c, call), 1));
    if (op == ADD) return USE(c, "natAddEq", goal, licensed, add(c, x, y));
    if (op == MUL) return USE(c, "natMulEq", goal, licensed, multiply(c, x, y));
    if (op == POW) return USE(c, "natPowEq", goal, licensed, exponentiate(c, x, y));
    if (op == SHL) return USE(c, "natShlEq", goal, licensed, shift_left(c, x, y, z));
    int cmp = order(c, half(c, x), half(c, y));
    if (op == BEQ && !cmp) return USE(c, "natBeqEq", goal, licensed);
    Form a = cmp > 0 ? y : x, b = cmp > 0 ? x : y;
    Proof gap = add(c, a, difference(c, half(c, b), half(c, a), 0));
    const char *rule = op == SUB ? (cmp < 0 ? "natSubLtEq" : "natSubGeEq") :
                       op == BEQ ? (cmp < 0 ? "natBeqLt" : "natBeqGt") :
                                   (cmp <= 0 ? "natBleLe" : "natBleGt");
    return USE(c, rule, goal, licensed, gap);
}

static Proof code_point(LeanClaim *c, Form x) {
    Form lower = receipt_binary(c, 0xd800), upper = receipt_binary(c, 0xdfff);
    if (order(c, half(c, x), half(c, lower)) < 0)
        return USE(c, "validCPLo", 0, add(c, x, difference(c, half(c, lower), half(c, x), 0)));
    Form end = receipt_binary(c, 0x110000);
    return USE(c, "validCPHi", 0, add(c, upper, difference(c, half(c, x), half(c, upper), 0)),
               add(c, x, difference(c, half(c, end), half(c, x), 0)));
}

static Proof chars(LeanClaim *c, Form cs, bool expand) {
    if (!cs || !receipt_tick(c)) return 0;
    if (named(c, cs, "cpCons")) {
        Proof head = code_point(c, half(c, cs)), tail = chars(c, operand(c, cs, 1), expand);
        return USE(c, expand ? "charListCons" : "validCPsCons", 0, head, tail);
    }
    if (!expand) return AX(c, "validCPsNil", 0);
    LeanKernel *k = c->k;
    Form ch = receipt_name(c, k->character), convert = receipt_name(c, k->char_of_nat);
    Form nil = receipt_name(c, k->nil_ctor), cons = receipt_name(c, k->cons);
    Form empty = FORM(c, "constant", nil, FORM(c, "cons", c->base, c->nil));
    Form list = FORM(c, "app", empty, FORM(c, "constant", ch, c->nil));
    return AX(c, "charListNil", FORM(c, "charListOf", ch, convert, nil, cons, cs, list));
}

Proof receipt_string(LeanClaim *c, Form goal, bool expand) {
    if (!goal || !receipt_tick(c)) return 0;
    Proof ready = law(c, NONE);
    Form cs = half(c, operand(c, goal, 3));
    return USE(c, expand ? "strLitExpand" : "strLitRefl", goal, ready, chars(c, cs, expand));
}
