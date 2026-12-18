/* Arithmetic and string certificates. The library supplies the equations
 * to prove for a particular operation. A name alone grants no permission
 * to reduce it. All binary calculations below build MM0 proofs. */
#include "lean_mm0.h"

static Form field(LeanClaim *c, Proof p, uint32_t i) {
    return operand(c, claim_of(c, p), i);
}

static Proof law(LeanClaim *, unsigned);
static Form operation_name(LeanClaim *, unsigned);
static Proof loop_law(LeanClaim *, Form, bool euclidean);

static Proof discharge(void *context, Form goal) {
    LeanClaim *c = context;
    if (!goal || !receipt_tick(c)) return 0;
    if (named(c, goal, "eq")) return receipt_judgment(c, goal);
    if (named(c, goal, "isStrNames")) return AX(c, "strNamesFixed", goal);
    if (named(c, goal, "isNatPred")) return law(c, PRED);
    if (named(c, goal, "isNatAdd")) return law(c, ADD);
    if (named(c, goal, "isNatSub")) return law(c, SUB);
    if (named(c, goal, "isNatMul")) return law(c, MUL);
    if (named(c, goal, "isNatBle")) return law(c, BLE);
    if (named(c, goal, "isNatBeq")) return law(c, BEQ);
    if (named(c, goal, "isNatDiv")) return law(c, DIV);
    if (named(c, goal, "isNatMod")) {
        Proof core = tc_memo_get(&c->witnesses, goal);
        if (core) return core;
        size_t end = c->history->laws[MOD_CORE].end;
        return law(c, end && end <= c->k->count && operand(c, goal, 2) == operation_name(c, MOD_CORE)
                        ? MOD_CORE : MOD);
    }
    if (named(c, goal, "isNatBitwise")) return loop_law(c, operand(c, goal, 5), false);
    if (named(c, goal, "isNatEager")) return tc_memo_get(&c->witnesses, goal);
    if (named(c, goal, "isBoolCond")) {
        Form args[9];
        for (uint32_t j = 0; j < 3; ++j) args[j] = variable(c, j+1);
        for (uint32_t j = 0; j < 6; ++j) args[j+3] = operand(c, goal, j);
        return mmb_derive(&c->graph, "mkBoolCond", args, 9, discharge, c);
    }
    if (named(c, goal, "isBoolBranch")) {
        Form args[13];
        for (uint32_t j = 0; j < 6; ++j) args[j] = variable(c, j+1);
        for (uint32_t j = 0; j < 7; ++j) args[j+6] = operand(c, goal, j);
        return mmb_derive(&c->graph, "mkBoolBranch", args, 13, discharge, c);
    }
    if (named(c, goal, "has") || named(c, goal, "natInduct")) return receipt_world(c, goal);
    return outside(c, "MMB literal premise");
}

static Form operation_name(LeanClaim *c, unsigned op) {
    size_t end = c->history->laws[op].end;
    if (!end || end > c->k->count) return outside(c, "MMB arithmetic prefix");
    return receipt_name(c, c->k->decls[end-1].name);
}

/* The Boolean eliminator returns a function on the witness reflected by
 * the test. Its two cases and type are checked by mkBoolBranch. */
static LeanTerm branch(LeanKernel *k, LeanTerm reflects) {
    const LeanDecl *b = lean_find(k, k->boolean);
    if (!b || width(k, b->ctors) != 2) return 0;
    bool first_false = part(k, b->ctors, 0) == k->no;
    LeanTerm boolean = mono(k, k->boolean), nat = mono(k, k->nat);
    LeanTerm ty = app2(k, reflects, var(k, 0), var(k, 1));
    LeanTerm yes = pi(k, app2(k, reflects, mono(k, k->yes), var(k, 2)), nat);
    LeanTerm no = pi(k, app2(k, reflects, mono(k, k->no), var(k, 3)), nat);
    LeanTerm motive = lam(k, boolean, pi(k, app2(k, reflects, var(k, 0), var(k, 5)), nat));
    LeanTerm rec = constant(k, lean_suffix(k, k->boolean, "rec"), LEAN_TUPLE(k, succ(k, k->zero)));
    LeanTerm cases = app3(k, rec, motive, var(k, first_false ? 0 : 1), var(k, first_false ? 1 : 0));
    LeanTerm body = app2(k, cases, var(k, 3), var(k, 2));
    return lam(k, k->prop, lam(k, boolean, lam(k, ty, lam(k, yes, lam(k, no, body)))));
}

/* In the order of the certified recursor telescope, y, hy, f, x, hf, h.
 * The application must prove x - y < f in precisely this context. */
static LeanTerm decrease(LeanKernel *k, LeanTerm reflects, LeanTerm lt, LeanTerm le) {
    LeanTerm nat = mono(k, k->nat), t = mono(k, k->yes);
    LeanTerm hy = app2(k, reflects, t, app2(k, lt, mono(k, k->nat_zero), var(k, 0)));
    LeanTerm hf = app2(k, lt, var(k, 0), app(k, mono(k, k->nat_succ), var(k, 1)));
    LeanTerm h = app2(k, reflects, t, app2(k, le, var(k, 4), var(k, 1)));
    LeanTerm lemma = mono(k, lean_name(k, "Nat.div_rec_fuel_lemma"));
    LeanTerm call = app3(k, lemma, var(k, 2), var(k, 5), var(k, 3));
    call = app3(k, call, var(k, 4), var(k, 0), var(k, 1));
    return lam(k, nat, lam(k, hy, lam(k, nat, lam(k, nat, lam(k, hf, lam(k, h, call))))));
}

/* Recover the decision witness from the admitted computation. All the
 * closed operands, including named candidates, must discharge the types
 * and open equations of the library theorem. */
static Proof division_law(LeanClaim *c, Form name, bool quotient) {
    LeanKernel *k = c->k;
    LeanTerm nat = mono(k, k->nat), one = app(k, mono(k, k->nat_succ), mono(k, k->nat_zero));
    LeanTerm g = extend(k, extend(k, k->nil, nat), nat);
    LeanTerm dec = app2(k, mono(k, lean_name(k, "Nat.decLe")), var(k, 1), var(k, 0));
    LeanTerm answer = result(k, lean_whnf(k, g, dec));
    uint32_t argc;
    if (!answer || lean_spine(k, answer, &argc) != mono(k, lean_name(k, "Decidable.intro")) || argc != 3)
        return outside(c, "MMB reflected comparison");
    LeanTerm reflects = mono(k, lean_name(k, "Bool.Reflects"));
    LeanTerm le = first(k, first(k, lean_arg(k, answer, 2)));
    LeanTerm lt = app2(k, constant(k, lean_name(k, "LT.lt"), LEAN_TUPLE(k, k->zero)),
                       nat, mono(k, lean_name(k, "instLTNat")));
    LeanTerm decLe = lam(k, nat, lam(k, nat, second(k, answer)));
    LeanTerm exprs[] = {
        reflects, branch(k, reflects), lt, le, app(k, decLe, one), decLe,
        mono(k, lean_name(k, "Nat.lt_succ_self")), decrease(k, reflects, lt, le),
        mono(k, lean_name(k, quotient ? "Nat.div.go" : "Nat.modCore.go"))
    };
    Form args[26];
    uint32_t n = 0;
    for (uint32_t j = 1; j <= 6; ++j) args[n++] = variable(c, j);
    args[n++] = c->world;
    args[n++] = receipt_name(c, k->nat);
    args[n++] = receipt_name(c, k->nat_zero);
    args[n++] = receipt_name(c, k->nat_succ);
    if (quotient) args[n++] = operation_name(c, ADD);
    args[n++] = operation_name(c, SUB);
    args[n++] = operation_name(c, BLE);
    args[n++] = receipt_name(c, k->boolean);
    args[n++] = receipt_name(c, k->yes);
    args[n++] = receipt_name(c, k->no);
    Form core = quotient ? name : receipt_name(c, lean_name(k, "Nat.modCore"));
    args[n++] = core;
    uint32_t first_expr = n;
    for (size_t j = 0; j < sizeof exprs / sizeof *exprs; ++j) {
        if (!exprs[j]) return outside(c, "MMB division witness");
        args[n++] = receipt_expr(c, exprs[j], k->nil, c->empty, (UINT64_C(1) << 6) - 1);
    }
    if (quotient || core == name || !c->history->laws[MOD_CORE].end) {
        Proof p = mmb_derive(&c->graph, quotient ? "mkNatDiv" : "mkNatModCore", args, n, discharge, c);
        if (!p || quotient || core == name) return p;
        cached(c, &c->witnesses, claim_of(c, p), p);
    }
    /* The wrapper separates zero and the less-than case before calling
     * the loop. It has its own two equations and uses the same branch. */
    const Form *e = args + first_expr;
    Form wrap[] = {variable(c, 1), variable(c, 2), variable(c, 3), c->world,
                   receipt_name(c, k->nat), receipt_name(c, k->nat_zero), receipt_name(c, k->nat_succ),
                   operation_name(c, BLE), receipt_name(c, k->boolean),
                   receipt_name(c, k->yes), receipt_name(c, k->no), core, name, e[0], e[1], e[3], e[5]};
    return mmb_derive(&c->graph, "mkNatModWrap", wrap, sizeof wrap/sizeof *wrap, discharge, c);
}

/* Both operations recurse on a pair. The Euclidean loop has no Boolean
 * function parameter, and uses the conditional only to establish eager. */
static Proof loop_law(LeanClaim *c, Form name, bool euclidean) {
    LeanKernel *k = c->k;
    LeanNatLoop w;
    const LeanDecl *op = k->count ? &k->decls[k->count-1] : NULL;
    if (!op || !(euclidean ? lean_gcd_witness(k, op, &w) : lean_bitwise_witness(k, op, &w)))
        return outside(c, "MMB recursion over a pair of naturals");
    LeanTerm reflects = mono(k, lean_name(k, "Bool.Reflects"));
    LeanTerm terms[] = {reflects, branch(k, reflects), w.cond, w.eager, w.lt, w.eq, w.decision,
                        w.initial, w.decrease, w.loop};
    Form nat = receipt_name(c, k->nat), boolean = receipt_name(c, k->boolean);
    Form yes = receipt_name(c, k->yes), no = receipt_name(c, k->no), beq = operation_name(c, BEQ);
    Form args[29], images[sizeof terms/sizeof *terms];
    uint32_t n = 0;
    for (uint32_t j = 1; j <= (euclidean ? 5u : 7u); ++j) args[n++] = variable(c, j);
    args[n++] = c->world;
    args[n++] = nat;
    args[n++] = receipt_name(c, k->nat_zero);
    args[n++] = receipt_name(c, k->nat_succ);
    args[n++] = operation_name(c, ADD);
    if (!euclidean) args[n++] = operation_name(c, DIV);
    args[n++] = operation_name(c, MOD);
    args[n++] = beq;
    args[n++] = boolean;
    args[n++] = yes;
    args[n++] = no;
    args[n++] = name;
    for (size_t j = 0; j < sizeof terms / sizeof *terms; ++j) {
        if (!terms[j]) return outside(c, "MMB recursive witness");
        /* Reserve the bound variables of both the loop and the branch. */
        LeanTerm term = receipt_zeta(c, k->nil, terms[j]);
        images[j] = receipt_expr(c, term, k->nil, c->empty, (UINT64_C(1) << 7)-1);
        if (!images[j]) return 0;
        if (!euclidean || j != 2) args[n++] = images[j];
    }
    Form eager[] = {variable(c, 1), c->world, nat, beq, boolean, yes, no, images[2], images[3]};
    Proof p = mmb_derive(&c->graph, "mkNatEagerBeq", eager, sizeof eager/sizeof *eager, discharge, c);
    if (!p) return 0;
    cached(c, &c->witnesses, claim_of(c, p), p);
    return mmb_derive(&c->graph, euclidean ? "mkNatGcd" : "mkNatBitwise", args, n, discharge, c);
}

Form receipt_law_goal(LeanClaim *c, unsigned op) {
    static const char *const claims[NAT_OPS] = {
        [PRED]="isNatPred", [ADD]="isNatAdd", [SUB]="isNatSub", [MUL]="isNatMul",
        [POW]="isNatPow", [SHL]="isNatShl", [BEQ]="isNatBeq", [BLE]="isNatBle",
        [DIV]="isNatDiv", [MOD]="isNatMod", [SHR]="isNatShr",
        [LAND]="isNatLand", [LOR]="isNatLor", [XOR]="isNatXor", [LOG2]="isNatLog2",
        [GCD]="isNatGcd", [MOD_CORE]="isNatMod"
    };
    LeanKernel *k = c->k;
    if (!op)
        return FORM(c, "isStrLit", c->world, receipt_name(c, k->string),
                    receipt_name(c, k->string_of_list), receipt_name(c, k->character),
                    receipt_name(c, k->char_of_nat), receipt_name(c, k->list),
                    receipt_name(c, k->nil_ctor), receipt_name(c, k->cons));
    if (op >= NAT_OPS || !claims[op]) return outside(c, "MMB natural operation");
    Form nat = receipt_name(c, k->nat), name = operation_name(c, op);
    if (op == BEQ || op == BLE)
        return FORM(c, claims[op], c->world, nat, name, receipt_name(c, k->boolean),
                    receipt_name(c, k->yes), receipt_name(c, k->no));
    return FORM(c, claims[op], c->world, nat, name);
}

static Proof operation_law(LeanClaim *c, unsigned op) {
    static const char *const names[] = {
        [PRED]="mkNatPred", [ADD]="mkNatAdd", [SUB]="mkNatSub", [MUL]="mkNatMul",
        [POW]="mkNatPow", [SHL]="mkNatShl", [BEQ]="mkNatBeq", [BLE]="mkNatBle", [SHR]="mkNatShr",
        [LAND]="mkNatLand", [LOR]="mkNatLor", [XOR]="mkNatXor"
    };
    LeanKernel *k = c->k;
    if (op == DIV || op == MOD || op == MOD_CORE)
        return division_law(c, operation_name(c, op), op == DIV);
    if (op == GCD) return loop_law(c, operation_name(c, op), true);
    if (op == LOG2) {
        LeanTerm cond, go;
        if (!lean_logarithm_witness(k, &k->decls[k->count-1], &cond, &go))
            return outside(c, "MMB logarithm recursion");
        Form args[] = {variable(c, 1), variable(c, 2), c->world, receipt_name(c, k->nat),
                       receipt_name(c, k->nat_zero), receipt_name(c, k->nat_succ),
                       operation_name(c, DIV), operation_name(c, BLE), receipt_name(c, k->boolean),
                       receipt_name(c, k->yes), receipt_name(c, k->no), operation_name(c, op),
                       receipt_expr(c, receipt_zeta(c, k->nil, cond), k->nil, c->empty, 7),
                       receipt_expr(c, receipt_zeta(c, k->nil, go), k->nil, c->empty, 3)};
        return mmb_derive(&c->graph, "mkNatLog2", args, sizeof args/sizeof *args, discharge, c);
    }
    if (op == LAND || op == LOR || op == XOR) {
        LeanTerm fn = k->decls[k->count-1].value;
        if (tag(k, fn) != L_APP || tag(k, first(k, fn)) != L_CONST)
            return outside(c, "MMB bitwise operator");
        Form args[] = {variable(c, 1), variable(c, 2), c->world, receipt_name(c, k->nat),
                       receipt_name(c, k->boolean), receipt_name(c, k->yes), receipt_name(c, k->no),
                       receipt_name(c, first(k, first(k, fn))), operation_name(c, op),
                       receipt_expr(c, second(k, fn), k->nil, c->empty, 3)};
        return mmb_derive(&c->graph, names[op], args, sizeof args/sizeof *args, discharge, c);
    }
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
    if (op == SHR) a[n++] = operation_name(c, DIV);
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
    lean_end_evaluation(k);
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
    lean_end_evaluation(k);
    l->graph = k->graph;
    k->graph = saved.graph;
    k->parameters = saved.parameters;
    k->count = saved.count;
    if (op) k->decls[l->end-1].arithmetic = op;
    l->active = false;
}

Proof receipt_law_proof(LeanClaim *c, unsigned op) {
    return op ? operation_law(c, op) : string_law(c);
}

static Proof law(LeanClaim *c, unsigned op) {
    if (op >= NAT_OPS) return outside(c, "MMB natural operation");
    if (c->laws[op]) return c->laws[op];
    Prefix saved;
    if (!enter(c, op, &saved)) return 0;
    Proof p = receipt_law(c, op);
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

static Form twice_plus(LeanClaim *c, Form x, bool low) {
    if (named(c, x, "b0")) return low ? receipt_binary(c, 1) : x;
    return positive(c, bit(c, half(c, x), low));
}

/* Read high bits first. The quotient and remainder are only witnesses.
 * The small checker needs a = b*q + r and r < b. */
static bool divide(LeanClaim *c, Form digits, Form b, Form *q, Form *r) {
    if (!receipt_tick(c)) return false;
    if (!digits) {
        *q = *r = CONST(c, "b0");
        return *r != 0;
    }
    if (!divide(c, half(c, digits), b, q, r)) return false;
    Form t = twice_plus(c, *r, odd(c, digits));
    bool take = order(c, half(c, t), b) >= 0;
    *q = twice_plus(c, *q, take);
    *r = take ? difference(c, half(c, t), b, 0) : t;
    return *q && *r;
}

static Proof div_mod(LeanClaim *c, Form a, Form b) {
    if (named(c, b, "b0")) return AX(c, "bDivMod0", FORM(c, "bDivMod", a, b, b, a));
    Form q, r;
    if (!divide(c, half(c, a), half(c, b), &q, &r)) return 0;
    Proof mul = multiply(c, b, q);
    Form gap = difference(c, half(c, b), half(c, r), 0);
    return USE(c, "bDivModPos", 0, mul, add(c, field(c, mul, 2), r), add(c, r, gap));
}

/* At each division the consecutive rows have opposite signs:
 * r0 = ±(u0*a - v0*b), r1 = ∓(u1*a - v1*b). Thus the unsigned
 * coefficients of r0 - q*r1 are obtained by addition. Only the two
 * exact divisions and the final Bezout identity appear in the proof. */
static Proof gcd_proof(LeanClaim *c, Form a, Form b) {
    Form zero = CONST(c, "b0"), one = receipt_binary(c, 1);
    if (a == zero) return AX(c, "bGcd0L", FORM(c, "bGcd", a, b, b));
    if (b == zero) return AX(c, "bGcd0R", FORM(c, "bGcd", a, b, a));
    Form r0 = a, r1 = b, u0 = one, v0 = zero, u1 = zero, v1 = one;
    bool left = true;
    while (r1 != zero) {
        Form q, r;
        if (!divide(c, half(c, r0), half(c, r1), &q, &r)) return 0;
        Form u = field(c, add(c, u0, field(c, multiply(c, q, u1), 2)), 2);
        Form v = field(c, add(c, v0, field(c, multiply(c, q, v1), 2)), 2);
        if (!u || !v) return 0;
        r0 = r1; r1 = r;
        u0 = u1; u1 = u;
        v0 = v1; v1 = v;
        left = !left;
    }
    Form qa, qb, r;
    if (!divide(c, half(c, a), half(c, r0), &qa, &r) || r != zero ||
        !divide(c, half(c, b), half(c, r0), &qb, &r) || r != zero)
        return outside(c, "MMB common divisor");
    Proof ua = multiply(c, u0, a), vb = multiply(c, v0, b);
    Proof gap = add(c, field(c, left ? vb : ua, 2), r0);
    return USE(c, left ? "bGcdBezoutL" : "bGcdBezoutR", FORM(c, "bGcd", a, b, r0),
               multiply(c, r0, qa), multiply(c, r0, qb), ua, vb, gap);
}

static Proof log_two(LeanClaim *c, Form x) {
    if (!receipt_tick(c) || !x) return 0;
    if (named(c, x, "p1")) return AX(c, "bLog2_1", 0);
    Proof rest = log_two(c, half(c, x));
    if (!rest) return 0;
    return USE(c, odd(c, x) ? "bLog2_I" : "bLog2_O", 0, rest,
               receipt_successor(c, field(c, rest, 1)));
}

static Proof drop_bits(LeanClaim *c, Form digits, Form count) {
    if (!receipt_tick(c) || !digits) return 0;
    if (named(c, count, "b0")) {
        Form x = positive(c, digits);
        return AX(c, "bShr0R", FORM(c, "bShr", x, count, x));
    }
    Form prev = difference(c, half(c, count), CONST(c, "p1"), 0);
    Proof rest = drop_bits(c, half(c, digits), prev);
    return rest ? USE(c, odd(c, digits) ? "bShrStepI" : "bShrStepO", 0,
                      receipt_successor(c, prev), rest) : 0;
}

/* Bound the proof by the input width even when the shift is enormous. */
static Proof shift_right(LeanClaim *c, Form x, Form y) {
    if (named(c, x, "b0")) return AX(c, "bShr0L", FORM(c, "bShr", x, y, x));
    if (named(c, y, "b0")) return AX(c, "bShr0R", FORM(c, "bShr", x, y, x));
    Proof logarithm = log_two(c, half(c, x));
    if (!logarithm) return 0;
    Form k = field(c, logarithm, 1);
    if (order(c, half(c, y), half(c, k)) > 0) {
        Form gap = difference(c, half(c, y), half(c, k), 0);
        return USE(c, "bShrHuge", 0, logarithm, add(c, k, gap));
    }
    return drop_bits(c, half(c, x), y);
}

static Proof select_bits(LeanClaim *c, Form pick, Form x) {
    bool keep = named(c, pick, "bt");
    Form result = keep ? x : CONST(c, "b0");
    return AX(c, keep ? "bSelT" : "bSelF", FORM(c, "bSel", pick, x, result));
}

/* The four truth table entries index a single recursion. When one
 * operand ends the remaining bits are either copied or all zero. */
static Proof bitwise(LeanClaim *c, const Form table[4], Form a, Form b) {
    if (!receipt_tick(c) || !a || !b) return 0;
    Form x = half(c, a), y = half(c, b);
    if (!x || !y) {
        Proof pick = select_bits(c, table[x ? 2 : 1], x ? a : b);
        Form goal = FORM(c, "bBitwise", table[1], table[2], table[3], a, b, field(c, pick, 2));
        return USE(c, x ? "bBw0R" : "bBw0L", goal, pick);
    }
    Form u = half(c, x), v = half(c, y);
    unsigned digit = 2u * odd(c, x) + odd(c, y);
    Proof prefix = 0;
    Form high = CONST(c, "b0");
    const char *rule;
    if (u && v) {
        static const char *const names[] = {"bBwOO", "bBwOI", "bBwIO", "bBwII"};
        rule = names[digit];
        prefix = bitwise(c, table, positive(c, u), positive(c, v));
        high = field(c, prefix, 5);
    } else if (u || v) {
        rule = u ? (odd(c, x) ? "bBwI1" : "bBwO1") : (odd(c, y) ? "bBw1I" : "bBw1O");
        prefix = select_bits(c, table[u ? 2 : 1], positive(c, u ? u : v));
        high = field(c, prefix, 2);
    } else rule = "bBw11";
    if (!high) return 0;
    Form low = table[digit];
    bool set = named(c, low, "bt");
    Form answer = twice_plus(c, high, set);
    const char *step = half(c, high) ? (set ? "bBitStepPT" : "bBitStepPF") :
                                       (set ? "bBitStep0T" : "bBitStep0F");
    Proof last = AX(c, step, FORM(c, "bBitStep", high, low, answer));
    Form goal = FORM(c, "bBitwise", table[1], table[2], table[3], a, b, answer);
    return prefix ? USE(c, rule, goal, prefix, last) : USE(c, rule, goal, last);
}

Proof receipt_arithmetic(LeanClaim *c, unsigned op, Form goal) {
    if (!goal || !op || !receipt_tick(c)) return 0;
    Proof licensed = law(c, op);
    if (!licensed) return 0;
    Form call = operand(c, goal, 3), z = half(c, operand(c, goal, 4));
    Form y = half(c, operand(c, call, 1));
    if (op == LOG2) {
        Proof bits = named(c, y, "b0") ? AX(c, "bLog2_0", 0) : log_two(c, half(c, y));
        return USE(c, "natLog2Eq", goal, licensed, bits);
    }
    if (op == PRED) {
        if (named(c, y, "b0")) return USE(c, "natPred0", goal, licensed);
        return USE(c, "natPredSucc", goal, licensed, receipt_successor(c, z));
    }
    Form x = half(c, operand(c, half(c, call), 1));
    if (op == ADD) return USE(c, "natAddEq", goal, licensed, add(c, x, y));
    if (op == MUL) return USE(c, "natMulEq", goal, licensed, multiply(c, x, y));
    if (op == POW) return USE(c, "natPowEq", goal, licensed, exponentiate(c, x, y));
    if (op == SHL) return USE(c, "natShlEq", goal, licensed, shift_left(c, x, y, z));
    if (op == SHR) return USE(c, "natShrEq", goal, licensed, shift_right(c, x, y));
    if (op == GCD) return USE(c, "natGcdEq", goal, licensed, gcd_proof(c, x, y));
    if (op == DIV || op == MOD || op == MOD_CORE)
        return USE(c, op == DIV ? "natDivEq" : "natModEq", goal, licensed, div_mod(c, x, y));
    if (op == LAND || op == LOR || op == XOR) {
        Form t = CONST(c, "bt"), f = CONST(c, "bf");
        Form table[] = {f, op == LAND ? f : t, op == LAND ? f : t, op == XOR ? f : t};
        const char *rule = op == LAND ? "natLandEq" : op == LOR ? "natLorEq" : "natXorEq";
        return USE(c, rule, goal, licensed, bitwise(c, table, x, y));
    }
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
