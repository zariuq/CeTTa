/* Numerals, Unicode strings and evaluation by admitted equations.
 * A name suggests a candidate. The two open recursion equations (four
 * for comparisons) must hold before any literal shortcut can use it. */
#include "lean_kernel.h"
#include "lean_arithmetic.h"
#include "utf8.h"
#include <string.h>

static const char *const operations[] = {
    NULL, "pred", "add", "sub", "mul", "pow", "shiftLeft", "beq", "ble",
    "div", "mod", "shiftRight", "land", "lor", "xor"
};

static bool declared(LeanKernel *k, LeanTerm name, LeanTerm type) {
    const LeanDecl *d = lean_find(k, name);
    return d && d->params == k->nil && d->type == type;
}

static bool naturals(LeanKernel *k) {
    const LeanDecl *d = lean_find(k, k->nat);
    if (!d || d->kind != LD_FAMILY || d->params != k->nil ||
        d->type != sort(k, succ(k, k->zero)) || width(k, d->ctors) != 2 ||
        part(k, d->ctors, 0) != k->nat_zero || part(k, d->ctors, 1) != k->nat_succ) return false;
    LeanTerm n = mono(k, k->nat);
    return declared(k, k->nat_zero, n) && declared(k, k->nat_succ, arrow(k, n, n));
}

static bool strings(LeanKernel *k) {
    LeanTerm type = sort(k, succ(k, k->zero)), c = mono(k, k->character);
    if (!declared(k, k->character, type) ||
        !declared(k, k->char_of_nat, arrow(k, mono(k, k->nat), c)) ||
        !declared(k, k->string, type)) return false;
    LeanTerm levels = LEAN_TUPLE(k, k->zero);
    LeanTerm chars = app(k, constant(k, k->list, levels), c);
    if (!declared(k, k->string_of_list, arrow(k, chars, mono(k, k->string)))) return false;
    /* A string uses List at universe zero. Only that instance and its
     * two constructors at Char occur in the expansion. */
    for (unsigned i = 0; i < 2; ++i) {
        const LeanDecl *d = lean_find(k, i ? k->cons : k->nil_ctor);
        if (!d || width(k, d->params) != 1) return false;
        LeanTerm ty = lean_instantiate(k, d->type, d->params, levels);
        LeanTerm rhs = i ? arrow(k, c, arrow(k, chars, chars)) : chars;
        if (tag(k, ty) != L_PI || domain(k, ty) != type || lean_open(k, ty, c) != rhs) return false;
    }
    return true;
}

LeanTerm lean_literal_type(LeanKernel *k, LeanTerm source) {
    if (!naturals(k)) return 0;
    if (tag(k, source) == L_NAT) return mono(k, k->nat);
    return tag(k, source) == L_STRING && strings(k) ? mono(k, k->string) : 0;
}

static LeanTerm numeral(LeanKernel *k, uint32_t i) {
    return LEAN_NODE(k, L_NAT, small(k, i));
}

static LeanTerm characters(LeanKernel *k, LeanTerm value) {
    LeanTerm u = LEAN_TUPLE(k, k->zero), c = mono(k, k->character);
    LeanTerm xs = app(k, constant(k, k->nil_ctor, u), c);
    LeanTerm cons = app(k, constant(k, k->cons, u), c);
    LeanTerm of_nat = mono(k, k->char_of_nat);
    size_t n;
    const uint8_t *s = (const uint8_t *)tc_bytes(k->terms, value, &n);
    while (n) {
        if (!lean_tick(k)) return 0;
        size_t pos = n - 1;
        while (pos && (s[pos] & 0xc0) == 0x80) --pos;
        uint32_t scalar, bytes;
        if (!cetta_utf8_decode_one(s, n, pos, &scalar, &bytes) || bytes != n-pos) return 0;
        xs = app2(k, cons, app(k, of_nat, numeral(k, scalar)), xs);
        n = pos;
    }
    return app(k, mono(k, k->string_of_list), xs);
}

bool lean_decode_nat(LeanKernel *k, LeanTerm x, CettaBigInteger *out) {
    if (x == mono(k, k->nat_zero)) return cetta_big_set_i64(out, 0);
    if (tag(k, x) != L_NAT) return false;
    LeanTerm n = first(k, x);
    if (tc_kind(k->terms, n) == TC_INTEGER) return cetta_big_set_i64(out, tc_value(k->terms, n));
    if (tc_kind(k->terms, n) != TC_BIG_INTEGER) return false;
    size_t length;
    const char *digits = tc_bytes(k->terms, n, &length);
    char *text = malloc(length+1);
    if (!text) return lean_fail(k, LEAN_RESOURCE, "literal");
    memcpy(text, digits, length);
    text[length] = 0;
    bool ok = cetta_big_set_text(out, text);
    free(text);
    return ok;
}

static LeanTerm encode(LeanKernel *k, const CettaBigInteger *n) {
    int64_t i;
    if (cetta_big_fits_i64(n, &i)) return LEAN_NODE(k, L_NAT, tc_integer(k->terms, i));
    char *digits = cetta_big_text(n);
    if (!digits) { lean_fail(k, LEAN_RESOURCE, "literal"); return 0; }
    LeanTerm value = LEAN_NODE(k, L_NAT, tc_number(k->terms, digits, strlen(digits)));
    free(digits);
    return value;
}

static LeanTerm operation(LeanKernel *k, unsigned code) {
    LeanTerm name = lean_suffix(k, k->nat, operations[code]);
    const LeanDecl *d = lean_find(k, name);
    return d && d->arithmetic == code ? mono(k, name) : 0;
}

static LeanTerm named(LeanKernel *k, const char *name) {
    return mono(k, lean_name(k, name));
}

static bool equation(LeanKernel *k, LeanTerm ctx, LeanTerm lhs, LeanTerm rhs, LeanTerm type) {
    return lean_check(k, ctx, lhs, type) && lean_check(k, ctx, rhs, type) &&
           lean_compare(k, ctx, lhs, rhs);
}

/* Find a lookup on a family F A, with any preceding parameters.
 *
 *   get (cons x xs) zero     = x
 *   get (cons x xs) (succ i) = get xs i
 *
 * Check both equations on variables, at the declaration's own universe
 * parameter. No equation about empty input is required. Neither the name
 * of the family nor that of the operation participates in the test. */
void lean_recognize_lookup(LeanKernel *k, LeanDecl *d) {
    if (width(k, d->params) > 1 || tag(k, d->type) != L_PI) return;
    LeanTerm t = d->type;
    uint32_t arity = 0;
    while (tag(k, t) == L_PI) { t = body_of(k, t); ++arity; }
    if (arity < 3 || tag(k, t) != L_VAR) return;
    LeanTerm ctx = k->nil;
    t = d->type;
    for (uint32_t j = 0; j < arity-2; ++j) {
        ctx = extend(k, ctx, domain(k, t));
        t = body_of(k, t);
    }
    LeanTerm seq = domain(k, t), rest = body_of(k, t);
    if (tag(k, seq) != L_APP || tag(k, first(k, seq)) != L_CONST ||
        tag(k, second(k, seq)) != L_VAR || domain(k, rest) != mono(k, k->nat)) return;
    LeanTerm a = second(k, seq);
    const LeanDecl *family = lean_find(k, first(k, first(k, seq)));
    if (!family || family->kind != LD_FAMILY || family->num_params != 1 || family->indices ||
        body_of(k, rest) != lift(k, a, 2) || !naturals(k)) return;
    LeanTerm levels = d->params == k->nil ? k->nil :
        LEAN_TUPLE(k, LEAN_NODE(k, L_PARAM, part(k, d->params, 0)));
    LeanTerm get = constant(k, d->name, levels);
    for (uint32_t j = arity; j > 2; --j) get = app(k, get, var(k, j));
    LeanTerm nat = mono(k, k->nat);
    ctx = extend(k, extend(k, extend(k, ctx, a), lift(k, seq, 1)), nat);
    LeanTerm result_type = lift(k, a, 3);
    LeanTerm x = var(k, 2), xs = var(k, 1), i = var(k, 0);
    LeanTerm zero = mono(k, k->nat_zero), next = app(k, mono(k, k->nat_succ), i);
    for (uint32_t j = 0; j < width(k, family->ctors); ++j) {
        const LeanDecl *c = lean_find(k, part(k, family->ctors, j));
        if (!c || c->fields != 2 || c->num_params != 1) continue;
        LeanTerm cons = constant(k, c->name, second(k, first(k, seq)));
        LeanTerm node = app3(k, cons, result_type, x, xs);
        if (equation(k, ctx, app2(k, get, node, zero), x, result_type) &&
            equation(k, ctx, app2(k, get, node, next), app2(k, get, xs, i), result_type)) {
            d->lookup.constructor = c->name;
            d->lookup.arity = arity;
            return;
        }
    }
}

static LeanTerm conditional(LeanKernel *k, bool dependent, LeanTerm prop, LeanTerm decision,
                            LeanTerm yes, LeanTerm no) {
    LeanTerm u = LEAN_TUPLE(k, succ(k, k->zero));
    LeanTerm c = constant(k, lean_name(k, dependent ? "dite" : "ite"), u);
    return app2(k, app3(k, c, mono(k, k->nat), prop, decision), yes, no);
}

/* Check both branches on variables. In the dependent case the witness
 * given to the selected branch is the one carried by the decision. */
static bool conditionals(LeanKernel *k, bool dependent) {
    LeanTerm n = mono(k, k->nat), reflects = named(k, "Bool.Reflects");
    LeanTerm neg = named(k, "Not"), intro = named(k, "Decidable.intro");
    LeanTerm g = extend(k, k->nil, k->prop);
    g = extend(k, g, dependent ? arrow(k, var(k, 0), n) : n);
    g = extend(k, g, dependent ? arrow(k, app(k, neg, var(k, 1)), n) : n);
    for (unsigned choice = 0; choice < 2; ++choice) {
        LeanTerm b = mono(k, choice ? k->yes : k->no);
        LeanTerm p = var(k, 2), htype = app2(k, reflects, b, p);
        if (!equation(k, g, htype, choice ? p : app(k, neg, p), k->prop)) return false;
        LeanTerm h = var(k, 0), dec = app3(k, intro, var(k, 3), b, h);
        LeanTerm t = var(k, 2), e = var(k, 1), taken = choice ? t : e;
        LeanTerm test = conditional(k, dependent, var(k, 3), dec, t, e);
        if (!equation(k, extend(k, g, htype), test, dependent ? app(k, taken, h) : taken, n))
            return false;
    }
    return true;
}

static LeanTerm le(LeanKernel *k, LeanTerm x, LeanTerm y) {
    LeanTerm relation = constant(k, lean_name(k, "LE.le"), LEAN_TUPLE(k, k->zero));
    return app2(k, app2(k, relation, mono(k, k->nat), named(k, "instLENat")), x, y);
}

static LeanTerm if_le(LeanKernel *k, LeanTerm x, LeanTerm y, LeanTerm yes, LeanTerm no) {
    LeanTerm prop = le(k, x, y), test = app2(k, named(k, "Nat.decLe"), x, y);
    return conditional(k, true, prop, test, lam(k, prop, yes),
                       lam(k, app(k, named(k, "Not"), prop), lift(k, no, 1)));
}

static LeanTerm equality(LeanKernel *k, LeanTerm type, LeanTerm x, LeanTerm y) {
    LeanTerm eq = constant(k, k->eq, LEAN_TUPLE(k, succ(k, k->zero)));
    return app3(k, eq, type, x, y);
}

static bool decision_nat(LeanKernel *k, LeanTerm ctx, LeanTerm x, LeanTerm y, unsigned op) {
    LeanTerm test = operation(k, op);
    if (!test) return false;
    LeanTerm p = op == BLE ? le(k, x, y) : equality(k, mono(k, k->nat), x, y);
    LeanTerm b = app2(k, test, x, y);
    LeanTerm decision = app2(k, named(k, op == BLE ? "Nat.decLe" : "Nat.decEq"), x, y);
    LeanTerm d = result(k, lean_whnf(k, ctx, decision));
    uint32_t argc;
    if (!d || lean_spine(k, d, &argc) != named(k, "Decidable.intro") || argc != 3) return false;
    LeanTerm proof = second(k, d), intro = app3(k, named(k, "Decidable.intro"), p, b, proof);
    return lean_check(k, ctx, proof, app2(k, named(k, "Bool.Reflects"), b, p)) &&
           equation(k, ctx, decision, intro, app(k, named(k, "Decidable"), p));
}

/* Both operations recurse on a strictly positive budget. The input first
 * supplies succ x units. Each recursive call subtracts y >= 1 from x,
 * consuming one unit, so the zero-budget branch is unreachable. */
static bool division(LeanKernel *k, LeanTerm f, bool mod) {
    LeanTerm sub = operation(k, SUB);
    if (!sub || !conditionals(k, true) || (mod && !conditionals(k, false))) return false;
    LeanTerm n = mono(k, k->nat), z = mono(k, k->nat_zero), s = mono(k, k->nat_succ);
    LeanTerm one = app(k, s, z);
    LeanTerm go = named(k, mod ? "Nat.modCore.go" : "Nat.div.go");
    LeanTerm gt = pi(k, n, pi(k, le(k, one, var(k, 0)),
        pi(k, n, pi(k, n, arrow(k, le(k, app(k, s, var(k, 0)), var(k, 1)), n)))));
    if (!lean_check(k, k->nil, go, gt)) return false;
    LeanTerm g = extend(k, k->nil, n);
    if (mod && !equation(k, g, app2(k, f, z, var(k, 0)), z, n)) return false;
    g = extend(k, g, n);
    LeanTerm x = var(k, 1), y = var(k, 0);
    if (!decision_nat(k, g, x, y, BLE)) return false;
    LeanTerm top = mod ? app(k, s, x) : x;
    LeanTerm a = lift(k, top, 1);
    LeanTerm start = app3(k, go, var(k, 1), var(k, 0), app(k, s, a));
    start = app2(k, start, a, app(k, named(k, "Nat.lt_succ_self"), a));
    LeanTerm rhs = if_le(k, one, y, start, mod ? top : z);
    if (mod) rhs = conditional(k, false, le(k, y, top),
                               app2(k, named(k, "Nat.decLe"), y, top), rhs, top);
    if (!equation(k, g, app2(k, f, top, y), rhs, n)) return false;

    /* x, y, hy : 1 <= y, fuel, h : succ x <= succ fuel */
    g = extend(k, extend(k, g, le(k, one, y)), n);
    g = extend(k, g, le(k, app(k, s, var(k, 3)), app(k, s, var(k, 0))));
    x = var(k, 4);
    y = var(k, 3);
    LeanTerm lhs = app2(k, app3(k, go, y, var(k, 2), app(k, s, var(k, 1))), x, var(k, 0));
    /* Inside the positive branch the innermost binder carries y <= x. */
    LeanTerm step = named(k, "Nat.div_rec_fuel_lemma");
    step = app3(k, step, var(k, 5), var(k, 4), var(k, 2));
    step = app3(k, step, var(k, 3), var(k, 0), var(k, 1));
    LeanTerm call = app3(k, go, var(k, 4), var(k, 3), var(k, 2));
    call = app2(k, call, app2(k, sub, var(k, 5), var(k, 4)), step);
    rhs = if_le(k, y, x, mod ? call : app(k, s, call), mod ? x : z);
    return equation(k, g, lhs, rhs, n);
}

static LeanTerm if_bool(LeanKernel *k, LeanTerm b, LeanTerm yes, LeanTerm no) {
    LeanTerm t = mono(k, k->yes);
    return conditional(k, false, equality(k, mono(k, k->boolean), b, t),
                       app2(k, named(k, "Bool.decEq"), b, t), yes, no);
}

/* Inspect the recursion once on a symbolic input and once on symbolic
 * successor fuel. The step must be F a (fun y _ => go fuel y _). This
 * leaves F to be checked with an arbitrary induction hypothesis, without
 * assuming that a recursive call computes like the outer fixpoint. */
static bool fuel_recursion(LeanKernel *k, LeanTerm fixed) {
    if (tc_locally_closed(k->terms, fixed) != TC_DECIDED_ADMITTED) return false;
    LeanTerm a = var(k, 0), n = mono(k, k->nat), s = mono(k, k->nat_succ);
    LeanTerm type = lean_arg(k, fixed, 3), measure = lean_arg(k, fixed, 1);
    LeanTerm f = second(k, fixed), call = app(k, fixed, a);
    LeanTerm start = lean_unfold(k, call);
    uint32_t argc;
    LeanTerm head = lean_spine(k, start, &argc);
    if (argc != 7 || tag(k, head) != L_CONST || lean_arg(k, start, 1) != a) return false;
    LeanTerm go = first(k, first(k, first(k, start)));
    for (unsigned i = 0; i < 4; ++i)
        if (lean_arg(k, go, i) != lean_arg(k, fixed, i)) return false;
    LeanTerm fuel = lean_arg(k, start, 2), g = extend(k, k->nil, type);
    LeanTerm size = app(k, measure, a);
    if (tag(k, fuel) != L_APP || !lean_check(k, g, size, n) ||
        !equation(k, g, second(k, fuel), app(k, s, size), n)) return false;
    LeanTerm pf = result(k, lean_infer(k, g, second(k, start)));
    if (!pf || !lean_check(k, g, pf, k->prop)) return false;
    LeanTerm eager = first(k, fuel), t = var(k, 0);
    g = extend(k, k->nil, n);
    if (tc_locally_closed(k->terms, eager) != TC_DECIDED_ADMITTED ||
        !equation(k, g, app(k, eager, t), if_bool(k, app2(k, operation(k, BEQ), t, t), t, t), n))
        return false;
    LeanTerm rec = lean_unfold(k, app(k, go, t));
    LeanTerm step = result(k, lean_whnf(k, g, app(k, go, app(k, s, t))));
    if (!rec || tag(k, step) != L_LAM || domain(k, step) != type) return false;
    step = body_of(k, step);
    if (tag(k, step) != L_LAM || !lean_check(k, extend(k, g, type), domain(k, step), k->prop))
        return false;
    LeanTerm rhs = body_of(k, step);
    if (tag(k, rhs) != L_APP || first(k, rhs) != app(k, f, var(k, 1))) return false;
    LeanTerm ih = second(k, rhs);
    if (tag(k, ih) != L_LAM || tag(k, body_of(k, ih)) != L_LAM) return false;
    LeanTerm next = body_of(k, body_of(k, ih));
    return tag(k, next) == L_APP && first(k, next) == app(k, lift(k, rec, 4), var(k, 1));
}

static LeanTerm decreasing(LeanKernel *k) {
    /* A private theorem can be qualified by its module. Its type is
     * checked at the application, like any other proof argument. */
    const char *names[] = {"_proof_1", "_unary", "bitwise", "Nat"};
    LeanTerm parts[4];
    for (unsigned i = 0; i < 4; ++i) parts[i] = tc_string(k->terms, names[i], strlen(names[i]));
    for (size_t i = k->count; i; --i) {
        const LeanDecl *d = &k->decls[i-1];
        if (d->kind != LD_THM || d->params != k->nil) continue;
        LeanTerm p = d->name;
        unsigned j = 0;
        while (j < 4 && tag(k, p) == L_NAME && second(k, p) == parts[j]) { p = first(k, p); ++j; }
        if (j == 4) return mono(k, d->name);
    }
    return 0;
}

static bool bitwise(LeanKernel *k, const LeanDecl *d, unsigned op) {
    LeanTerm div = operation(k, DIV), mod = operation(k, MOD), add = operation(k, ADD);
    LeanTerm beq = operation(k, BEQ), decrease = decreasing(k);
    if (!div || !mod || !add || !beq || !decrease || tag(k, d->value) != L_APP ||
        first(k, d->value) != named(k, "Nat.bitwise")) return false;
    LeanTerm n = mono(k, k->nat), b = mono(k, k->boolean), combine = second(k, d->value);
    LeanTerm yes = mono(k, k->yes), no = mono(k, k->no), x = var(k, 1), y = var(k, 0);
    LeanTerm g = extend(k, extend(k, k->nil, n), n);
    if (!conditionals(k, false) || !conditionals(k, true) || !decision_nat(k, g, x, y, BEQ) ||
        !equation(k, g, if_bool(k, yes, x, y), x, n) || !equation(k, g, if_bool(k, no, x, y), y, n))
        return false;
    for (unsigned i = 0; i < 4; ++i) {
        bool value = op == LAND ? i == 3 : op == LOR ? i != 0 : i == 1 || i == 2;
        LeanTerm e = app2(k, combine, i & 2 ? yes : no, i & 1 ? yes : no);
        if (!equation(k, k->nil, e, value ? yes : no, b)) return false;
    }
    LeanTerm term = lean_unfold(k, app2(k, d->value, x, y));
    LeanTerm fixed = lean_unfold(k, term);
    uint32_t argc;
    LeanTerm head = lean_spine(k, fixed, &argc);
    if (argc != 5 || tag(k, head) != L_CONST || first(k, head) != lean_name(k, "WellFounded.Nat.fix") ||
        !fuel_recursion(k, first(k, fixed))) return false;
    LeanTerm pair = second(k, fixed), pack = lam(k, n, lam(k, n, pair));
    if (!equation(k, g, app(k, lean_arg(k, fixed, 2), pair), x, n)) return false;
    LeanTerm f = lean_arg(k, fixed, 1), body = app(k, f, pair);
    LeanProof ty = lean_expose(k, lean_infer(k, g, body), L_PI);
    if (!ty) return false;
    g = extend(k, g, domain(k, result(k, ty)));
    LeanTerm lhs = app(k, lift(k, body, 1), var(k, 0));
    x = var(k, 2);
    y = var(k, 1);
    LeanTerm zero = numeral(k, 0), one = numeral(k, 1), two = numeral(k, 2);
    LeanTerm px = equality(k, n, x, zero), dx = app2(k, named(k, "Nat.decEq"), x, zero);
    LeanTerm base = if_bool(k, app2(k, combine, no, yes), y, zero);
    /* In the nonzero branch, x, y, ih, hx are all in scope. */
    x = var(k, 3);
    y = var(k, 2);
    LeanTerm next = app2(k, pack, app2(k, div, x, two), app2(k, div, y, two));
    LeanTerm r = app2(k, var(k, 1), next, app3(k, decrease, x, y, var(k, 0)));
    LeanTerm twice = app2(k, add, r, r);
    LeanTerm low = app2(k, combine, app2(k, beq, app2(k, mod, x, two), one),
                         app2(k, beq, app2(k, mod, y, two), one));
    LeanTerm step = if_bool(k, low, app2(k, add, twice, one), twice);
    LeanTerm py = equality(k, n, y, zero), dy = app2(k, named(k, "Nat.decEq"), y, zero);
    LeanTerm rest = conditional(k, false, py, dy, if_bool(k, app2(k, combine, yes, no), x, zero), step);
    LeanTerm rhs = conditional(k, true, px, dx, lam(k, px, lift(k, base, 1)),
                               lam(k, app(k, named(k, "Not"), px), rest));
    return equation(k, g, lhs, rhs, n);
}

/* A repeated scaling need not use base two. A single observation
 * suggests a factor for multiplication. For division, inspect closed
 * arguments during head reduction, before overloaded division unfolds.
 * Only the two open equations authorize the optimization. */
static bool scaling(LeanKernel *k, LeanDecl *d, unsigned op, LeanTerm g, LeanTerm f,
                    LeanTerm x, LeanTerm y, LeanTerm input) {
    LeanTerm scale = operation(k, op == SHL ? MUL : DIV);
    if (!scale) return false;
    LeanTerm factor = 0;
    if (op == SHL) {
        LeanTerm unit = numeral(k, 1);
        factor = result(k, lean_whnf(k, k->nil, app2(k, f, unit, unit)));
    } else {
        LeanTerm t = input;
        while (t && lean_tick(k)) {
            if (tag(k, t) == L_APP && tag(k, first(k, t)) == L_APP &&
                tc_locally_closed(k->terms, second(k,t)) == TC_DECIDED_ADMITTED) {
                factor = result(k, lean_whnf(k, k->nil, second(k,t)));
                if (tag(k, factor) == L_NAT || factor == mono(k, k->nat_zero)) break;
            }
            t = result(k, lean_head_step(k, g, t, true, NULL));
        }
    }
    if (factor == mono(k, k->nat_zero)) factor = numeral(k, 0);
    if (tag(k, factor) != L_NAT) return false;
    LeanTerm rhs = op == SHL ? app2(k, f, app2(k, scale, factor, x), y)
                             : app2(k, scale, app2(k, f, x, y), factor);
    if (!equation(k, g, input, rhs, mono(k, k->nat))) return false;
    if (factor != numeral(k, 2)) d->radix = factor;
    return true;
}

static bool equations(LeanKernel *k, LeanDecl *d, unsigned op) {
    LeanTerm n = mono(k, k->nat), zero = mono(k, k->nat_zero), s = mono(k, k->nat_succ);
    LeanTerm one = extend(k, k->nil, n), two = extend(k, one, n);
    LeanTerm x = var(k, 1), y = var(k, 0), sx = app(k, s, x), sy = app(k, s, y);
    LeanTerm f = mono(k, d->name);
    if (op == PRED)
        return d->type == arrow(k, n, n) &&
            lean_compare(k, k->nil, app(k, f, zero), numeral(k, 0)) &&
            lean_compare(k, one, app(k, f, sy), y);
    bool comparison = op == BEQ || op == BLE;
    LeanTerm ret = comparison ? mono(k, k->boolean) : n;
    if (d->type != arrow(k, n, arrow(k, n, ret))) return false;
    LeanTerm rec = app2(k, f, x, y);
    if (comparison) {
        if (!declared(k, k->yes, ret) || !declared(k, k->no, ret)) return false;
        LeanTerm yes = mono(k, k->yes), no = mono(k, k->no);
        return lean_compare(k, k->nil, app2(k, f, zero, zero), yes) &&
               lean_compare(k, one, app2(k, f, zero, sy), op == BLE ? yes : no) &&
               lean_compare(k, one, app2(k, f, sy, zero), no) &&
               lean_compare(k, two, app2(k, f, sx, sy), rec);
    }
    LeanTerm base = y, next = 0;
    switch (op) {
    case ADD: next = app(k, s, rec); break;
    case SUB:
        if (!operation(k, PRED)) return false;
        next = app(k, operation(k, PRED), rec);
        break;
    case MUL:
        if (!operation(k, ADD)) return false;
        base = numeral(k, 0);
        next = app2(k, operation(k, ADD), rec, x);
        break;
    case POW:
        if (!operation(k, MUL)) return false;
        base = numeral(k, 1);
        next = app2(k, operation(k, MUL), rec, x);
        break;
    case SHL: case SHR:
        return equation(k, one, app2(k, f, y, zero), y, n) &&
               scaling(k, d, op, two, f, x, y, app2(k, f, x, sy));
    case DIV: case MOD: return division(k, f, op == MOD);
    case LAND: case LOR: case XOR: return bitwise(k, d, op);
    default: return false;
    }
    return lean_compare(k, one, app2(k, f, y, zero), base) &&
           lean_compare(k, two, app2(k, f, x, sy), next);
}

void lean_recognize_arithmetic(LeanKernel *k, LeanDecl *d) {
    if (d->params != k->nil || first(k, d->name) != k->nat) return;
    for (unsigned i = PRED; i < sizeof operations / sizeof *operations; ++i)
        if (d->name == lean_suffix(k, k->nat, operations[i]) && naturals(k) &&
            equations(k, d, i)) d->arithmetic = i;
}

bool lean_natural_operation(LeanKernel *k, const LeanDecl *d, uint32_t n) {
    if (d->name == k->nat_succ && d->kind == LD_CTOR) return n == 1 && naturals(k);
    return d->arithmetic && n == (d->arithmetic == PRED ? 1u : 2u);
}

bool lean_is_addition(LeanKernel *k, LeanTerm term) {
    if (tag(k, term) != L_APP || tag(k, first(k, term)) != L_APP) return false;
    LeanTerm f = first(k, first(k, term));
    if (tag(k, f) != L_CONST || second(k, f) != k->nil) return false;
    const LeanDecl *d = lean_find(k, first(k, f));
    return d && d->arithmetic == ADD;
}

/* Charge the output before constructing a power or a shifted numeral.
 * Equal enormous expressions can still close directly by reflexivity. */
static bool output_fits(LeanKernel *k, uint64_t bits, uint64_t scale, uint64_t extra) {
    if (extra > k->remaining || (scale && bits > (k->remaining-extra)/scale))
        return lean_fail(k, LEAN_RESOURCE, "literal work");
    uint64_t cost = bits * scale + extra;
    k->remaining -= cost;
    k->work += cost;
    return true;
}

LeanTerm lean_natural_reduce(LeanKernel *k, LeanTerm source, bool expand) {
    if (expand && tag(k, source) == L_STRING)
        return lean_literal_type(k, source) ? characters(k, first(k, source)) : 0;
    CettaBigInteger x, y, z, one;
    cetta_big_init(&x);
    cetta_big_init(&y);
    cetta_big_init(&z);
    cetta_big_init(&one);
    LeanTerm out = 0;
    if (expand) {
        if (tag(k, source) != L_NAT || !naturals(k) || !lean_decode_nat(k, source, &x)) goto done;
        if (!cetta_big_sign(&x)) out = mono(k, k->nat_zero);
        else if (cetta_big_set_i64(&one, 1) && cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, &z, &x, &one))
            out = app(k, mono(k, k->nat_succ), encode(k, &z));
        goto done;
    }
    uint32_t n;
    LeanTerm head = lean_spine(k, source, &n);
    if (tag(k, head) != L_CONST || second(k, head) != k->nil) goto done;
    const LeanDecl *d = lean_find(k, first(k, head));
    if (!d || !lean_natural_operation(k, d, n) || !lean_decode_nat(k, lean_arg(k, source, n-1), &x) ||
        (n == 2 && !lean_decode_nat(k, second(k, source), &y))) goto done;
    LeanTerm boolean = 0;
    if (lean_compute_nat(k, d->arithmetic, d->radix, &x, &y, &z, &boolean))
        out = boolean ? mono(k, boolean) : encode(k, &z);
done:
    cetta_big_free(&x);
    cetta_big_free(&y);
    cetta_big_free(&z);
    cetta_big_free(&one);
    return out;
}

/* Repeating multiplication or Euclidean division by a constant is
 * multiplication or division by its power. A right shift to zero
 * needs no large intermediate power, including in the decimal backend. */
static bool scale_nat(LeanKernel *k, bool left, LeanTerm radix,
                      const CettaBigInteger *x, const CettaBigInteger *y, CettaBigInteger *out) {
    if (!cetta_big_sign(y)) return cetta_big_abs(out, x);
    if (!cetta_big_sign(x)) return cetta_big_set_i64(out, 0);
    CettaBigInteger base, factor;
    cetta_big_init(&base);
    cetta_big_init(&factor);
    bool ok = lean_decode_nat(k, radix, &base);
    if (ok) {
        uint64_t bits = cetta_big_bit_length(&base), size = cetta_big_bit_length(x);
        int64_t n;
        if (!bits) ok = cetta_big_set_i64(out, 0);
        else if (bits == 1) ok = cetta_big_abs(out, x);
        else if (!cetta_big_fits_i64(y, &n))
            ok = left ? lean_fail(k, LEAN_RESOURCE, "literal exponent") : cetta_big_set_i64(out, 0);
        else if (!left && (uint64_t)n > (size-1)/(bits-1)) ok = cetta_big_set_i64(out, 0);
        else ok = output_fits(k, bits, (uint64_t)n, size) &&
                  cetta_big_pow(&factor, &base, (uint64_t)n) &&
                  cetta_big_operation(left ? CETTA_EXACT_INTEGER_V1_MUL : CETTA_EXACT_INTEGER_V1_FQUOT,
                                      out, x, &factor);
    }
    cetta_big_free(&base);
    cetta_big_free(&factor);
    return ok;
}

bool lean_compute_nat(LeanKernel *k, unsigned op, LeanTerm radix,
                      const CettaBigInteger *x, const CettaBigInteger *y,
                      CettaBigInteger *z, LeanTerm *boolean) {
    CettaBigInteger one;
    cetta_big_init(&one);
    *boolean = 0;
    bool ok = false;
    int64_t exponent;
    switch (op) {
    case NONE: ok = cetta_big_set_i64(&one, 1) && cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, z, x, &one); break;
    case PRED: ok = !cetta_big_sign(x) || (cetta_big_set_i64(&one, 1) && cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, z, x, &one)); break;
    case ADD: ok = cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, z, x, y); break;
    case SUB: ok = cetta_big_cmp(x, y) < 0 || cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, z, x, y); break;
    case MUL: ok = cetta_big_operation(CETTA_EXACT_INTEGER_V1_MUL, z, x, y); break;
    case DIV: ok = !cetta_big_sign(y) || cetta_big_operation(CETTA_EXACT_INTEGER_V1_FQUOT, z, x, y); break;
    case MOD: ok = cetta_big_sign(y) ? cetta_big_operation(CETTA_EXACT_INTEGER_V1_FREM, z, x, y)
                                     : cetta_big_abs(z, x); break;
    case SHR:
        if (radix) { ok = scale_nat(k, false, radix, x, y, z); break; }
        ok = !cetta_big_fits_i64(y, &exponent) ||
             (uint64_t)exponent >= cetta_big_bit_length(x) ||
             cetta_big_fdiv_2exp(z, x, (uint64_t)exponent);
        break;
    case LAND: case LOR: case XOR:
        ok = cetta_big_bitwise(z, op == LAND ? CETTA_DECINT_AND :
                               op == LOR ? CETTA_DECINT_OR : CETTA_DECINT_XOR, x, y);
        break;
    case POW: case SHL:
        if (radix) { ok = scale_nat(k, true, radix, x, y, z); break; }
        if (!cetta_big_sign(x)) ok = cetta_big_set_i64(z, op == POW && !cetta_big_sign(y));
        else if (op == POW && cetta_big_bit_length(x) == 1) ok = cetta_big_set_i64(z, 1);
        else if (!cetta_big_fits_i64(y, &exponent)) lean_fail(k, LEAN_RESOURCE, "literal exponent");
        else if (op == POW)
            ok = output_fits(k, cetta_big_bit_length(x), (uint64_t)exponent, 0) &&
                 cetta_big_pow(z, x, (uint64_t)exponent);
        else ok = output_fits(k, cetta_big_bit_length(x), 1, (uint64_t)exponent) &&
                  cetta_big_mul_2exp(z, x, (uint64_t)exponent);
        break;
    case BEQ: case BLE: {
        int cmp = cetta_big_cmp(x, y);
        bool test = op == BEQ ? cmp == 0 : cmp <= 0;
        *boolean = test ? k->yes : k->no;
        ok = true;
        break;
    }
    }
    cetta_big_free(&one);
    return ok || lean_fail(k, LEAN_RESOURCE, "natural operation");
}
