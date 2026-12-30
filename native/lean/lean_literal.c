/* Numerals, Unicode strings and evaluation by admitted equations.
 * A name suggests a candidate. The two open recursion equations (four
 * for comparisons) must hold before any literal shortcut can use it. */
#include "lean_operations.h"
#include "utf8.h"
#include <limits.h>
#include <string.h>

static const char *const operations[] = {
    NULL, "pred", "add", "sub", "mul", "pow", "shiftLeft", "beq", "ble",
    "div", "mod", "shiftRight", "land", "lor", "xor", "log2", "gcd", "modCore"
};
_Static_assert(sizeof operations / sizeof *operations == NAT_OPS, "natural operation names");

static bool declared(LeanKernel *k, LeanTerm name, LeanTerm type) {
    const LeanDecl *d = lean_find(k, name);
    return d && d->params == k->nil && d->type == type;
}

bool lean_naturals_installed(LeanKernel *k) {
    const LeanDecl *d = lean_find(k, k->nat);
    if (!d || d->kind != LD_FAMILY || d->params != k->nil ||
        d->type != sort(k, succ(k, k->zero)) || width(k, d->ctors) != 2 ||
        part(k, d->ctors, 0) != k->nat_zero || part(k, d->ctors, 1) != k->nat_succ) return false;
    LeanTerm n = mono(k, k->nat);
    return declared(k, k->nat_zero, n) && declared(k, k->nat_succ, arrow(k, n, n));
}

/* Typed witnesses for literals use the file's constants. A string has
 * String.ofList applied to its characters, a byte array its constructor
 * applied to its bytes. Conversion additionally checks the permitted views. */
static LeanTerm list_of(LeanKernel *k, LeanTerm c) {
    return app(k, constant(k, k->list, LEAN_TUPLE(k, k->zero)), c);
}

/* Is there a type with a function from numbers, and are there lists of it?
 * Only List at universe zero and its two constructors at this type occur. */
static bool elements(LeanKernel *k, LeanTerm name, LeanTerm of_nat) {
    LeanTerm type = sort(k, succ(k, k->zero)), c = mono(k, name), list = list_of(k, c);
    if (!declared(k, name, type) || !declared(k, of_nat, arrow(k, mono(k, k->nat), c))) return false;
    for (unsigned i = 0; i < 2; ++i) {
        const LeanDecl *d = lean_find(k, i ? k->cons : k->nil_ctor);
        if (!d || width(k, d->params) != 1) return false;
        LeanTerm ty = lean_instantiate(k, d->type, d->params, LEAN_TUPLE(k, k->zero));
        LeanTerm rhs = i ? arrow(k, c, arrow(k, list, list)) : list;
        if (tag(k, ty) != L_PI || domain(k, ty) != type || lean_open(k, ty, c) != rhs) return false;
    }
    return true;
}

bool lean_strings_installed(LeanKernel *k) {
    return elements(k, k->character, k->char_of_nat) &&
           declared(k, k->string, sort(k, succ(k, k->zero))) &&
           declared(k, k->string_of_list, arrow(k, list_of(k, mono(k, k->character)), mono(k, k->string)));
}

/* The function from a list of bytes to a byte array, by way of an array. */
static LeanTerm of_bytes(LeanKernel *k, LeanTerm list) {
    const LeanDecl *family = lean_find(k, k->byte_array), *array = lean_find(k, k->array_of_list);
    if (!family || family->kind != LD_FAMILY || width(k, family->ctors) != 1 ||
        !array || array->kind != LD_CTOR || width(k, array->params) != 1) return 0;
    LeanTerm u = LEAN_TUPLE(k, k->zero), byte = mono(k, k->byte), whole = mono(k, k->byte_array);
    LeanTerm bytes = app(k, constant(k, array->family, u), byte);
    LeanTerm type = lean_instantiate(k, array->type, array->params, u);
    if (tag(k, type) != L_PI || domain(k, type) != sort(k, succ(k, k->zero)) ||
        lean_open(k, type, byte) != arrow(k, list_of(k, byte), bytes) ||
        !declared(k, part(k, family->ctors, 0), arrow(k, bytes, whole))) return 0;
    return app(k, mono(k, part(k, family->ctors, 0)), app2(k, constant(k, array->name, u), byte, list));
}

static bool bytes_installed(LeanKernel *k) {
    return elements(k, k->byte, k->byte_of_nat) &&
           declared(k, k->byte_array, sort(k, succ(k, k->zero))) && of_bytes(k, k->prop);
}

LeanTerm lean_literal_type(LeanKernel *k, LeanTerm source) {
    if (!lean_naturals_installed(k)) return 0;
    switch (tag(k, source)) {
    case L_NAT: return mono(k, k->nat);
    case L_STRING: return lean_strings_installed(k) ? mono(k, k->string) : 0;
    case L_BYTES: return k->version->has_byte_arrays && bytes_installed(k) ? mono(k, k->byte_array) : 0;
    default: return 0;
    }
}

static LeanTerm numeral(LeanKernel *k, uint32_t i) {
    return LEAN_NODE(k, L_NAT, small(k, i));
}

/* The bytes lie in a table that can move when a term is made. Read them
 * again after each such step. */
static const uint8_t *stored(const LeanKernel *k, LeanTerm value, size_t *size) {
    return (const uint8_t *)tc_bytes(k->terms, value, size);
}

static LeanTerm characters(LeanKernel *k, LeanTerm value) {
    LeanTerm u = LEAN_TUPLE(k, k->zero), c = mono(k, k->character);
    LeanTerm xs = app(k, constant(k, k->nil_ctor, u), c);
    LeanTerm cons = app(k, constant(k, k->cons, u), c);
    LeanTerm of_nat = mono(k, k->char_of_nat);
    size_t n, size;
    stored(k, value, &n);
    while (n) {
        if (!lean_tick(k)) return 0;
        const uint8_t *s = stored(k, value, &size);
        size_t pos = n - 1;
        while (pos && (s[pos] & 0xc0) == 0x80) --pos;
        uint32_t scalar, bytes;
        if (!cetta_utf8_decode_one(s, n, pos, &scalar, &bytes) || bytes != n-pos) return 0;
        xs = app2(k, cons, app(k, of_nat, numeral(k, scalar)), xs);
        n = pos;
    }
    return app(k, mono(k, k->string_of_list), xs);
}

static LeanTerm bytes(LeanKernel *k, LeanTerm value) {
    LeanTerm u = LEAN_TUPLE(k, k->zero), byte = mono(k, k->byte), of_nat = mono(k, k->byte_of_nat);
    LeanTerm xs = app(k, constant(k, k->nil_ctor, u), byte);
    LeanTerm cons = app(k, constant(k, k->cons, u), byte);
    size_t n, size;
    stored(k, value, &n);
    while (n) {
        if (!lean_tick(k)) return 0;
        uint8_t last = stored(k, value, &size)[--n];
        xs = app2(k, cons, app(k, of_nat, numeral(k, last)), xs);
    }
    return of_bytes(k, xs);
}

/* Byte literals and UTF-8 strings expose only their first projection.
 * Projecting needs no eta. A conversion to a constructor needs eta. */
LeanTerm lean_literal_payload(LeanKernel *k, LeanTerm src) {
    if (!k->version->has_byte_arrays) return 0;
    if (tag(k, src) == L_BYTES)
        return lean_literal_type(k, src) ? second(k, bytes(k, first(k, src))) : 0;
    if (tag(k, src) != L_STRING || !lean_literal_type(k, src) || !bytes_installed(k)) return 0;
    LeanTerm type = lean_constructor_type(k, mono(k, k->string), k->string, 0);
    if (tag(k, type) != L_PI || domain(k, type) != mono(k, k->byte_array)) return 0;
    return LEAN_NODE(k, L_BYTES, first(k, src));
}

/* The declared String.ofList gives a typed inhabitant for the literal.
 * To expose its UTF-8 data, also check that the inhabitant carries exactly
 * those bytes. Never assume an encoding equation from the function name. */
bool lean_encoding_check(LeanKernel *k, LeanTerm src, LeanTerm *from, LeanTerm *to) {
    if (!k->version->has_byte_arrays || tag(k, src) != L_STRING || !lean_literal_payload(k, src)) return false;
    LeanTerm text = characters(k, first(k, src));
    *from = text ? projection(k, k->string, 0, text) : 0;
    *to = bytes(k, first(k, src));
    return *from && *to;
}

bool lean_decode_nat(LeanKernel *k, LeanTerm x, CettaBigInteger *out) {
    bool zero = x == mono(k, k->nat_zero);
    if (!zero && tag(k, x) != L_NAT) return false;
    LeanTerm n = first(k, x);
    if (zero || tc_kind(k->terms, n) == TC_INTEGER)
        return cetta_big_set_i64(out, zero ? 0 : tc_value(k->terms, n)) || lean_fail(k, LEAN_RESOURCE, "memory");
    if (tc_kind(k->terms, n) != TC_BIG_INTEGER) return false;
    size_t length;
    const char *digits = tc_bytes(k->terms, n, &length);
    char *text = malloc(length+1);
    if (!text) return lean_fail(k, LEAN_RESOURCE, "memory");
    memcpy(text, digits, length);
    text[length] = 0;
    bool ok = cetta_big_set_text(out, text);
    free(text);
    return ok || lean_fail(k, LEAN_RESOURCE, "memory");
}

LeanTerm lean_encode_nat(LeanKernel *k, const CettaBigInteger *n) {
    int64_t i;
    if (cetta_big_fits_i64(n, &i)) return LEAN_NODE(k, L_NAT, tc_integer(k->terms, i));
    char *digits = cetta_big_text(n);
    if (!digits) { lean_fail(k, LEAN_RESOURCE, "memory"); return 0; }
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
    return lean_has_type(k, ctx, lhs, type) && lean_has_type(k, ctx, rhs, type) &&
           lean_agree(k, ctx, lhs, rhs);
}

static bool lookup_arguments(const LeanKernel *k, LeanTerm seq, LeanTerm index) {
    return tag(k, seq) == L_APP && tag(k, first(k, seq)) == L_CONST &&
           tag(k, second(k, seq)) == L_VAR && tag(k, index) == L_CONST &&
           first(k, index) == k->nat && second(k, index) == k->nil;
}

/* The index can be followed by an argument of the result type.
 * In F A → Nat → A → A the last two occurrences of A are under
 * two and three more binders, respectively. */
typedef struct {
    uint32_t arity, suffix;
    LeanTerm sequence, index;
} LookupShape;

static LookupShape lookup_shape(const LeanKernel *k, const LeanDecl *d) {
    if (width(k, d->params) > 1 || !d->type) return (LookupShape){0};
    LeanTerm t = d->type, last = 0, index = 0, sequence = 0;
    uint32_t n = 0;
    while (tag(k, t) == L_PI) {
        sequence = index;
        index = last;
        last = t;
        t = body_of(k, t);
        ++n;
    }
    if (n < 3 || tag(k, t) != L_VAR) return (LookupShape){0};
    LeanTerm x = domain(k, index), y = domain(k, last);
    if (n >= 4 && tag(k, y) == L_VAR && lean_default_history(k)) {
        LeanTerm s = domain(k, sequence);
        if (lookup_arguments(k, s, x)) {
            uint32_t a = index_of(k, first(k, second(k, s)));
            if (a < n-3 && index_of(k, first(k, y)) == a+2 && index_of(k, first(k, t)) == a+3)
                return (LookupShape){n, 1, s, x};
        }
    }
    return (LookupShape){n, 0, x, y};
}

static LeanTerm selection(LeanKernel *k, LeanTerm get, LeanTerm seq, LeanTerm i, LeanTerm extra) {
    LeanTerm call = app2(k, get, seq, i);
    return extra ? app(k, call, extra) : call;
}

/* Find a lookup on a family F A, with any preceding parameters.
 *
 *   get (cons x xs) zero     [d] = x
 *   get (cons x xs) (succ i) [d] = get xs i [d]
 *
 * Check both equations on variables at the definition's own universe.
 * When present the last argument is the same variable in all three
 * applications. The equations say nothing about any other constructor. */
static LeanTerm lookup_constructor(LeanKernel *k, const LeanDecl *d, uint32_t arity,
                                    uint32_t suffix, LeanTerm *sequence) {
    LeanTerm ctx = k->nil, t = d->type;
    for (uint32_t j = 0; j < arity - 2 - suffix; ++j) {
        ctx = extend(k, ctx, domain(k, t));
        t = body_of(k, t);
    }
    LeanTerm seq = domain(k, t), rest = body_of(k, t);
    if (tag(k, seq) != L_APP || tag(k, first(k, seq)) != L_CONST ||
        tag(k, second(k, seq)) != L_VAR || domain(k, rest) != mono(k, k->nat)) return 0;
    LeanTerm a = second(k, seq), out = body_of(k, rest);
    const LeanDecl *family = lean_find(k, first(k, first(k, seq)));
    if (!family || family->kind != LD_FAMILY || family->num_params != 1 || family->indices) return 0;
    if (suffix) {
        if (tag(k, out) != L_PI || domain(k, out) != lift(k, a, 2) ||
            !lean_data_family(k, family)) return 0;
        out = body_of(k, out);
    }
    if (out != lift(k, a, 2 + suffix) || !lean_naturals_installed(k)) return 0;
    LeanTerm levels = d->params == k->nil ? k->nil :
        LEAN_TUPLE(k, LEAN_NODE(k, L_PARAM, part(k, d->params, 0)));
    LeanTerm get = constant(k, d->name, levels);
    for (uint32_t j = arity; j > 2 + suffix; --j) get = app(k, get, var(k, j));
    LeanTerm nat = mono(k, k->nat);
    ctx = extend(k, extend(k, extend(k, ctx, a), lift(k, seq, 1)), nat);
    if (suffix) ctx = extend(k, ctx, lift(k, a, 3));
    LeanTerm result_type = lift(k, a, 3 + suffix);
    LeanTerm x = var(k, 2 + suffix), xs = var(k, 1 + suffix), i = var(k, suffix);
    LeanTerm zero = mono(k, k->nat_zero), next = app(k, mono(k, k->nat_succ), i);
    LeanTerm extra = suffix ? var(k, 0) : 0;
    for (uint32_t j = 0; j < width(k, family->ctors); ++j) {
        const LeanDecl *c = lean_find(k, part(k, family->ctors, j));
        if (!c || c->kind != LD_CTOR || c->family != family->name ||
            c->fields != 2 || c->num_params != 1) continue;
        LeanTerm cons = constant(k, c->name, second(k, first(k, seq)));
        LeanTerm node = app3(k, cons, result_type, x, xs);
        if (equation(k, ctx, selection(k, get, node, zero, extra), x, result_type) &&
            equation(k, ctx, selection(k, get, node, next, extra),
                     selection(k, get, xs, i, extra), result_type)) {
            *sequence = suffix ? seq : 0;
            return c->name;
        }
    }
    return 0;
}

void lean_recognize_lookup(LeanKernel *k, LeanDecl *d) {
    LookupShape shape = lookup_shape(k, d);
    uint32_t arity = shape.arity, suffix = shape.suffix;
    if (!arity || d->kind != LD_DEF) return;
    if (suffix) {
        /* Preparing the additional equations needs a recursive family.
         * A wrapper over another sequence may have the same selector
         * type. Inspect only the already admitted declaration here. */
        const LeanDecl *family = lean_find(k, first(k, first(k, shape.sequence)));
        suffix = family && family->kind == LD_FAMILY && family->recursive;
    }
    if (suffix && k->remaining <= k->attempt) return;
    LeanAttempt probe = suffix ? lean_begin_attempt(k, k->attempt) : (LeanAttempt){0};
    LeanTerm seq = 0, ctor = lookup_constructor(k, d, arity, suffix, &seq);
    if (suffix && lean_end_attempt(k, probe)) return;
    if (ctor && !k->status) {
        d->lookup.constructor = ctor;
        d->lookup.arity = arity;
        d->lookup.sequence = seq;
    }
}

static LeanTerm branches(LeanKernel *k, bool dependent, LeanTerm type, LeanTerm prop,
                         LeanTerm decision, LeanTerm yes, LeanTerm no) {
    LeanTerm u = LEAN_TUPLE(k, succ(k, k->zero));
    LeanTerm c = constant(k, lean_name(k, dependent ? "dite" : "ite"), u);
    return app2(k, app3(k, c, type, prop, decision), yes, no);
}

static LeanTerm conditional(LeanKernel *k, bool dependent, LeanTerm prop, LeanTerm decision,
                            LeanTerm yes, LeanTerm no) {
    return branches(k, dependent, mono(k, k->nat), prop, decision, yes, no);
}

static LeanTerm verdict(LeanKernel *k, bool yes) {
    return named(k, yes ? "Decidable.isTrue" : "Decidable.isFalse");
}

static bool two_verdicts(LeanKernel *k) {
    const LeanDecl *d = lean_find(k, lean_name(k, "Decidable"));
    if (!d || d->kind != LD_FAMILY || width(k, d->ctors) != 2 || d->num_params != 1 ||
        d->indices || d->type != arrow(k, k->prop, sort(k, succ(k, k->zero)))) return false;
    for (unsigned i = 0; i < 2; ++i) {
        const LeanDecl *c = lean_find(k, first(k, verdict(k, i)));
        if (!c || c->kind != LD_CTOR || c->family != d->name || c->fields != 1) return false;
    }
    return true;
}

/* Check both branches at a variable result type. A decision can carry
 * its branch in a Boolean field or in the constructor itself. In both
 * representations a dependent branch receives the actual witness. */
static bool conditionals(LeanKernel *k, bool dependent) {
    bool separate = two_verdicts(k);
    LeanTerm reflects = named(k, "Bool.Reflects");
    LeanTerm neg = named(k, "Not"), intro = named(k, "Decidable.intro");
    LeanTerm g = extend(k, extend(k, k->nil, sort(k, succ(k, k->zero))), k->prop);
    g = extend(k, g, dependent ? arrow(k, var(k, 0), var(k, 1)) : var(k, 1));
    g = extend(k, g, dependent ? arrow(k, app(k, neg, var(k, 1)), var(k, 2)) : var(k, 2));
    for (unsigned choice = 0; choice < 2; ++choice) {
        LeanTerm b = mono(k, choice ? k->yes : k->no);
        LeanTerm p = var(k, 2), htype = choice ? p : app(k, neg, p);
        if (!separate && !equation(k, g, app2(k, reflects, b, p), htype, k->prop)) return false;
        LeanTerm h = var(k, 0), a = var(k, 4);
        LeanTerm dec = separate ? app2(k, verdict(k, choice), var(k, 3), h)
                                : app3(k, intro, var(k, 3), b, h);
        LeanTerm t = var(k, 2), e = var(k, 1), taken = choice ? t : e;
        LeanTerm test = branches(k, dependent, a, var(k, 3), dec, t, e);
        if (!equation(k, extend(k, g, htype), test, dependent ? app(k, taken, h) : taken, a))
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

/* Some decision procedures test b = true and then construct one of
 * two verdicts. Check the open equation, both possible tests and both
 * branches. The proofs inside the constructors may depend on the test. */
static bool by_boolean_test(LeanKernel *k, LeanTerm ctx, LeanTerm decision, LeanTerm p, LeanTerm b) {
    LeanTerm u = lean_unfold(k, decision);
    uint32_t argc;
    if (!u || lean_spine(k, u, &argc) != constant(k, lean_name(k, "dite"),
            LEAN_TUPLE(k, succ(k, k->zero))) || argc != 5) return false;
    LeanTerm bool_ty = mono(k, k->boolean), truth = mono(k, k->yes);
    LeanTerm test = equality(k, bool_ty, b, truth);
    LeanTerm instance = named(k, "instDecidableEqBool"), dec = named(k, "Decidable");
    LeanTerm type = app(k, dec, p);
    LeanTerm rhs = branches(k, true, type, test, app2(k, instance, b, truth),
                            lean_arg(k, u, 1), lean_arg(k, u, 0));
    if (u != rhs || !equation(k, ctx, decision, rhs, type)) return false;
    for (unsigned choice = 0; choice < 2; ++choice) {
        LeanTerm ctor = verdict(k, choice), branch = lean_arg(k, u, choice);
        if (tag(k, branch) != L_LAM) return false;
        LeanTerm body = body_of(k, branch);
        if (tag(k, body) != L_APP || first(k, body) != app(k, ctor, lift(k, p, 1))) return false;
        LeanTerm value = choice ? truth : mono(k, k->no);
        LeanTerm query = app2(k, instance, value, truth);
        LeanTerm equal = equality(k, bool_ty, value, truth);
        LeanTerm result_term = lean_value(k, k->nil, query);
        if (tag(k, result_term) != L_APP || first(k, result_term) != app(k, ctor, equal) ||
            !equation(k, k->nil, query, result_term, app(k, dec, equal))) return false;
    }
    return true;
}

static bool decision_nat(LeanKernel *k, LeanTerm ctx, LeanTerm x, LeanTerm y, unsigned op) {
    LeanTerm test = operation(k, op);
    if (!test) return false;
    LeanTerm p = op == BLE ? le(k, x, y) : equality(k, mono(k, k->nat), x, y);
    LeanTerm b = app2(k, test, x, y);
    LeanTerm decision = app2(k, named(k, op == BLE ? "Nat.decLe" : "Nat.decEq"), x, y);
    if (two_verdicts(k)) return by_boolean_test(k, ctx, decision, p, b);
    LeanTerm d = lean_value(k, ctx, decision);
    uint32_t argc;
    if (!d || lean_spine(k, d, &argc) != named(k, "Decidable.intro") || argc != 3) return false;
    LeanTerm proof = second(k, d), intro = app3(k, named(k, "Decidable.intro"), p, b, proof);
    return lean_has_type(k, ctx, proof, app2(k, named(k, "Bool.Reflects"), b, p)) &&
           equation(k, ctx, decision, intro, app(k, named(k, "Decidable"), p));
}

/* Both operations recurse on a strictly positive budget. The input first
 * supplies succ x units. Each recursive call subtracts y >= 1 from x,
 * consuming one unit, so the zero-budget branch is unreachable. */
static bool division(LeanKernel *k, LeanTerm f, unsigned op) {
    bool mod = op != DIV, wrap = op == MOD;
    LeanTerm sub = operation(k, SUB);
    if (!sub || !conditionals(k, true) || (wrap && !conditionals(k, false))) return false;
    LeanTerm n = mono(k, k->nat), z = mono(k, k->nat_zero), s = mono(k, k->nat_succ);
    LeanTerm one = app(k, s, z);
    LeanTerm go = named(k, mod ? "Nat.modCore.go" : "Nat.div.go");
    LeanTerm gt = pi(k, n, pi(k, le(k, one, var(k, 0)),
        pi(k, n, pi(k, n, arrow(k, le(k, app(k, s, var(k, 0)), var(k, 1)), n)))));
    if (!lean_has_type(k, k->nil, go, gt)) return false;
    LeanTerm g = extend(k, k->nil, n);
    if (!mod && !equation(k, g, app2(k, f, var(k, 0), z), z, n)) return false;
    if (wrap && !equation(k, g, app2(k, f, z, var(k, 0)), z, n)) return false;
    g = extend(k, g, n);
    LeanTerm x = var(k, 1), y = var(k, 0);
    if (!decision_nat(k, g, x, y, BLE)) return false;
    LeanTerm top = wrap ? app(k, s, x) : x;
    /* A previously admitted remainder loop already carries the open
     * recursion equations. Only the two wrapper cases remain. */
    LeanTerm core = wrap ? operation(k, MOD_CORE) : 0;
    if (core) {
        LeanTerm rhs = conditional(k, false, le(k, y, top),
                                   app2(k, named(k, "Nat.decLe"), y, top),
                                   app2(k, core, top, y), top);
        return equation(k, g, app2(k, f, top, y), rhs, n);
    }
    LeanTerm a = lift(k, top, 1);
    LeanTerm start = app3(k, go, var(k, 1), var(k, 0), app(k, s, a));
    start = app2(k, start, a, app(k, named(k, "Nat.lt_succ_self"), a));
    LeanTerm rhs = if_le(k, one, y, start, mod ? top : z);
    if (wrap) rhs = conditional(k, false, le(k, y, top),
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
static bool fuel_recursion(LeanKernel *k, LeanTerm fixed, LeanTerm *decrease) {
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
    if (tag(k, fuel) != L_APP || !lean_has_type(k, g, size, n) ||
        !equation(k, g, second(k, fuel), app(k, s, size), n)) return false;
    LeanProof bound = lean_infer(k, g, second(k, start));
    if (!lean_justify(k, bound, g, second(k, start), result(k, bound)) ||
        !lean_has_type(k, g, result(k, bound), k->prop)) return false;
    LeanTerm eager = first(k, fuel), t = var(k, 0);
    g = extend(k, k->nil, n);
    if (tc_locally_closed(k->terms, eager) != TC_DECIDED_ADMITTED ||
        !equation(k, g, app(k, eager, t), if_bool(k, app2(k, operation(k, BEQ), t, t), t, t), n))
        return false;
    LeanTerm rec = lean_unfold(k, app(k, go, t));
    LeanTerm step = lean_value(k, g, app(k, go, app(k, s, t)));
    if (!rec || tag(k, step) != L_LAM || domain(k, step) != type) return false;
    step = body_of(k, step);
    if (tag(k, step) != L_LAM || !lean_has_type(k, extend(k, g, type), domain(k, step), k->prop))
        return false;
    LeanTerm rhs = body_of(k, step);
    if (tag(k, rhs) != L_APP || first(k, rhs) != app(k, f, var(k, 1))) return false;
    LeanTerm ih = second(k, rhs);
    if (tag(k, ih) != L_LAM || tag(k, body_of(k, ih)) != L_LAM) return false;
    LeanTerm next = body_of(k, body_of(k, ih));
    if (tag(k, next) != L_APP || first(k, next) != app(k, lift(k, rec, 4), var(k, 1))) return false;
    if (decrease) *decrease = second(k, next);
    return true;
}

static LeanTerm decreasing(LeanKernel *k, const char *function) {
    /* A private theorem can be qualified by its module. Its type is
     * checked at the application, like any other proof argument. */
    const char *names[] = {"_proof_1", "_unary", function, "Nat"};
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
    LeanTerm beq = operation(k, BEQ), decrease = decreasing(k, "bitwise");
    /* A direct proof of halving replaces the generated theorem on
     * some exports. It too must typecheck in the recursive call. */
    bool direct = !decrease;
    if (direct) decrease = named(k, "Nat.bitwise_rec_lemma");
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
        !fuel_recursion(k, first(k, fixed), NULL)) return false;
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
    LeanTerm smaller = direct ? app2(k, decrease, x, var(k, 0)) :
                                app3(k, decrease, x, y, var(k, 0));
    LeanTerm r = app2(k, var(k, 1), next, smaller);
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

/* The loop accepts a packaged pair and a proof that its first component
 * is below the available fuel. Open the pair at the actual recursive
 * arguments. For a bitwise operation the truth table stays abstract. */
static bool pair_loop(LeanKernel *k, LeanTerm fixed, LeanTerm step, bool euclidean, LeanNatLoop *w) {
    LeanTerm n = mono(k, k->nat), b = mono(k, k->boolean), z = mono(k, k->nat_zero);
    LeanTerm x = var(k, 1), y = var(k, 0), s = mono(k, k->nat_succ);
    LeanTerm start = lean_unfold(k, fixed);
    uint32_t argc;
    if (!start || !lean_spine(k, start, &argc) || argc != 7) return false;
    LeanTerm pair = second(k, fixed), go = first(k, first(k, first(k, start)));
    w->initial = lam(k, n, lam(k, n, second(k, start)));
    w->eager = first(k, lean_arg(k, start, 2));
    w->cond = lam(k, b, lam(k, n, lam(k, n, if_bool(k, var(k, 2), x, y))));
    w->lt = app2(k, constant(k, lean_name(k, "LT.lt"), LEAN_TUPLE(k, k->zero)),
                 n, named(k, "instLTNat"));
    w->eq = app(k, constant(k, k->eq, LEAN_TUPLE(k, succ(k, k->zero))), n);
    LeanTerm decision = result(k, lean_whnf(k, extend(k, k->nil, n),
                                app2(k, named(k, "Nat.decEq"), y, z)));
    if (!decision || lean_spine(k, decision, &argc) != named(k, "Decidable.intro") || argc != 3)
        return false;
    w->decision = lam(k, n, second(k, decision));

    /* f, x, y, hf. A Boolean parameter, if present, is at index four. */
    LeanTerm loop;
    TcBinderImage function = {2, var(k, 4)};
    if (tc_binder_substitute_scope(k->binder, go, &function, euclidean ? 0 : 1, &loop) != TC_DECIDED_ADMITTED)
        return false;
    LeanTerm hf = app2(k, w->lt, x, var(k, 2));
    LeanTerm call = app3(k, loop, var(k, 3), lift(k, pair, 1), y);
    w->loop = lam(k, n, lam(k, n, lam(k, n, lam(k, hf, call))));
    if (!euclidean) w->loop = lam(k, arrow(k, b, arrow(k, b, b)), w->loop);

    /* f, x, y, hf, h. The recursive pair is (y % x, x) for Euclid
     * and (x / 2, y / 2) for the bitwise traversal. */
    LeanTerm reduce = operation(k, euclidean ? MOD : DIV), two = app(k, s, app(k, s, z));
    LeanTerm decrease = decreasing(k, euclidean ? "gcd" : "bitwise"), lowered;
    if (!reduce || !decrease) return false;
    x = var(k, 3);
    y = var(k, 2);
    TcBinderImage next[] = {
        {1, euclidean ? app2(k, reduce, y, x) : app2(k, reduce, x, two)},
        {0, euclidean ? x : app2(k, reduce, y, two)}
    };
    if (tc_binder_substitute_scope(k->binder, pair, next, 2, &lowered) != TC_DECIDED_ADMITTED)
        return false;
    TcBinderImage premises[] = {{4, var(k, 4)}, {3, lift(k, pair, 2)}, {2, var(k, 1)},
                                {1, lowered}, {0, app3(k, decrease, x, y, var(k, 0))}};
    LeanTerm proof;
    if (tc_binder_substitute_scope(k->binder, step, premises, 5, &proof) != TC_DECIDED_ADMITTED)
        return false;
    hf = app2(k, w->lt, var(k, 1), app(k, s, var(k, 2)));
    LeanTerm h = app2(k, named(k, "Bool.Reflects"), mono(k, k->no), app2(k, w->eq, y, z));
    w->decrease = lam(k, n, lam(k, n, lam(k, n, lam(k, hf, lam(k, h, proof)))));
    return !k->status;
}

bool lean_bitwise_witness(LeanKernel *k, const LeanDecl *op, LeanNatLoop *w) {
    LeanTerm x = var(k, 1), y = var(k, 0);
    LeanTerm applied = app2(k, op->value, x, y);
    LeanTerm actual = lean_unfold(k, lean_unfold(k, applied)), step;
    if (!actual || !fuel_recursion(k, first(k, actual), &step)) return false;
    LeanTerm bw = first(k, op->value);
    LeanTerm top = lean_unfold(k, app3(k, bw, var(k, 2), x, y));
    return pair_loop(k, lean_unfold(k, top), step, false, w);
}

bool lean_gcd_witness(LeanKernel *k, const LeanDecl *op, LeanNatLoop *w) {
    LeanTerm x = var(k, 1), y = var(k, 0), step;
    LeanTerm top = lean_unfold(k, app2(k, mono(k, op->name), x, y));
    LeanTerm fixed = lean_unfold(k, top);
    uint32_t argc;
    LeanTerm head = lean_spine(k, fixed, &argc);
    if (argc != 5 || tag(k, head) != L_CONST || first(k, head) != lean_name(k, "WellFounded.Nat.fix") ||
        !fuel_recursion(k, first(k, fixed), &step)) return false;
    return pair_loop(k, fixed, step, true, w);
}

/* The first argument is the measure. A nonzero m gives n % m < m.
 * The initial call therefore needs only m + 1 units of fuel. */
static bool euclid(LeanKernel *k, const LeanDecl *d) {
    LeanTerm add = operation(k, ADD), mod = operation(k, MOD), beq = operation(k, BEQ);
    LeanNatLoop w;
    if (!add || !mod || !beq || !lean_gcd_witness(k, d, &w) ||
        !conditionals(k, false) || !conditionals(k, true)) return false;
    LeanTerm n = mono(k, k->nat), z = mono(k, k->nat_zero), s = mono(k, k->nat_succ);
    LeanTerm x = var(k, 1), y = var(k, 0), g = extend(k, extend(k, k->nil, n), n);
    LeanTerm fuel = app(k, w.eager, app2(k, add, x, app(k, s, z)));
    LeanTerm initial = app(k, app3(k, w.loop, fuel, x, y), app2(k, w.initial, x, y));
    if (!decision_nat(k, g, x, z, BEQ) ||
        !equation(k, g, if_bool(k, mono(k, k->yes), x, y), x, n) ||
        !equation(k, g, if_bool(k, mono(k, k->no), x, y), y, n) ||
        !equation(k, g, app2(k, mono(k, d->name), x, y), initial, n)) return false;

    /* f, m, n, hf : m < f + 1. The equality branch returns n, the
     * other one invokes the same loop with one less unit of fuel. */
    g = extend(k, extend(k, g, n), app2(k, w.lt, x, app(k, s, var(k, 2))));
    LeanTerm m = var(k, 2), prop = app2(k, w.eq, m, z);
    LeanTerm test = app2(k, named(k, "Nat.decEq"), m, z);
    LeanTerm lhs = app(k, app3(k, w.loop, app(k, s, var(k, 3)), m, var(k, 1)), var(k, 0));
    LeanTerm f = var(k, 4);
    x = var(k, 3);
    y = var(k, 2);
    LeanTerm dec = app2(k, app3(k, w.decrease, f, x, y), var(k, 1), var(k, 0));
    LeanTerm call = app(k, app3(k, w.loop, f, app2(k, mod, y, x), x), dec);
    LeanTerm rhs = conditional(k, true, prop, test, lam(k, prop, y),
                               lam(k, app(k, named(k, "Not"), prop), call));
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

/* The source calls a fuelled loop at go x x. Its Boolean eliminator
 * selects the recursive call only at x >= 2. Keep the two functions
 * themselves so a certificate can ask for precisely the same laws. */
bool lean_logarithm_witness(LeanKernel *k, const LeanDecl *d, LeanTerm *choice, LeanTerm *loop) {
    LeanTerm n = mono(k, k->nat), b = mono(k, k->boolean), x = var(k, 0);
    if (d->type != arrow(k, n, n)) return false;
    LeanTerm top = lean_unfold(k, app(k, mono(k, d->name), x));
    if (tag(k, top) != L_APP || tag(k, first(k, top)) != L_APP ||
        second(k, top) != x || second(k, first(k, top)) != x) return false;
    *loop = first(k, first(k, top));
    if (tc_locally_closed(k->terms, *loop) != TC_DECIDED_ADMITTED) return false;
    const LeanDecl *family = lean_find(k, k->boolean);
    if (!family || family->kind != LD_FAMILY || width(k, family->ctors) != 2) return false;
    bool first_false = part(k, family->ctors, 0) == k->no;
    LeanTerm rec = constant(k, lean_suffix(k, k->boolean, "rec"), LEAN_TUPLE(k, succ(k, k->zero)));
    LeanTerm cases = app3(k, rec, lam(k, b, n), var(k, first_false ? 0 : 1), var(k, first_false ? 1 : 0));
    *choice = lam(k, b, lam(k, n, lam(k, n, app(k, cases, var(k, 2)))));
    return !k->status;
}

static bool logarithm(LeanKernel *k, const LeanDecl *d) {
    LeanTerm div = operation(k, DIV), ble = operation(k, BLE), cond, go;
    if (!div || !ble || !lean_logarithm_witness(k, d, &cond, &go)) return false;
    LeanTerm n = mono(k, k->nat), z = mono(k, k->nat_zero), s = mono(k, k->nat_succ);
    LeanTerm f = var(k, 1), x = var(k, 0), two = app(k, s, app(k, s, z));
    LeanTerm one = extend(k, k->nil, n), pair = extend(k, one, n);
    LeanTerm test = app2(k, ble, two, x);
    LeanTerm half = app2(k, div, x, two);
    LeanTerm next = app(k, s, app2(k, go, f, half));
    return lean_has_type(k, k->nil, go, arrow(k, n, arrow(k, n, n))) &&
           equation(k, pair, app3(k, cond, mono(k, k->yes), f, x), f, n) &&
           equation(k, pair, app3(k, cond, mono(k, k->no), f, x), x, n) &&
           equation(k, one, app(k, mono(k, d->name), x), app2(k, go, x, x), n) &&
           equation(k, one, app2(k, go, z, x), z, n) &&
           equation(k, pair, app2(k, go, app(k, s, f), x), app3(k, cond, test, next, z), n);
}

static bool equations(LeanKernel *k, LeanDecl *d, unsigned op) {
    LeanTerm n = mono(k, k->nat), zero = mono(k, k->nat_zero), s = mono(k, k->nat_succ);
    LeanTerm one = extend(k, k->nil, n), two = extend(k, one, n);
    LeanTerm x = var(k, 1), y = var(k, 0), sx = app(k, s, x), sy = app(k, s, y);
    LeanTerm f = mono(k, d->name);
    if (op == LOG2) return logarithm(k, d);
    if (op == PRED)
        return d->type == arrow(k, n, n) &&
            lean_agree(k, k->nil, app(k, f, zero), numeral(k, 0)) &&
            lean_agree(k, one, app(k, f, sy), y);
    bool comparison = op == BEQ || op == BLE;
    LeanTerm ret = comparison ? mono(k, k->boolean) : n;
    if (d->type != arrow(k, n, arrow(k, n, ret))) return false;
    LeanTerm rec = app2(k, f, x, y);
    if (comparison) {
        if (!declared(k, k->yes, ret) || !declared(k, k->no, ret)) return false;
        LeanTerm yes = mono(k, k->yes), no = mono(k, k->no);
        return lean_agree(k, k->nil, app2(k, f, zero, zero), yes) &&
               lean_agree(k, one, app2(k, f, zero, sy), op == BLE ? yes : no) &&
               lean_agree(k, one, app2(k, f, sy, zero), no) &&
               lean_agree(k, two, app2(k, f, sx, sy), rec);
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
    case DIV: case MOD: case MOD_CORE: return division(k, f, op);
    case GCD: return euclid(k, d);
    case LAND: case LOR: case XOR: return bitwise(k, d, op);
    default: return false;
    }
    return lean_agree(k, one, app2(k, f, y, zero), base) &&
           lean_agree(k, two, app2(k, f, x, sy), next);
}

void lean_recognize_arithmetic(LeanKernel *k, LeanDecl *d) {
    if (d->params != k->nil || first(k, d->name) != k->nat) return;
    for (unsigned i = PRED; i < sizeof operations / sizeof *operations; ++i)
        if (d->name == lean_suffix(k, k->nat, operations[i]) && lean_naturals_installed(k) &&
            equations(k, d, i)) d->arithmetic = i;
}

/* Screen the declaration syntax before staging it in a wave. Only a
 * serial installation can establish the equations or grant a literal
 * interpretation. An extra barrier is harmless when a candidate fails. */
bool lean_may_recognize_def(const LeanKernel *k, const LeanDecl *d) {
    if (!d || d->kind != LD_DEF) return false;
    LeanTerm nm = d->name;
    if (nm == k->string_of_list || nm == k->char_of_nat ||
        nm == k->cons || nm == k->nil_ctor ||
        nm == k->byte_of_nat || nm == k->array_of_list ||
        nm == k->nat_zero || nm == k->nat_succ) return true;
    if (d->params == k->nil && tag(k, nm) == L_NAME && first(k, nm) == k->nat) {
        size_t len = 0;
        const uint8_t *seg = stored(k, second(k, nm), &len);
        if (seg) {
            for (unsigned i = PRED; i < sizeof operations / sizeof *operations; ++i) {
                if (strlen(operations[i]) == len && memcmp(seg, operations[i], len) == 0)
                    return true;
            }
        }
    }
    LookupShape shape = lookup_shape(k, d);
    return shape.suffix || (shape.arity && lookup_arguments(k, shape.sequence, shape.index));
}

/* ByteArray.size and getAsNat! can read a literal even without eta.
 * Check the actual definition on the explicit constructor at this input.
 * A matching name and type alone can never justify the computation. */
static bool byte_operation(LeanKernel *k, const LeanDecl *d, uint32_t n) {
    if (!k->version->has_byte_arrays || d->kind != LD_DEF || d->params != k->nil ||
        !((d->name == k->byte_size && n == 1) || (d->name == k->byte_get && n == 2))) return false;
    LeanTerm nat = mono(k, k->nat), arr = mono(k, k->byte_array);
    return d->type == arrow(k, arr, n == 1 ? nat : arrow(k, nat, nat));
}

static LeanTerm read_byte(LeanKernel *k, LeanTerm call, LeanTerm fn, uint32_t n) {
    LeanTerm literal = lean_arg(k, call, n-1);
    if (tag(k, literal) != L_BYTES || !lean_literal_type(k, literal)) return 0;
    LeanTerm value = first(k, literal);
    size_t size;
    stored(k, value, &size);
    if (size > UINT32_MAX) return 0;
    uint32_t answer = (uint32_t)size;
    if (n == 2) {
        CettaBigInteger index;
        cetta_big_init(&index);
        int64_t i;
        bool ok = lean_decode_nat(k, second(k, call), &index);
        answer = ok && cetta_big_fits_i64(&index, &i) && i >= 0 && (uint64_t)i < size ?
            stored(k, value, &size)[i] : 0;
        cetta_big_free(&index);
        if (!ok) return 0;
    }
    LeanTerm arg = bytes(k, value);
    if (!arg) return 0;
    LeanTerm application = app(k, fn, arg), result = numeral(k, answer);
    if (n == 2) application = app(k, application, second(k, call));
    return lean_observe(k, k->nil, application, result) ? result : 0;
}

bool lean_natural_operation(LeanKernel *k, const LeanDecl *d, uint32_t n) {
    if (d->name == k->nat_succ && d->kind == LD_CTOR) return n == 1 && lean_naturals_installed(k);
    return d->arithmetic ? n == lean_arithmetic_arity(d->arithmetic) : byte_operation(k, d, n);
}

bool lean_is_addition(LeanKernel *k, LeanTerm term) {
    if (tag(k, term) != L_APP || tag(k, first(k, term)) != L_APP) return false;
    LeanTerm f = first(k, first(k, term));
    if (tag(k, f) != L_CONST || second(k, f) != k->nil) return false;
    const LeanDecl *d = lean_find(k, first(k, f));
    return d && d->arithmetic == ADD;
}

/* Nonzero powers cannot equal zero regardless of the natural exponent. */
bool lean_power_nonzero(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (tag(k, b) != L_NAT || first(k, b) != small(k, 0) || tag(k, a) != L_APP ||
        tag(k, second(k, a)) != L_NAT || tag(k, first(k, a)) != L_APP) return false;
    LeanTerm x = second(k, first(k, a));
    const LeanDecl *f = lean_root_decl(k, a);
    return f && f->arithmetic == POW && tag(k, first(k, first(k, a))) == L_CONST &&
           tag(k, x) == L_NAT && first(k, x) != small(k, 0);
}

/* A blocked comparison may involve a primitive that the reference kernel
 * computes by name. Decline an unlicensed but matching equation. A failure
 * of both interpretations can be explained without granting the primitive
 * any authority. Only the diagnostic path calls this after conversion. */
const char *lean_blocked_nat(LeanKernel *k, LeanTerm call, LeanTerm claimed) {
    if (tag(k, claimed) != L_NAT || tag(k, call) != L_APP) return NULL;
    LeanTerm fn = first(k, call);
    if (tag(k, fn) != L_APP) return NULL;
    LeanTerm head = first(k, fn);
    if (tag(k, head) != L_CONST || second(k, head) != k->nil) return NULL;
    const LeanDecl *d = lean_find(k, first(k, head));
    if (!d || (d->kind != LD_OPAQUE && d->kind != LD_AXIOM) || d->arithmetic || d->params != k->nil)
        return NULL;
    LeanTerm nat = mono(k, k->nat);
    if (d->type != arrow(k, nat, arrow(k, nat, nat)) || !lean_naturals_installed(k)) return NULL;
    unsigned op = NONE;
    for (unsigned i = ADD; i <= SHL; ++i)
        if (d->name == lean_suffix(k, k->nat, operations[i])) op = i;
    if (!op) return NULL;

    CettaBigInteger x, y, n, z;
    cetta_big_init(&x);
    cetta_big_init(&y);
    cetta_big_init(&n);
    cetta_big_init(&z);
    const char *why = NULL;
    if (lean_decode_nat(k, second(k, fn), &x) && lean_decode_nat(k, second(k, call), &y) &&
        lean_decode_nat(k, claimed, &n)) {
        uint64_t bits, width;
        int64_t count = 0;
        LeanTerm boolean = 0;
        const char *different = "conversion: opaque natural operation disagrees with numeral";
        if ((op == POW || (op == SHL && cetta_big_sign(&x))) &&
            (!cetta_big_fits_i64(&y, &count) || (uint64_t)count > UINT32_MAX)) {
            /* The reference kernel checks the count before exponentiation,
             * and before a left shift only for a nonzero operand. */
            why = "conversion: natural count out of range";
        } else if ((op == POW || op == SHL) && cetta_big_sign(&x) &&
                   cetta_big_bit_length(&x, &bits) && cetta_big_bit_length(&n, &width) &&
                   (op == SHL ? bits + (uint64_t)count != width :
                    !width || (bits > 1 && (uint64_t)count > (width - 1) / (bits - 1)))) {
            /* A positive x is at least 2^(bits-1). Compare lengths before
             * materialising an answer much larger than the claim. */
            why = different;
        } else if (lean_compute_nat(k, op, 0, &x, &y, &z, &boolean) && cetta_big_cmp(&z, &n))
            why = different;
    }
    cetta_big_free(&x);
    cetta_big_free(&y);
    cetta_big_free(&n);
    cetta_big_free(&z);
    return why;
}

/* Before allocating, check that the result fits the representation and
 * available memory, and charge its packed byte size against any explicit
 * work budget. Check before multiplying so neither the bit count nor the
 * byte count can overflow. */
static bool output_fits(LeanKernel *k, uint64_t bits, uint64_t scale, uint64_t extra) {
    bool counted = !scale || bits <= (UINT64_MAX - extra) / scale;
    uint64_t bound = counted ? bits * scale + extra : 0;
    uint64_t cost = bound ? 1 + (bound - 1) / 8 : 1;
    if (!counted)
        return lean_give_up(k, LEAN_TOO_LARGE, "memory");
    if (k->remaining != UINT64_MAX && cost > k->remaining)
        return lean_give_up(k, LEAN_TOO_LARGE, "literal work");
#if CETTA_BUILD_WITH_GMP
    if (bound / GMP_NUMB_BITS >= (uint64_t)(INT_MAX - 2))
        return lean_give_up(k, LEAN_TOO_LARGE, "memory");
#endif
    if (cost > SIZE_MAX / 4u)
        return lean_give_up(k, LEAN_TOO_LARGE, "memory");
#if CETTA_BUILD_WITH_GMP
    if (cost >= (UINT64_C(1) << 20)) {
        void *probe = malloc((size_t)cost * 2u);
        if (!probe)
            return lean_give_up(k, LEAN_TOO_LARGE, "memory");
        free(probe);
    }
#endif
    if (k->remaining != UINT64_MAX) k->remaining -= cost;
    k->work += cost;
    return true;
}

LeanTerm lean_natural_reduce(LeanKernel *k, LeanTerm source, bool expand) {
    if (expand && tag(k, source) == L_STRING)
        return !k->version->has_byte_arrays && lean_literal_type(k, source) ? characters(k, first(k, source)) : 0;
    if (expand && tag(k, source) == L_BYTES) {
        const LeanDecl *d = lean_find(k, k->byte_array);
        return d && (d->features & LEAN_ETA) && lean_literal_type(k, source) ? bytes(k, first(k, source)) : 0;
    }
    CettaBigInteger x, y, z, one;
    cetta_big_init(&x);
    cetta_big_init(&y);
    cetta_big_init(&z);
    cetta_big_init(&one);
    LeanTerm out = 0;
    if (expand) {
        if (tag(k, source) != L_NAT || !lean_naturals_installed(k) || !lean_decode_nat(k, source, &x)) goto done;
        if (!cetta_big_sign(&x)) out = mono(k, k->nat_zero);
        else if (cetta_big_set_i64(&one, 1) && cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, &z, &x, &one))
            out = app(k, mono(k, k->nat_succ), lean_encode_nat(k, &z));
        goto done;
    }
    uint32_t n;
    LeanTerm head = lean_spine(k, source, &n);
    if (tag(k, head) != L_CONST || second(k, head) != k->nil) goto done;
    const LeanDecl *d = lean_find(k, first(k, head));
    if (!d || !lean_natural_operation(k, d, n)) goto done;
    if (d->kind == LD_DEF && !d->arithmetic) {
        out = read_byte(k, source, head, n);
        goto done;
    }
    if (!lean_decode_nat(k, lean_arg(k, source, n-1), &x) ||
        (n == 2 && !lean_decode_nat(k, second(k, source), &y))) goto done;
    LeanTerm boolean = 0;
    if (lean_compute_nat(k, d->arithmetic, d->radix, &x, &y, &z, &boolean))
        out = boolean ? mono(k, boolean) : lean_encode_nat(k, &z);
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
    uint64_t bits, size;
    bool ok = lean_decode_nat(k, radix, &base) && cetta_big_bit_length(&base, &bits) &&
              cetta_big_bit_length(x, &size);
    if (ok) {
        int64_t n;
        if (!bits) ok = cetta_big_set_i64(out, 0);
        else if (bits == 1) ok = cetta_big_abs(out, x);
        else if (!cetta_big_fits_i64(y, &n))
            ok = left ? lean_give_up(k, LEAN_TOO_LARGE, "literal exponent") : cetta_big_set_i64(out, 0);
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
    uint64_t bits;
    switch (op) {
    case NONE: ok = cetta_big_set_i64(&one, 1) && cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, z, x, &one); break;
    case PRED: ok = !cetta_big_sign(x) || (cetta_big_set_i64(&one, 1) && cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, z, x, &one)); break;
    case LOG2:
        ok = cetta_big_bit_length(x, &bits) && bits <= INT64_MAX &&
             cetta_big_set_i64(z, bits ? (int64_t)bits-1 : 0);
        break;
    case ADD: ok = cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, z, x, y); break;
    case SUB: ok = cetta_big_cmp(x, y) < 0 || cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, z, x, y); break;
    case MUL: ok = cetta_big_operation(CETTA_EXACT_INTEGER_V1_MUL, z, x, y); break;
    case DIV: ok = !cetta_big_sign(y) || cetta_big_operation(CETTA_EXACT_INTEGER_V1_FQUOT, z, x, y); break;
    case GCD: ok = cetta_big_gcd(z, x, y); break;
    case MOD: case MOD_CORE:
        ok = cetta_big_sign(y) ? cetta_big_operation(CETTA_EXACT_INTEGER_V1_FREM, z, x, y)
                               : cetta_big_abs(z, x);
        break;
    case SHR:
        if (radix) { ok = scale_nat(k, false, radix, x, y, z); break; }
        ok = !cetta_big_fits_i64(y, &exponent) ||
             (cetta_big_bit_length(x, &bits) &&
              ((uint64_t)exponent >= bits || cetta_big_fdiv_2exp(z, x, (uint64_t)exponent)));
        break;
    case LAND: case LOR: case XOR:
        ok = cetta_big_bitwise(z, op == LAND ? CETTA_DECINT_AND :
                               op == LOR ? CETTA_DECINT_OR : CETTA_DECINT_XOR, x, y);
        break;
    case POW: case SHL:
        if (radix) { ok = scale_nat(k, true, radix, x, y, z); break; }
        if (!cetta_big_sign(x)) ok = cetta_big_set_i64(z, op == POW && !cetta_big_sign(y));
        else if (!cetta_big_bit_length(x, &bits)) ok = false;
        else if (op == POW && bits == 1) ok = cetta_big_set_i64(z, 1);
        else if (!cetta_big_fits_i64(y, &exponent)) lean_give_up(k, LEAN_TOO_LARGE, "literal exponent");
        else if (op == POW)
            ok = output_fits(k, bits, (uint64_t)exponent, 0) &&
                 cetta_big_pow(z, x, (uint64_t)exponent);
        else ok = output_fits(k, bits, 1, (uint64_t)exponent) &&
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
    return ok || lean_fail(k, LEAN_RESOURCE, "memory");
}
