/* The public encoding of a declaration is independent of evidence.
 * Index zero denotes the world. Siblings may reuse a name. A binder
 * reserves its own name in both the domain and the body. */
#include "lean_mm0.h"
#include "lean_arithmetic.h"
#include "utf8.h"

static LeanTerm expand(LeanClaim *c, LeanTerm e) {
    LeanKernel *k = c->k;
    TcTermMemo *memo = &c->history->expanded;
    LeanTerm out = tc_memo_get(memo, e);
    if (out) return out;
    if (!receipt_tick(c)) return 0;
    switch (tag(k, e)) {
    case L_LAM: case L_PI: {
        LeanTerm a = expand(c, domain(k, e)), b = expand(c, body_of(k, e));
        out = tag(k, e) == L_PI ? pi(k, a, b) : lam(k, a, b);
        break;
    }
    case L_LET: {
        LeanTerm value = expand(c, second(k, e)), body = expand(c, body_of(k, e));
        out = lean_term(k, tc_binder_substitute(k->binder, body, value));
        break;
    }
    case L_APP: out = app(k, expand(c, first(k, e)), expand(c, second(k, e))); break;
    case L_PROJ: out = projection(k, first(k, e), index_of(k, second(k, e)), expand(c, third(k, e))); break;
    default: out = e; break;
    }
    return cached(c, memo, e, out);
}

LeanTerm receipt_zeta(LeanClaim *c, LeanTerm ctx, LeanTerm x) {
    LeanKernel *k = c->k;
    if (!ctx || !x) return 0;
    if (ctx == k->nil) return expand(c, x);
    uint64_t key = lean_key(ctx, x);
    LeanTerm out = tc_memo_get(&c->history->expanded, key);
    if (out) return out;
    out = expand(c, x);
    uint32_t keep = 0;
    for (LeanTerm it = ctx; it != k->nil; it = first(k, it)) {
        if (!receipt_tick(c) || !it) return 0;
        LeanTerm value = third(k, it);
        if (!value) ++keep;
        else out = lean_term(k, tc_binder_substitute_at(k->binder, out, keep, expand(c, value)));
    }
    return cached(c, &c->history->expanded, key, out);
}

Form receipt_num(LeanClaim *c, uint32_t n) {
    Form v = c->zero;
    for (; n; --n) {
        if (!receipt_tick(c)) return 0;
        v = FORM(c, "next", v);
    }
    return v;
}

/* The binary digits of a natural number, the lowest one first. */
static bool binary_digits(LeanClaim *c, LeanTerm literal, CettaByteBuffer *out) {
    CettaBigInteger n;
    cetta_big_init(&n);
    bool ok = lean_decode_nat(c->k, literal, &n);
    while (ok && cetta_big_sign(&n))
        ok = receipt_tick(c) && cetta_byte_buffer_append_byte(out, (uint8_t)cetta_big_mod_u64(&n, 2)) &&
             cetta_big_fdiv_2exp(&n, &n, 1);
    cetta_big_free(&n);
    if (!ok) resource(c, "MMB numeral");
    return ok;
}

static Form name_form(LeanClaim *c, LeanTerm name) {
    LeanKernel *k = c->k;
    if (name == k->anonymous) return CONST(c, "anon");
    Form parent = receipt_name(c, first(k, name)), bits = CONST(c, "endBits");
    if (tag(k, name) == L_NUMBER) {
        CettaByteBuffer digits = {0};
        bool ok = binary_digits(c, LEAN_NODE(k, L_NAT, second(k, name)), &digits);
        for (size_t i = digits.len; ok && i; --i) bits = FORM(c, digits.bytes[i-1] ? "bitOne" : "bitZero", bits);
        cetta_byte_buffer_free(&digits);
        return ok ? FORM(c, "numName", parent, bits) : 0;
    }
    if (tag(k, name) != L_NAME) return outside(c, "MMB constant name");
    size_t len;
    const unsigned char *s = (const unsigned char *)tc_bytes(k->terms, second(k, name), &len);
    bits = FORM(c, "bitOne", bits);
    for (size_t j = 0; j < len; ++j) {
        if (!receipt_tick(c)) return 0;
        for (int i = 7; i >= 0; --i)
            bits = FORM(c, (s[j] >> i) & 1 ? "bitOne" : "bitZero", bits);
    }
    return FORM(c, "strName", parent, bits);
}

Form receipt_name(LeanClaim *c, LeanTerm name) {
    Form known = tc_memo_get(&c->names, name);
    if (known) return known;
    if (!receipt_tick(c)) return 0;
    Form encoded = name_form(c, name);
    if (encoded) lean_put(c->k, &c->original, encoded, name);
    return cached(c, &c->names, name, encoded);
}

Form receipt_level(LeanClaim *c, LeanTerm l, LeanTerm params) {
    LeanKernel *k = c->k;
    if (l == k->zero) return c->base;
    uint64_t key = lean_key(params, l);
    Form x = tc_memo_get(&c->levels, key);
    if (x) return x;
    if (!receipt_tick(c)) return 0;
    LeanTag op = tag(k, l);
    LeanTerm a = first(k, l);
    if (op == L_PARAM) {
        uint32_t i = 0;
        while (i < width(k, params) && part(k, params, i) != a) ++i;
        if (i == width(k, params)) return outside(c, "MMB universe parameter");
        x = FORM(c, "param", receipt_num(c, i));
    } else if (op == L_SUCC) x = FORM(c, "succ", receipt_level(c, a, params));
    else if (op == L_MAX || op == L_IMAX)
        x = FORM(c, op == L_MAX ? "join" : "imax", receipt_level(c, a, params),
                 receipt_level(c, second(k, l), params));
    else return outside(c, "MMB level");
    return cached(c, &c->levels, key, x);
}

Form receipt_levels(LeanClaim *c, LeanTerm ls, LeanTerm params) {
    Form xs = c->nil;
    for (uint32_t i = width(c->k, ls); i; --i)
        xs = FORM(c, "cons", receipt_level(c, part(c->k, ls, i-1), params), xs);
    return xs;
}

Form receipt_binary(LeanClaim *c, uint64_t n) {
    if (!n) return CONST(c, "b0");
    Form x = CONST(c, "p1");
    for (int i = 62 - __builtin_clzll(n); i >= 0; --i)
        x = FORM(c, (n >> i) & 1 ? "pI" : "pO", x);
    return FORM(c, "bpos", x);
}

static Form natural(LeanClaim *c, LeanTerm x) {
    LeanKernel *k = c->k;
    LeanTerm digits = first(k, x);
    if (tc_kind(k->terms, digits) == TC_INTEGER) return receipt_binary(c, (uint64_t)tc_value(k->terms, digits));
    CettaByteBuffer b = {0};
    bool ok = binary_digits(c, x, &b);
    Form pos = CONST(c, "p1");
    if (ok && b.len) {
        for (size_t i = b.len-1; i; --i)
            pos = FORM(c, b.bytes[i-1] ? "pI" : "pO", pos);
    }
    cetta_byte_buffer_free(&b);
    return ok ? FORM(c, "bpos", pos) : 0;
}

static Form string_chars(LeanClaim *c, LeanTerm value) {
    size_t n;
    const uint8_t *s = (const uint8_t *)tc_bytes(c->k->terms, value, &n);
    Form list = CONST(c, "cpNil");
    while (n) {
        if (!receipt_tick(c)) return 0;
        size_t pos = n - 1;
        uint32_t scalar, bytes;
        while (pos && ((unsigned char)s[pos] & 0xC0) == 0x80) --pos;
        if (!cetta_utf8_decode_one(s, n, pos, &scalar, &bytes) || bytes != n-pos)
            return outside(c, "MMB Unicode scalar");
        list = FORM(c, "cpCons", receipt_binary(c, scalar), list);
        n = pos;
    }
    return list;
}

/* MM0's theorem side condition counts every occurrence, even under a
 * binder. Reserve the high bit for the memo entry's presence. */
uint64_t receipt_names(LeanClaim *c, Form x) {
    if (!x || !receipt_tick(c)) return 0;
    if (x == c->ambient) return c->ambient_names;
    if (x < c->slots && c->occurs[x]) return c->occurs[x] & MMB_TYPE_DEPS_MASK;
    if (mmb_is_variable(&c->graph, x)) {
        int64_t i = tc_value(c->graph.terms, x);
        return i > 0 && i <= MMB_MAX_BOUND ? UINT64_C(1) << (i-1) : 0;
    }
    uint64_t bits = 0;
    if (!named(c, x, "constant") && !named(c, x, "univ") &&
        !named(c, x, "natLit") && !named(c, x, "strLit")) {
        uint32_t n = tc_length(c->graph.terms, x);
        for (uint32_t i = 1; i < n; ++i)
            bits |= receipt_names(c, tc_item(c->graph.terms, x, i));
    }
    if (x >= c->slots) {
        size_t before = c->slots;
        if (!lean_reserve(c->k, (void **)&c->occurs, &c->slots, (size_t)x+1, sizeof(uint64_t))) return 0;
        memset(c->occurs+before, 0, (c->slots-before)*sizeof(uint64_t));
    }
    c->occurs[x] = bits | MMB_TYPE_BOUND_BIT;
    return bits;
}

Form receipt_fresh(LeanClaim *c, uint64_t used) {
    used |= c->reserved;
    if ((used & MMB_TYPE_DEPS_MASK) == MMB_TYPE_DEPS_MASK) return resource(c, "MMB bound variables");
    return variable(c, (uint32_t)__builtin_ctzll(~used)+1);
}

Form receipt_expr(LeanClaim *c, LeanTerm e, LeanTerm params, Form scope, uint64_t avoid) {
    LeanKernel *k = c->k;
    if (!e || !scope || !receipt_tick(c)) return 0;
    TcTerms *terms = c->graph.terms;
    Form key = tc_expression(terms, (Form[]){variable(c, e), variable(c, params),
                                              scope, tc_integer(terms, (int64_t)avoid)}, 4);
    if (!key) return resource(c, "MMB encoding table");
    Form x = tc_memo_get(&c->encoding, key);
    if (x) return x;
    LeanTerm a = first(k, e), b = second(k, e);
    switch (tag(k, e)) {
    case L_VAR: {
        for (uint32_t i = index_of(k, a); scope && scope != c->empty && scope != c->ambient && i; --i)
            scope = operand(c, scope, 0);
        if (!scope || scope == c->empty || scope == c->ambient) return outside(c, "MMB variable scope");
        x = operand(c, scope, 1);
        break;
    }
    case L_SORT: x = FORM(c, "univ", receipt_level(c, a, params)); break;
    case L_CONST: x = FORM(c, "constant", receipt_name(c, a), receipt_levels(c, b, params)); break;
    case L_APP: x = FORM(c, "app", receipt_expr(c, a, params, scope, avoid),
                         receipt_expr(c, b, params, scope, avoid)); break;
    case L_LAM: case L_PI: {
        Form v = receipt_fresh(c, avoid);
        avoid |= receipt_names(c, v);
        Form domain = receipt_expr(c, a, params, scope, avoid);
        Form next = FORM(c, "push", scope, v, domain);
        x = FORM(c, tag(k, e) == L_LAM ? "lam" : "pi", v, domain,
                 receipt_expr(c, body_of(k, e), params, next, avoid));
        break;
    }
    case L_PROJ: x = FORM(c, "proj", receipt_name(c, a), receipt_num(c, index_of(k, b)),
                          receipt_expr(c, third(k, e), params, scope, avoid)); break;
    case L_NAT: x = FORM(c, "natLit", natural(c, e)); break;
    case L_STRING: x = FORM(c, "strLit", string_chars(c, a)); break;
    default: return outside(c, "MMB expression");
    }
    if (tag(k, e) == L_NAT || tag(k, e) == L_STRING) cached(c, &c->original, x, e);
    return cached(c, &c->encoding, key, x);
}

/* Read the intermediate type of a transported step in the same scope.
 * Substitution can change its spelling and reveal a new conversion, for
 * instance a lambda body can expose the definition of its return type.
 * Names and literals are looked up in this statement's own syntax. */
static uint32_t number_of(LeanClaim *c, Form n) {
    uint32_t i = 0;
    while (n && n != c->zero) { n = operand(c, n, 0); ++i; }
    if (!n) outside(c, "MMB numeral readback");
    return i;
}

static LeanTerm level_of(LeanClaim *c, Form x) {
    LeanKernel *k = c->k;
    if (!x || !receipt_tick(c)) return 0;
    if (x == c->base) return k->zero;
    Form a = operand(c, x, 0);
    if (named(c, x, "param")) {
        LeanTerm u = part(k, k->parameters, number_of(c, a));
        if (!u) return outside(c, "MMB parameter readback");
        return LEAN_NODE(k, L_PARAM, u);
    }
    LeanTerm left = level_of(c, a);
    if (named(c, x, "succ")) return succ(k, left);
    return LEAN_NODE(k, named(c, x, "imax") ? L_IMAX : L_MAX, left, level_of(c, operand(c, x, 1)));
}

static LeanTerm levels_of(LeanClaim *c, Form ls) {
    LeanKernel *k = c->k;
    LeanTerm *vec = NULL;
    size_t n = 0, cap = 0;
    while (ls && ls != c->nil) {
        if (!lean_reserve(k, (void **)&vec, &cap, n+1, sizeof(*vec))) break;
        vec[n++] = level_of(c, operand(c, ls, 0));
        ls = operand(c, ls, 1);
    }
    LeanTerm out = ls == c->nil ? lean_vector(k, vec, (uint32_t)n) : 0;
    free(vec);
    return out;
}

LeanTerm receipt_read(LeanClaim *c, Form g, Form t) {
    if (!t || !receipt_tick(c)) return 0;
    LeanKernel *k = c->k;
    uint64_t key = lean_key(g, t);
    LeanTerm out = tc_memo_get(&c->original, key);
    if (out) return out;
    Form x = operand(c, t, 0), a = operand(c, t, 1), b = operand(c, t, 2);
    if (mmb_is_variable(&c->graph, t)) {
        uint32_t i = 0;
        for (Form it = g; it && it != c->empty; it = operand(c, it, 0), ++i)
            if (operand(c, it, 1) == t) return var(k, i);
        return outside(c, "MMB scope readback");
    } else if (named(c, t, "univ")) out = sort(k, level_of(c, x));
    else if (named(c, t, "constant"))
        out = constant(k, tc_memo_get(&c->original, x), levels_of(c, a));
    else if (named(c, t, "app")) out = app(k, receipt_read(c, g, x), receipt_read(c, g, a));
    else if (named(c, t, "proj"))
        out = projection(k, tc_memo_get(&c->original, x), number_of(c, a), receipt_read(c, g, b));
    else if (named(c, t, "lam") || named(c, t, "pi")) {
        LeanTerm dom = receipt_read(c, g, a);
        LeanTerm body = receipt_read(c, FORM(c, "push", g, x, a), b);
        out = named(c, t, "lam") ? lam(k, dom, body) : pi(k, dom, body);
    } else out = tc_memo_get(&c->original, t);
    if (!out) return outside(c, "MMB literal readback");
    return cached(c, &c->original, key, out);
}

LeanTerm receipt_context(LeanClaim *c, Form g) {
    if (g == c->empty || (g && g == c->ambient)) return c->k->nil;
    if (!g || !receipt_tick(c)) return 0;
    LeanTerm out = tc_memo_get(&c->original, g);
    if (out) return out;
    Form parent = operand(c, g, 0);
    out = extend(c->k, receipt_context(c, parent), receipt_read(c, parent, operand(c, g, 2)));
    return cached(c, &c->original, g, out);
}
