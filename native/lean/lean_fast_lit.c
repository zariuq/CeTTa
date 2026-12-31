/* Literals, BigInt Arithmetic & Open-Equation Recognition
 * Exact 1-to-1 semantics of native/lean/lean_literal.c on 16-byte FastExpr.
 * NEVER trusts Prelude/Nat names without proving the exact open recursion equations! */
#include "lean_fast.h"
#include "utf8.h"
#include <limits.h>
#include <stdlib.h>
#include <string.h>

static const char *const g_nat_ops[NAT_OPS] = {
    NULL, "pred", "add", "sub", "mul", "pow", "shiftLeft", "beq", "ble",
    "div", "mod", "shiftRight", "land", "lor", "xor", "log2", "gcd", "modCore"
};

/* Helpers for building closed/open expressions on the ephemeral slab */
static inline FExpr e_mono(FastKernel *k, FName nm) { return fk_mk_const(k, nm, NULL, 0, 1); }
static inline FExpr e_const1(FastKernel *k, FName nm, FLevel u) { return fk_mk_const(k, nm, &u, 1, 1); }
static inline FExpr e_app2(FastKernel *k, FExpr f, FExpr a, FExpr b) {
    return fk_mk_app(k, fk_mk_app(k, f, a, 1), b, 1);
}
static inline FExpr e_app3(FastKernel *k, FExpr f, FExpr a, FExpr b, FExpr c) {
    return fk_mk_app(k, e_app2(k, f, a, b), c, 1);
}
/* Non-dependent arrow A -> B when B has no loose bvars (or shift B by 1!) */
static FExpr shift_bvars(FastKernel *k, FExpr e, uint32_t cutoff, uint32_t by) {
    const FastExpr *nd = fk_node(k, e);
    if (nd->lbb <= cutoff && nd->lbb < 65535u) return e;
    FastExpr c = *nd;
    switch ((FExprTag)c.tag) {
    case FE_BVAR: return c.a >= cutoff ? fk_mk_bvar(k, c.a + by, 1) : e;
    case FE_APP: {
        FExpr f = shift_bvars(k, c.a, cutoff, by), a = shift_bvars(k, c.b, cutoff, by);
        return (f == c.a && a == c.b) ? e : fk_mk_app(k, f, a, 1);
    }
    case FE_LAM: {
        FExpr d = shift_bvars(k, c.a, cutoff, by), b = shift_bvars(k, c.b, cutoff + 1u, by);
        return (d == c.a && b == c.b) ? e : fk_mk_lam(k, d, b, 1);
    }
    case FE_PI: {
        FExpr d = shift_bvars(k, c.a, cutoff, by), b = shift_bvars(k, c.b, cutoff + 1u, by);
        return (d == c.a && b == c.b) ? e : fk_mk_pi(k, d, b, 1);
    }
    case FE_LET: {
        FExpr t = shift_bvars(k, c.a, cutoff, by), v = shift_bvars(k, c.b, cutoff, by),
              b = shift_bvars(k, c.extra, cutoff + 1u, by);
        return (t == c.a && v == c.b && b == c.extra) ? e : fk_mk_let(k, t, v, b, 1);
    }
    case FE_PROJ: {
        FExpr o = shift_bvars(k, c.extra, cutoff, by);
        return o == c.extra ? e : fk_mk_proj(k, c.a, c.b, o, 1);
    }
    default: return e;
    }
}

static inline FExpr e_arrow(FastKernel *k, FExpr a, FExpr b) {
    return fk_mk_pi(k, a, shift_bvars(k, b, 0, 1), 1);
}

static FExpr e_spine(const FastKernel *k, FExpr e, uint32_t *argc) {
    uint32_t n = 0;
    while (fk_node(k, e)->tag == FE_APP) { e = fk_node(k, e)->a; ++n; }
    *argc = n;
    return e;
}

static FExpr e_arg(const FastKernel *k, FExpr e, uint32_t from_right) {
    while (from_right--) e = fk_node(k, e)->a;
    return fk_node(k, e)->b;
}

static bool declared_exact(FastKernel *k, FName nm, FExpr type) {
    const FastDecl *d = fk_find_decl(k, nm);
    return d && d->params_count == 0 && fk_expr_eq(k, d->type, type);
}

bool fk_naturals_installed(FastKernel *k) {
    if (k->nat_ok_epoch == k->cache_epoch) return true;
    const FastDecl *d = fk_find_decl(k, k->n_nat);
    if (!d || d->kind != LD_FAMILY || d->params_count != 0 ||
        !fk_expr_eq(k, d->type, k->e_type0) || d->ctors_count != 2 ||
        k->fn_pool[d->ctors_off] != k->n_nat_zero ||
        k->fn_pool[d->ctors_off + 1] != k->n_nat_succ) return false;
    FExpr n = e_mono(k, k->n_nat);
    if (declared_exact(k, k->n_nat_zero, n) && declared_exact(k, k->n_nat_succ, e_arrow(k, n, n))) {
        if (!k->is_worker) {
            k->e_nat_pers = fk_mk_const(k, k->n_nat, NULL, 0, 2);
            if (k->e_nat_pers) k->nat_ok_epoch = k->cache_epoch;
        }
        return true;
    }
    return false;
}

static FExpr list_of(FastKernel *k, FExpr elem) {
    return fk_mk_app(k, e_const1(k, k->n_list, 0), elem, 1);
}

static bool elements_installed(FastKernel *k, FName nm, FName of_nat) {
    FExpr c = e_mono(k, nm), lst = list_of(k, c);
    if (!declared_exact(k, nm, k->e_type0) ||
        !declared_exact(k, of_nat, e_arrow(k, e_mono(k, k->n_nat), c))) return false;
    FLevel z = 0;
    for (unsigned i = 0; i < 2; ++i) {
        const FastDecl *d = fk_find_decl(k, i ? k->n_cons : k->n_nil);
        if (!d || d->params_count != 1) return false;
        FExpr ty = fk_inst_levels(k, d->type, &k->fn_pool[d->params_off], &z, 1);
        FExpr rhs = i ? e_arrow(k, c, e_arrow(k, lst, lst)) : lst;
        if (fk_node(k, ty)->tag != FE_PI || !fk_expr_eq(k, fk_node(k, ty)->a, k->e_type0) ||
            !fk_expr_eq(k, fk_inst1(k, fk_node(k, ty)->b, c), rhs)) return false;
    }
    return true;
}

bool fk_strings_installed(FastKernel *k) {
    if (k->str_ok_epoch == k->cache_epoch) return true;
    if (elements_installed(k, k->n_char, k->n_char_of_nat) &&
        declared_exact(k, k->n_string, k->e_type0) &&
        declared_exact(k, k->n_string_of_list, e_arrow(k, list_of(k, e_mono(k, k->n_char)), e_mono(k, k->n_string)))) {
        if (!k->is_worker) {
            k->e_str_pers = fk_mk_const(k, k->n_string, NULL, 0, 2);
            if (k->e_str_pers) k->str_ok_epoch = k->cache_epoch;
        }
        return true;
    }
    return false;
}

static FExpr of_bytes_expr(FastKernel *k, FExpr lst) {
    const FastDecl *fam = fk_find_decl(k, k->n_byte_array);
    const FastDecl *arr = fk_find_decl(k, k->n_array_of_list);
    if (!fam || fam->kind != LD_FAMILY || fam->ctors_count != 1 ||
        !arr || arr->kind != LD_CTOR || arr->params_count != 1) return 0;
    FLevel z = 0;
    FExpr byte = e_mono(k, k->n_byte), whole = e_mono(k, k->n_byte_array);
    FExpr bytes = fk_mk_app(k, e_const1(k, arr->family, z), byte, 1);
    FExpr ty = fk_inst_levels(k, arr->type, &k->fn_pool[arr->params_off], &z, 1);
    if (fk_node(k, ty)->tag != FE_PI || !fk_expr_eq(k, fk_node(k, ty)->a, k->e_type0) ||
        !fk_expr_eq(k, fk_inst1(k, fk_node(k, ty)->b, byte), e_arrow(k, list_of(k, byte), bytes)))
        return 0;
    FName bctor = k->fn_pool[fam->ctors_off];
    if (!declared_exact(k, bctor, e_arrow(k, bytes, whole))) return 0;
    return fk_mk_app(k, e_mono(k, bctor), e_app2(k, e_const1(k, arr->name, z), byte, lst), 1);
}

static bool bytes_installed(FastKernel *k) {
    if (k->bytes_ok_epoch == k->cache_epoch) return true;
    if (elements_installed(k, k->n_byte, k->n_byte_of_nat) &&
        declared_exact(k, k->n_byte_array, k->e_type0) && of_bytes_expr(k, k->e_prop) != 0) {
        if (!k->is_worker) {
            k->e_bytes_pers = fk_mk_const(k, k->n_byte_array, NULL, 0, 2);
            if (k->e_bytes_pers) k->bytes_ok_epoch = k->cache_epoch;
        }
        return true;
    }
    return false;
}

FExpr fk_literal_type(FastKernel *k, FExpr src) {
    if (!fk_naturals_installed(k)) return 0;
    switch ((FExprTag)fk_node(k, src)->tag) {
    case FE_NAT:   return k->e_nat_pers ? k->e_nat_pers : e_mono(k, k->n_nat);
    case FE_STR:   return fk_strings_installed(k) ? (k->e_str_pers ? k->e_str_pers : e_mono(k, k->n_string)) : 0;
    case FE_BYTES: return k->version->has_byte_arrays && bytes_installed(k) ? (k->e_bytes_pers ? k->e_bytes_pers : e_mono(k, k->n_byte_array)) : 0;
    default: return 0;
    }
}

static FExpr expand_chars(FastKernel *k, uint32_t off, uint32_t len) {
    FExpr c = e_mono(k, k->n_char);
    FExpr xs = fk_mk_app(k, e_const1(k, k->n_nil, 0), c, 1);
    FExpr cons = fk_mk_app(k, e_const1(k, k->n_cons, 0), c, 1);
    FExpr of_nat = e_mono(k, k->n_char_of_nat);
    const uint8_t *s = (const uint8_t *)fk_bytes_ptr(k, off);
    size_t n = len;
    while (n) {
        if (!fk_tick(k)) return 0;
        size_t pos = n - 1u;
        while (pos && (s[pos] & 0xc0u) == 0x80u) --pos;
        uint32_t scalar, bytes;
        if (!cetta_utf8_decode_one(s, n, pos, &scalar, &bytes) || bytes != n - pos) return 0;
        xs = e_app2(k, cons, fk_mk_app(k, of_nat, fk_mk_nat_u32(k, scalar, 1), 1), xs);
        n = pos;
    }
    return fk_mk_app(k, e_mono(k, k->n_string_of_list), xs, 1);
}

static FExpr expand_bytes(FastKernel *k, uint32_t off, uint32_t len) {
    FExpr byte = e_mono(k, k->n_byte);
    FExpr xs = fk_mk_app(k, e_const1(k, k->n_nil, 0), byte, 1);
    FExpr cons = fk_mk_app(k, e_const1(k, k->n_cons, 0), byte, 1);
    FExpr of_nat = e_mono(k, k->n_byte_of_nat);
    const uint8_t *s = (const uint8_t *)fk_bytes_ptr(k, off);
    size_t n = len;
    while (n) {
        if (!fk_tick(k)) return 0;
        xs = e_app2(k, cons, fk_mk_app(k, of_nat, fk_mk_nat_u32(k, s[--n], 1), 1), xs);
    }
    return of_bytes_expr(k, xs);
}

/* Forward from lean_fast_check.c */
FExpr fk_constructor_type(FastKernel *k, FExpr type, FName name, uint32_t idx);

FExpr fk_literal_payload(FastKernel *k, FExpr src) {
    if (!k->version->has_byte_arrays) return 0;
    FastExpr nd = *fk_node(k, src);
    if (nd.tag == FE_BYTES) {
        if (!fk_literal_type(k, src)) return 0;
        FExpr bs = expand_bytes(k, nd.a, nd.b);
        return bs ? fk_node(k, bs)->b : 0;
    }
    if (nd.tag != FE_STR || !fk_literal_type(k, src) || !bytes_installed(k)) return 0;
    FExpr ty = fk_constructor_type(k, e_mono(k, k->n_string), k->n_string, 0);
    if (!ty || fk_node(k, ty)->tag != FE_PI || !fk_expr_eq(k, fk_node(k, ty)->a, e_mono(k, k->n_byte_array)))
        return 0;
    uint8_t *copy = nd.b ? malloc(nd.b) : NULL;
    if (nd.b && !copy) { fk_fail(k, LEAN_RESOURCE, "literal payload"); return 0; }
    if (nd.b) memcpy(copy, fk_bytes_ptr(k, nd.a), nd.b);
    FExpr out = fk_mk_bytes(k, copy ? copy : (const uint8_t *)"", nd.b, 1);
    free(copy);
    return out;
}

bool fk_encoding_check(FastKernel *k, FExpr src, FExpr *from, FExpr *to) {
    FastExpr nd = *fk_node(k, src);
    if (!k->version->has_byte_arrays || nd.tag != FE_STR || !fk_literal_payload(k, src)) return false;
    FExpr text = expand_chars(k, nd.a, nd.b);
    *from = text ? fk_mk_proj(k, k->n_string, 0, text, 1) : 0;
    *to = expand_bytes(k, nd.a, nd.b);
    return *from != 0 && *to != 0;
}

static bool byte_operation(FastKernel *k, const FastDecl *d, uint32_t n) {
    if (!k->version->has_byte_arrays || d->kind != LD_DEF || d->params_count != 0 ||
        !((d->name == k->n_byte_size && n == 1) || (d->name == k->n_byte_get && n == 2)))
        return false;
    FExpr nat = e_mono(k, k->n_nat), arr = e_mono(k, k->n_byte_array);
    return fk_expr_eq(k, d->type, e_arrow(k, arr, n == 1 ? nat : e_arrow(k, nat, nat)));
}

bool fk_natural_operation(FastKernel *k, const FastDecl *d, uint32_t n) {
    if (!d) return false;
    if (d->name == k->n_nat_succ && d->kind == LD_CTOR) return n == 1 && fk_naturals_installed(k);
    return d->arithmetic ? n == lean_arithmetic_arity(d->arithmetic) : byte_operation(k, d, n);
}

bool fk_is_addition(FastKernel *k, FExpr e) {
    if (fk_node(k, e)->tag != FE_APP) return false;
    FExpr f1 = fk_node(k, e)->a;
    if (fk_node(k, f1)->tag != FE_APP) return false;
    FExpr h = fk_node(k, f1)->a;
    const FastExpr *nh = fk_node(k, h);
    if (nh->tag != FE_CONST || nh->extra != 0) return false;
    const FastDecl *d = fk_find_decl(k, nh->a);
    return d && d->arithmetic == ADD;
}

bool fk_is_zero_numeral(const FastKernel *k, FExpr e) {
    const FastExpr *n = fk_node(k, e);
    if (n->tag == FE_CONST && n->extra == 0 && n->a == k->n_nat_zero) return true;
    return n->tag == FE_NAT && (n->flags & FE_F_SMALL_NAT) && n->a == 0;
}

bool fk_power_nonzero(FastKernel *k, FExpr a, FExpr b) {
    if (!fk_is_zero_numeral(k, b)) return false;
    if (fk_node(k, a)->tag != FE_APP || fk_node(k, fk_node(k, a)->b)->tag != FE_NAT) return false;
    FExpr f1 = fk_node(k, a)->a;
    if (fk_node(k, f1)->tag != FE_APP) return false;
    FExpr h = fk_node(k, f1)->a, x = fk_node(k, f1)->b;
    const FastExpr *nh = fk_node(k, h);
    if (nh->tag != FE_CONST || nh->extra != 0) return false;
    const FastDecl *d = fk_find_decl(k, nh->a);
    return d && d->arithmetic == POW && fk_node(k, x)->tag == FE_NAT && !fk_is_zero_numeral(k, x);
}

static bool output_fits(FastKernel *k, uint64_t bits, uint64_t scale, uint64_t extra) {
    bool counted = !scale || bits <= (UINT64_MAX - extra) / scale;
    uint64_t bound = counted ? bits * scale + extra : 0;
    uint64_t cost = bound ? 1u + (bound - 1u) / 8u : 1u;
    if (!counted)
        return fk_give_up(k, LEAN_TOO_LARGE, "memory");
    if (k->remaining != UINT64_MAX && cost > k->remaining)
        return fk_give_up(k, LEAN_TOO_LARGE, "literal work");
#if CETTA_BUILD_WITH_GMP
    if (bound / GMP_NUMB_BITS >= (uint64_t)(INT_MAX - 2))
        return fk_give_up(k, LEAN_TOO_LARGE, "memory");
#endif
    if (cost > SIZE_MAX / 4u)
        return fk_give_up(k, LEAN_TOO_LARGE, "memory");
#if CETTA_BUILD_WITH_GMP
    if (cost >= (UINT64_C(1) << 20)) {
        void *probe = malloc((size_t)cost * 2u);
        if (!probe)
            return fk_give_up(k, LEAN_TOO_LARGE, "memory");
        free(probe);
    }
#endif
    if (k->remaining != UINT64_MAX) k->remaining -= cost;
    k->work += cost;
    return true;
}

static bool scale_nat(FastKernel *k, bool left, uint8_t radix_kind, uint32_t radix_val,
                      const CettaBigInteger *x, const CettaBigInteger *y, CettaBigInteger *out) {
    if (!cetta_big_sign(y)) return cetta_big_abs(out, x);
    if (!cetta_big_sign(x)) return cetta_big_set_i64(out, 0);
    CettaBigInteger base, factor;
    cetta_big_init(&base); cetta_big_init(&factor);
    bool ok = (radix_kind == 1u) ? cetta_big_set_i64(&base, (int64_t)radix_val)
                                 : cetta_big_abs(&base, fk_big_ptr(k, radix_val));
    if (ok) {
        uint64_t bits = 0, sz = 0;
        int64_t n;
        if (!cetta_big_bit_length(&base, &bits) || !cetta_big_bit_length(x, &sz))
            ok = fk_fail(k, LEAN_RESOURCE, "bigint");
        else if (!bits) ok = cetta_big_set_i64(out, 0);
        else if (bits == 1) ok = cetta_big_abs(out, x);
        else if (!cetta_big_fits_i64(y, &n))
            ok = left ? fk_give_up(k, LEAN_TOO_LARGE, "literal exponent") : cetta_big_set_i64(out, 0);
        else if (!left && (uint64_t)n > (sz - 1u) / (bits - 1u)) ok = cetta_big_set_i64(out, 0);
        else ok = output_fits(k, bits, (uint64_t)n, sz) &&
                  cetta_big_pow(&factor, &base, (uint64_t)n) &&
                  cetta_big_operation(left ? CETTA_EXACT_INTEGER_V1_MUL : CETTA_EXACT_INTEGER_V1_FQUOT,
                                      out, x, &factor);
    }
    cetta_big_free(&base); cetta_big_free(&factor);
    return ok;
}

bool fk_compute_nat(FastKernel *k, unsigned op, uint8_t radix_kind, uint32_t radix_val,
                    const CettaBigInteger *x, const CettaBigInteger *y,
                    CettaBigInteger *z, FName *out_bool) {
    CettaBigInteger one;
    cetta_big_init(&one);
    *out_bool = 0;
    bool ok = false;
    int64_t exp;
    switch (op) {
    case NONE: ok = cetta_big_set_i64(&one, 1) && cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, z, x, &one); break;
    case PRED: ok = !cetta_big_sign(x) || (cetta_big_set_i64(&one, 1) && cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, z, x, &one)); break;
    case LOG2: {
        uint64_t bits = 0;
        ok = cetta_big_bit_length(x, &bits) && bits <= INT64_MAX &&
             cetta_big_set_i64(z, bits ? (int64_t)bits - 1 : 0);
        if (!ok && !k->status) fk_fail(k, LEAN_RESOURCE, "bigint");
        break;
    }
    case ADD: ok = cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, z, x, y); break;
    case SUB: ok = cetta_big_cmp(x, y) < 0 || cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, z, x, y); break;
    case MUL: ok = cetta_big_operation(CETTA_EXACT_INTEGER_V1_MUL, z, x, y); break;
    case DIV: ok = !cetta_big_sign(y) || cetta_big_operation(CETTA_EXACT_INTEGER_V1_FQUOT, z, x, y); break;
    case GCD: ok = cetta_big_gcd(z, x, y); break;
    case MOD: case MOD_CORE:
        ok = cetta_big_sign(y) ? cetta_big_operation(CETTA_EXACT_INTEGER_V1_FREM, z, x, y) : cetta_big_abs(z, x);
        break;
    case SHR: {
        if (radix_kind) { ok = scale_nat(k, false, radix_kind, radix_val, x, y, z); break; }
        uint64_t xbits = 0;
        if (!cetta_big_bit_length(x, &xbits)) { fk_fail(k, LEAN_RESOURCE, "bigint"); ok = false; break; }
        ok = !cetta_big_fits_i64(y, &exp) ||
             (uint64_t)exp >= xbits ||
             cetta_big_fdiv_2exp(z, x, (uint64_t)exp);
        break;
    }
    case LAND: case LOR: case XOR:
        ok = cetta_big_bitwise(z, op == LAND ? CETTA_DECINT_AND :
                                  op == LOR  ? CETTA_DECINT_OR  : CETTA_DECINT_XOR, x, y);
        break;
    case POW: case SHL: {
        if (radix_kind) { ok = scale_nat(k, true, radix_kind, radix_val, x, y, z); break; }
        uint64_t xbits = 0;
        if (!cetta_big_sign(x)) ok = cetta_big_set_i64(z, op == POW && !cetta_big_sign(y));
        else if (!cetta_big_bit_length(x, &xbits)) { fk_fail(k, LEAN_RESOURCE, "bigint"); ok = false; }
        else if (op == POW && xbits == 1) ok = cetta_big_set_i64(z, 1);
        else if (!cetta_big_fits_i64(y, &exp)) fk_give_up(k, LEAN_TOO_LARGE, "literal exponent");
        else if (op == POW)
            ok = output_fits(k, xbits, (uint64_t)exp, 0) &&
                 cetta_big_pow(z, x, (uint64_t)exp);
        else ok = output_fits(k, xbits, 1, (uint64_t)exp) &&
                  cetta_big_mul_2exp(z, x, (uint64_t)exp);
        break;
    }
    case BEQ: case BLE: {
        int cmp = cetta_big_cmp(x, y);
        bool t = (op == BEQ) ? (cmp == 0) : (cmp <= 0);
        *out_bool = t ? k->n_true : k->n_false;
        ok = true;
        break;
    }
    }
    cetta_big_free(&one);
    return ok;
}

static FExpr read_byte_op(FastKernel *k, FExpr call, FExpr fn, uint32_t n) {
    FExpr lit = e_arg(k, call, n - 1u);
    FastExpr nd = *fk_node(k, lit);
    if (nd.tag != FE_BYTES || !fk_literal_type(k, lit)) return 0;
    const uint8_t *data = (const uint8_t *)fk_bytes_ptr(k, nd.a);
    uint32_t sz = nd.b, ans = sz;
    if (n == 2) {
        CettaBigInteger idx; cetta_big_init(&idx);
        int64_t iv;
        bool ok = fk_decode_nat(k, fk_node(k, call)->b, &idx);
        ans = (ok && cetta_big_fits_i64(&idx, &iv) && iv >= 0 && (uint64_t)iv < sz) ? data[iv] : 0;
        cetta_big_free(&idx);
        if (!ok) return 0;
    }
    FExpr arg = expand_bytes(k, nd.a, nd.b);
    if (!arg) return 0;
    FExpr app = fk_mk_app(k, fn, arg, 1), res = fk_mk_nat_u32(k, ans, 1);
    if (n == 2) app = fk_mk_app(k, app, fk_node(k, call)->b, 1);
    return fk_def_eq(k, app, res, NULL) ? res : 0;
}

FExpr fk_natural_reduce(FastKernel *k, FExpr src, bool expand) {
    FastExpr nd = *fk_node(k, src);
    if (expand && nd.tag == FE_STR)
        return !k->version->has_byte_arrays && fk_literal_type(k, src) ? expand_chars(k, nd.a, nd.b) : 0;
    if (expand && nd.tag == FE_BYTES) {
        const FastDecl *d = fk_find_decl(k, k->n_byte_array);
        return d && (d->features & LEAN_ETA) && fk_literal_type(k, src) ? expand_bytes(k, nd.a, nd.b) : 0;
    }
    if (expand) {
        if (nd.tag != FE_NAT || !fk_naturals_installed(k)) return 0;
        if (nd.flags & FE_F_SMALL_NAT) {
            if (nd.a == 0) return e_mono(k, k->n_nat_zero);
            return fk_mk_app(k, e_mono(k, k->n_nat_succ), fk_mk_nat_u32(k, nd.a - 1u, 1), 1);
        }
        CettaBigInteger x, one, z;
        cetta_big_init(&x); cetta_big_init(&one); cetta_big_init(&z);
        FExpr out = 0;
        if (fk_decode_nat(k, src, &x)) {
            if (!cetta_big_sign(&x)) out = e_mono(k, k->n_nat_zero);
            else if (cetta_big_set_i64(&one, 1) && cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, &z, &x, &one))
                out = fk_mk_app(k, e_mono(k, k->n_nat_succ), fk_mk_nat_big(k, &z, 1), 1);
        }
        cetta_big_free(&x); cetta_big_free(&one); cetta_big_free(&z);
        return out;
    }
    uint32_t n;
    FExpr h = e_spine(k, src, &n);
    const FastExpr *nh = fk_node(k, h);
    if (nh->tag != FE_CONST || nh->extra != 0) return 0;
    const FastDecl *d = fk_find_decl(k, nh->a);
    if (!d || !fk_natural_operation(k, d, n)) return 0;
    if (d->kind == LD_DEF && !d->arithmetic) return read_byte_op(k, src, h, n);
    /* Fast uint32/uint64 path for small arithmetic! */
    FExpr a0 = e_arg(k, src, n - 1u), a1 = (n == 2) ? fk_node(k, src)->b : 0;
    const FastExpr *n0 = fk_node(k, a0), *n1 = a1 ? fk_node(k, a1) : NULL;
    bool s0 = (n0->tag == FE_NAT && (n0->flags & FE_F_SMALL_NAT)) ||
              (n0->tag == FE_CONST && n0->extra == 0 && n0->a == k->n_nat_zero);
    bool s1 = !a1 || (n1->tag == FE_NAT && (n1->flags & FE_F_SMALL_NAT)) ||
              (n1->tag == FE_CONST && n1->extra == 0 && n1->a == k->n_nat_zero);
    if (s0 && s1 && !d->radix_kind) {
        uint64_t x0 = (n0->tag == FE_NAT) ? (uint64_t)n0->a : 0u;
        uint64_t y0 = (a1 && n1->tag == FE_NAT) ? (uint64_t)n1->a : 0u;
        switch (d->arithmetic) {
        case NONE: if (x0 < UINT32_MAX) return fk_mk_nat_u32(k, (uint32_t)(x0 + 1u), 1); break;
        case PRED: return fk_mk_nat_u32(k, x0 ? (uint32_t)(x0 - 1u) : 0u, 1);
        case ADD:  if (x0 + y0 <= UINT32_MAX) return fk_mk_nat_u32(k, (uint32_t)(x0 + y0), 1); break;
        case SUB:  return fk_mk_nat_u32(k, x0 >= y0 ? (uint32_t)(x0 - y0) : 0u, 1);
        case MUL:  if (x0 * y0 <= UINT32_MAX) return fk_mk_nat_u32(k, (uint32_t)(x0 * y0), 1); break;
        case DIV:  return fk_mk_nat_u32(k, y0 ? (uint32_t)(x0 / y0) : 0u, 1);
        case MOD: case MOD_CORE: return fk_mk_nat_u32(k, y0 ? (uint32_t)(x0 % y0) : (uint32_t)x0, 1);
        case BEQ:  return e_mono(k, x0 == y0 ? k->n_true : k->n_false);
        case BLE:  return e_mono(k, x0 <= y0 ? k->n_true : k->n_false);
        case LAND: return fk_mk_nat_u32(k, (uint32_t)(x0 & y0), 1);
        case LOR:  return fk_mk_nat_u32(k, (uint32_t)(x0 | y0), 1);
        case XOR:  return fk_mk_nat_u32(k, (uint32_t)(x0 ^ y0), 1);
        case SHR:  return fk_mk_nat_u32(k, y0 >= 32 ? 0u : (uint32_t)(x0 >> y0), 1);
        case SHL:  if (y0 < 32 && (x0 << y0) <= UINT32_MAX) return fk_mk_nat_u32(k, (uint32_t)(x0 << y0), 1); break;
        default: break;
        }
    }
    CettaBigInteger x, y, z;
    cetta_big_init(&x); cetta_big_init(&y); cetta_big_init(&z);
    FExpr out = 0;
    if (fk_decode_nat(k, a0, &x) && (n != 2 || fk_decode_nat(k, a1, &y))) {
        FName bnm = 0;
        if (fk_compute_nat(k, d->arithmetic, d->radix_kind, d->radix_val, &x, &y, &z, &bnm))
            out = bnm ? e_mono(k, bnm) : fk_mk_nat_big(k, &z, 1);
    }
    cetta_big_free(&x); cetta_big_free(&y); cetta_big_free(&z);
    return out;
}

/* =========================================================================
 * Open-Equation Arithmetic & Lookup Recognition (ZERO name-trusting!)
 * ========================================================================= */

static FExpr op_const(FastKernel *k, unsigned code) {
    FName nm = fk_name_suffix(k, k->n_nat, g_nat_ops[code]);
    const FastDecl *d = fk_find_decl(k, nm);
    return (d && d->arithmetic == code) ? e_mono(k, nm) : 0;
}

static bool eq_open(FastKernel *k, FExpr lhs, FExpr rhs, FExpr type) {
    return fk_check(k, lhs, type, NULL) && fk_check(k, rhs, type, NULL) && fk_def_eq(k, lhs, rhs, NULL);
}

static bool recognize_basic_arith(FastKernel *k, FastDecl *d, unsigned op) {
    FExpr nat = e_mono(k, k->n_nat), zero = e_mono(k, k->n_nat_zero), s = e_mono(k, k->n_nat_succ);
    FExpr f = e_mono(k, d->name);
    if (op == PRED) {
        if (!fk_expr_eq(k, d->type, e_arrow(k, nat, nat))) return false;
        if (!fk_def_eq(k, fk_mk_app(k, f, zero, 1), fk_mk_nat_u32(k, 0, 1), NULL)) return false;
        uint32_t fv = fk_push_local(k, nat, 0);
        FExpr y = fk_mk_fvar(k, fv);
        bool ok = fk_def_eq(k, fk_mk_app(k, f, fk_mk_app(k, s, y, 1), 1), y, NULL);
        fk_pop_local(k, fv);
        return ok;
    }
    bool cmp = (op == BEQ || op == BLE);
    FExpr ret = cmp ? e_mono(k, k->n_bool) : nat;
    if (!fk_expr_eq(k, d->type, e_arrow(k, nat, e_arrow(k, nat, ret)))) return false;
    if (cmp) {
        if (!declared_exact(k, k->n_true, ret) || !declared_exact(k, k->n_false, ret)) return false;
        FExpr yes = e_mono(k, k->n_true), no = e_mono(k, k->n_false);
        if (!fk_def_eq(k, e_app2(k, f, zero, zero), yes, NULL)) return false;
        uint32_t fx = fk_push_local(k, nat, 0);
        FExpr x = fk_mk_fvar(k, fx), sx = fk_mk_app(k, s, x, 1);
        bool ok = fk_def_eq(k, e_app2(k, f, zero, sx), op == BLE ? yes : no, NULL) &&
                  fk_def_eq(k, e_app2(k, f, sx, zero), no, NULL);
        if (ok) {
            uint32_t fy = fk_push_local(k, nat, 0);
            FExpr y = fk_mk_fvar(k, fy), sy = fk_mk_app(k, s, y, 1);
            ok = fk_def_eq(k, e_app2(k, f, sx, sy), e_app2(k, f, x, y), NULL);
            fk_pop_local(k, fy);
        }
        fk_pop_local(k, fx);
        return ok;
    }
    if (op == ADD || op == SUB || op == MUL || op == POW) {
        FExpr dep = 0;
        if (op == SUB && !(dep = op_const(k, PRED))) return false;
        if (op == MUL && !(dep = op_const(k, ADD))) return false;
        if (op == POW && !(dep = op_const(k, MUL))) return false;
        uint32_t fx = fk_push_local(k, nat, 0);
        FExpr x = fk_mk_fvar(k, fx);
        FExpr base = (op == MUL) ? fk_mk_nat_u32(k, 0, 1) : (op == POW) ? fk_mk_nat_u32(k, 1, 1) : x;
        bool ok = fk_def_eq(k, e_app2(k, f, x, zero), base, NULL);
        if (ok) {
            uint32_t fy = fk_push_local(k, nat, 0);
            FExpr y = fk_mk_fvar(k, fy), sy = fk_mk_app(k, s, y, 1);
            FExpr rec = e_app2(k, f, x, y);
            FExpr rhs = (op == ADD) ? fk_mk_app(k, s, rec, 1) :
                        (op == SUB) ? fk_mk_app(k, dep, rec, 1) : e_app2(k, dep, rec, x);
            ok = fk_def_eq(k, e_app2(k, f, x, sy), rhs, NULL);
            fk_pop_local(k, fy);
        }
        fk_pop_local(k, fx);
        return ok;
    }
    if (op == SHL || op == SHR) {
        FExpr scale = op_const(k, op == SHL ? MUL : DIV);
        if (!scale) return false;
        uint32_t fx = fk_push_local(k, nat, 0);
        FExpr x = fk_mk_fvar(k, fx);
        bool ok = eq_open(k, e_app2(k, f, x, zero), x, nat);
        if (ok) {
            uint32_t fy = fk_push_local(k, nat, 0);
            FExpr y = fk_mk_fvar(k, fy), sy = fk_mk_app(k, s, y, 1);
            FExpr two = fk_mk_nat_u32(k, 2, 1);
            FExpr lhs = e_app2(k, f, x, sy);
            FExpr rhs = (op == SHL) ? e_app2(k, f, e_app2(k, scale, two, x), y)
                                    : e_app2(k, scale, e_app2(k, f, x, y), two);
            ok = eq_open(k, lhs, rhs, nat);
            if (!ok && op == SHL) {
                FExpr unit = fk_mk_nat_u32(k, 1, 1);
                FExpr fac = fk_whnf(k, e_app2(k, f, unit, unit), NULL);
                if (fac && fk_node(k, fac)->tag == FE_NAT) {
                    rhs = e_app2(k, f, e_app2(k, scale, fac, x), y);
                    ok = eq_open(k, lhs, rhs, nat);
                    if (ok && !fk_expr_eq(k, fac, two)) {
                        const FastExpr *fn = fk_node(k, fac);
                        d->radix_kind = (fn->flags & FE_F_SMALL_NAT) ? 1u : 2u;
                        d->radix_val  = fn->a;
                    }
                }
            }
            fk_pop_local(k, fy);
        }
        fk_pop_local(k, fx);
        return ok;
    }
    return false;
}

/* Full recognition of DIV / MOD / MOD_CORE / LOG2 / GCD / LAND / LOR / XOR */
static FExpr e_le_nat(FastKernel *k, FExpr x, FExpr y) {
    FExpr rel = e_const1(k, fk_name_cstr(k, "LE.le"), 0);
    return e_app2(k, e_app2(k, rel, e_mono(k, k->n_nat), e_mono(k, fk_name_cstr(k, "instLENat"))), x, y);
}

static FExpr e_eq_ty(FastKernel *k, FExpr ty, FExpr x, FExpr y) {
    return e_app3(k, e_const1(k, k->n_eq, fk_lvl_succ(k, 0)), ty, x, y);
}

static FExpr e_branches(FastKernel *k, bool dep, FExpr ty, FExpr prop, FExpr dec, FExpr yes, FExpr no) {
    FExpr c = e_const1(k, fk_name_cstr(k, dep ? "dite" : "ite"), fk_lvl_succ(k, 0));
    return e_app2(k, e_app3(k, c, ty, prop, dec), yes, no);
}

static bool two_verdicts_installed(FastKernel *k) {
    const FastDecl *d = fk_find_decl(k, fk_name_cstr(k, "Decidable"));
    if (!d || d->kind != LD_FAMILY || d->ctors_count != 2 || d->num_params != 1 || d->indices ||
        !fk_expr_eq(k, d->type, e_arrow(k, k->e_prop, k->e_type0))) return false;
    FName t = fk_name_cstr(k, "Decidable.isTrue"), f = fk_name_cstr(k, "Decidable.isFalse");
    const FastDecl *ct = fk_find_decl(k, t), *cf = fk_find_decl(k, f);
    return ct && cf && ct->kind == LD_CTOR && cf->kind == LD_CTOR &&
           ct->family == d->name && cf->family == d->name && ct->fields == 1 && cf->fields == 1;
}

static bool check_conditionals(FastKernel *k, bool dep) {
    bool sep = two_verdicts_installed(k);
    FExpr refl = e_mono(k, fk_name_cstr(k, "Bool.Reflects"));
    FExpr neg = e_mono(k, fk_name_cstr(k, "Not")), intro = e_mono(k, fk_name_cstr(k, "Decidable.intro"));
    FExpr is_t = e_mono(k, fk_name_cstr(k, "Decidable.isTrue")), is_f = e_mono(k, fk_name_cstr(k, "Decidable.isFalse"));
    uint32_t fa = fk_push_local(k, k->e_type0, 0); FExpr a = fk_mk_fvar(k, fa);
    uint32_t fp = fk_push_local(k, k->e_prop, 0);  FExpr p = fk_mk_fvar(k, fp);
    uint32_t ft = fk_push_local(k, dep ? e_arrow(k, p, a) : a, 0); FExpr t = fk_mk_fvar(k, ft);
    uint32_t fe = fk_push_local(k, dep ? e_arrow(k, fk_mk_app(k, neg, p, 1), a) : a, 0); FExpr e = fk_mk_fvar(k, fe);
    bool ok = true;
    for (unsigned ch = 0; ok && ch < 2; ++ch) {
        FExpr b = e_mono(k, ch ? k->n_true : k->n_false);
        FExpr hty = ch ? p : fk_mk_app(k, neg, p, 1);
        if (!sep && !eq_open(k, e_app2(k, refl, b, p), hty, k->e_prop)) { ok = false; break; }
        uint32_t fh = fk_push_local(k, hty, 0); FExpr h = fk_mk_fvar(k, fh);
        FExpr dec = sep ? e_app2(k, ch ? is_t : is_f, p, h) : e_app3(k, intro, p, b, h);
        FExpr taken = ch ? t : e;
        ok = eq_open(k, e_branches(k, dep, a, p, dec, t, e), dep ? fk_mk_app(k, taken, h, 1) : taken, a);
        fk_pop_local(k, fh);
    }
    fk_pop_local(k, fe); fk_pop_local(k, ft); fk_pop_local(k, fp); fk_pop_local(k, fa);
    return ok;
}

static bool check_decision_nat(FastKernel *k, FExpr x, FExpr y, unsigned op) {
    FExpr test = op_const(k, op);
    if (!test) return false;
    FExpr p = (op == BLE) ? e_le_nat(k, x, y) : e_eq_ty(k, e_mono(k, k->n_nat), x, y);
    FExpr b = e_app2(k, test, x, y);
    FExpr dec_fn = e_mono(k, fk_name_cstr(k, op == BLE ? "Nat.decLe" : "Nat.decEq"));
    FExpr decision = e_app2(k, dec_fn, x, y);
    FExpr dec_ty = fk_mk_app(k, e_mono(k, fk_name_cstr(k, "Decidable")), p, 1);
    if (two_verdicts_installed(k)) {
        FExpr u = fk_unfold_once(k, decision);
        uint32_t argc;
        FExpr hd = u ? e_spine(k, u, &argc) : 0;
        if (!u || argc != 5 || fk_node(k, hd)->tag != FE_CONST || fk_node(k, hd)->a != fk_name_cstr(k, "dite"))
            return false;
        FExpr bool_ty = e_mono(k, k->n_bool), truth = e_mono(k, k->n_true);
        FExpr eq_bt = e_eq_ty(k, bool_ty, b, truth);
        FExpr inst = e_mono(k, fk_name_cstr(k, "instDecidableEqBool"));
        FExpr rhs = e_branches(k, true, dec_ty, eq_bt, e_app2(k, inst, b, truth), e_arg(k, u, 1), e_arg(k, u, 0));
        if (!fk_expr_eq(k, u, rhs) || !eq_open(k, decision, rhs, dec_ty)) return false;
        for (unsigned ch = 0; ch < 2; ++ch) {
            FExpr ctor = e_mono(k, fk_name_cstr(k, ch ? "Decidable.isTrue" : "Decidable.isFalse"));
            FExpr br = e_arg(k, u, ch);
            if (fk_node(k, br)->tag != FE_LAM) return false;
            FExpr bd = fk_node(k, br)->b;
            if (fk_node(k, bd)->tag != FE_APP || !fk_expr_eq(k, fk_node(k, bd)->a, fk_mk_app(k, ctor, p, 1)))
                return false;
            FExpr val = ch ? truth : e_mono(k, k->n_false);
            FExpr q = e_app2(k, inst, val, truth);
            FExpr eqv = e_eq_ty(k, bool_ty, val, truth);
            FExpr res = fk_whnf(k, q, NULL);
            if (!res || fk_node(k, res)->tag != FE_APP ||
                !fk_expr_eq(k, fk_node(k, res)->a, fk_mk_app(k, ctor, eqv, 1)) ||
                !eq_open(k, q, res, fk_mk_app(k, e_mono(k, fk_name_cstr(k, "Decidable")), eqv, 1)))
                return false;
        }
        return true;
    }
    FExpr d = fk_whnf(k, decision, NULL);
    uint32_t argc;
    FExpr hd = e_spine(k, d, &argc);
    if (!d || argc != 3 || fk_node(k, hd)->tag != FE_CONST || fk_node(k, hd)->a != fk_name_cstr(k, "Decidable.intro"))
        return false;
    FExpr prf = fk_node(k, d)->b;
    FExpr intro = e_app3(k, e_mono(k, fk_name_cstr(k, "Decidable.intro")), p, b, prf);
    return fk_check(k, prf, e_app2(k, e_mono(k, fk_name_cstr(k, "Bool.Reflects")), b, p), NULL) &&
           eq_open(k, decision, intro, dec_ty);
}

static bool recognize_div_mod(FastKernel *k, FName fn_name, unsigned op) {
    bool is_mod = (op != DIV), wrap = (op == MOD);
    FExpr sub = op_const(k, SUB);
    if (!sub || !check_conditionals(k, true) || (wrap && !check_conditionals(k, false))) return false;
    FExpr f = e_mono(k, fn_name), nat = e_mono(k, k->n_nat);
    FExpr z = e_mono(k, k->n_nat_zero), s = e_mono(k, k->n_nat_succ);
    FExpr one = fk_mk_app(k, s, z, 1);
    FExpr go = e_mono(k, fk_name_cstr(k, is_mod ? "Nat.modCore.go" : "Nat.div.go"));
    /* Check go type: Π y, 1 <= y -> Π fuel x, succ x <= fuel -> Nat */
    uint32_t fy0 = fk_push_local(k, nat, 0); FExpr y0 = fk_mk_fvar(k, fy0);
    uint32_t fhy = fk_push_local(k, e_le_nat(k, one, y0), 0);
    uint32_t ffl = fk_push_local(k, nat, 0); FExpr fl0 = fk_mk_fvar(k, ffl);
    uint32_t fx0 = fk_push_local(k, nat, 0); FExpr x0 = fk_mk_fvar(k, fx0);
    FExpr gt = e_arrow(k, e_le_nat(k, fk_mk_app(k, s, x0, 1), fl0), nat);
    gt = fk_mk_pi(k, nat, fk_abstract(k, gt, &fx0, 1), 1);
    gt = fk_mk_pi(k, nat, fk_abstract(k, gt, &ffl, 1), 1);
    gt = fk_mk_pi(k, e_le_nat(k, one, y0), fk_abstract(k, gt, &fhy, 1), 1);
    gt = fk_mk_pi(k, nat, fk_abstract(k, gt, &fy0, 1), 1);
    fk_pop_local(k, fx0); fk_pop_local(k, ffl); fk_pop_local(k, fhy); fk_pop_local(k, fy0);
    if (!fk_check(k, go, gt, NULL)) return false;

    uint32_t fx = fk_push_local(k, nat, 0); FExpr x = fk_mk_fvar(k, fx);
    bool ok = true;
    if (!is_mod) ok = eq_open(k, e_app2(k, f, x, z), z, nat);
    if (ok && wrap) ok = eq_open(k, e_app2(k, f, z, x), z, nat);
    uint32_t fy = fk_push_local(k, nat, 0); FExpr y = fk_mk_fvar(k, fy);
    if (ok) ok = check_decision_nat(k, x, y, BLE);
    FExpr top = wrap ? fk_mk_app(k, s, x, 1) : x;
    FExpr core = wrap ? op_const(k, MOD_CORE) : 0;
    if (ok && core) {
        FExpr dec = e_app2(k, e_mono(k, fk_name_cstr(k, "Nat.decLe")), y, top);
        FExpr rhs = e_branches(k, false, nat, e_le_nat(k, y, top), dec, e_app2(k, core, top, y), top);
        ok = eq_open(k, e_app2(k, f, top, y), rhs, nat);
        fk_pop_local(k, fy); fk_pop_local(k, fx);
        return ok;
    }
    if (ok) {
        FExpr prop1 = e_le_nat(k, one, y);
        uint32_t fh1 = fk_push_local(k, prop1, 0); FExpr h1 = fk_mk_fvar(k, fh1);
        FExpr start = e_app2(k, e_app3(k, go, y, h1, fk_mk_app(k, s, top, 1)), top,
                             fk_mk_app(k, e_mono(k, fk_name_cstr(k, "Nat.lt_succ_self")), top, 1));
        FExpr yes_lam = fk_mk_lam(k, prop1, fk_abstract(k, start, &fh1, 1), 1);
        fk_pop_local(k, fh1);
        FExpr not_p1 = fk_mk_app(k, e_mono(k, fk_name_cstr(k, "Not")), prop1, 1);
        FExpr no_lam = fk_mk_lam(k, not_p1, is_mod ? top : z, 1);
        FExpr rhs = e_branches(k, true, nat, prop1, e_app2(k, e_mono(k, fk_name_cstr(k, "Nat.decLe")), one, y),
                               yes_lam, no_lam);
        if (wrap) {
            FExpr dec = e_app2(k, e_mono(k, fk_name_cstr(k, "Nat.decLe")), y, top);
            rhs = e_branches(k, false, nat, e_le_nat(k, y, top), dec, rhs, top);
        }
        ok = eq_open(k, e_app2(k, f, top, y), rhs, nat);
    }
    if (ok) {
        uint32_t fhy2 = fk_push_local(k, e_le_nat(k, one, y), 0); FExpr hy2 = fk_mk_fvar(k, fhy2);
        uint32_t ffl2 = fk_push_local(k, nat, 0); FExpr fl2 = fk_mk_fvar(k, ffl2);
        uint32_t fhlt = fk_push_local(k, e_le_nat(k, fk_mk_app(k, s, x, 1), fk_mk_app(k, s, fl2, 1)), 0);
        FExpr hlt = fk_mk_fvar(k, fhlt);
        FExpr lhs = e_app2(k, e_app3(k, go, y, hy2, fk_mk_app(k, s, fl2, 1)), x, hlt);
        FExpr pyx = e_le_nat(k, y, x);
        uint32_t fhyx = fk_push_local(k, pyx, 0); FExpr hyx = fk_mk_fvar(k, fhyx);
        FExpr lemma = e_mono(k, fk_name_cstr(k, "Nat.div_rec_fuel_lemma"));
        FExpr step = e_app3(k, e_app3(k, lemma, x, y, fl2), hy2, hyx, hlt);
        FExpr call = e_app2(k, e_app3(k, go, y, hy2, fl2), e_app2(k, sub, x, y), step);
        FExpr yes_l = fk_mk_lam(k, pyx, fk_abstract(k, is_mod ? call : fk_mk_app(k, s, call, 1), &fhyx, 1), 1);
        fk_pop_local(k, fhyx);
        FExpr no_l = fk_mk_lam(k, fk_mk_app(k, e_mono(k, fk_name_cstr(k, "Not")), pyx, 1), is_mod ? x : z, 1);
        FExpr rhs = e_branches(k, true, nat, pyx, e_app2(k, e_mono(k, fk_name_cstr(k, "Nat.decLe")), y, x), yes_l, no_l);
        ok = eq_open(k, lhs, rhs, nat);
        fk_pop_local(k, fhlt); fk_pop_local(k, ffl2); fk_pop_local(k, fhy2);
    }
    fk_pop_local(k, fy); fk_pop_local(k, fx);
    return ok;
}

static FExpr if_bool_expr(FastKernel *k, FExpr b, FExpr yes, FExpr no) {
    FExpr t = e_mono(k, k->n_true);
    return e_branches(k, false, e_mono(k, k->n_nat), e_eq_ty(k, e_mono(k, k->n_bool), b, t),
                      e_app2(k, e_mono(k, fk_name_cstr(k, "Bool.decEq")), b, t), yes, no);
}

static FExpr find_decreasing(FastKernel *k, const char *fn) {
    const char *parts[4] = {"_proof_1", "_unary", fn, "Nat"};
    for (uint32_t i = k->decl_count; i; --i) {
        const FastDecl *d = &k->decls[i - 1u];
        if (d->kind != LD_THM || d->params_count != 0) continue;
        FName p = d->name;
        unsigned j = 0;
        while (j < 4 && p > FNAME_ANON && k->names[p].kind == FN_STR &&
               k->names[p].len_hi == strlen(parts[j]) &&
               !memcmp(k->bytes + k->names[p].off, parts[j], k->names[p].len_hi)) {
            p = k->names[p].parent;
            ++j;
        }
        if (j == 4 && p == FNAME_ANON) return e_mono(k, d->name);
    }
    return 0;
}

static bool check_fuel_recursion(FastKernel *k, FExpr fixed) {
    if (!fk_is_closed(k, fixed)) return false;
    FExpr nat = e_mono(k, k->n_nat), s = e_mono(k, k->n_nat_succ);
    FExpr ty = e_arg(k, fixed, 3), meas = e_arg(k, fixed, 1), f = fk_node(k, fixed)->b;
    uint32_t fa = fk_push_local(k, ty, 0); FExpr a = fk_mk_fvar(k, fa);
    FExpr start = fk_unfold_once(k, fk_mk_app(k, fixed, a, 1));
    uint32_t argc = 0;
    FExpr hd = start ? e_spine(k, start, &argc) : 0;
    bool ok = false;
    if (start && argc == 7 && fk_node(k, hd)->tag == FE_CONST && fk_expr_eq(k, e_arg(k, start, 1), a)) {
        FExpr go = fk_node(k, fk_node(k, fk_node(k, start)->a)->a)->a;
        bool same4 = true;
        for (unsigned i = 0; i < 4; ++i)
            if (!fk_expr_eq(k, e_arg(k, go, i), e_arg(k, fixed, i))) same4 = false;
        FExpr fuel = e_arg(k, start, 2), sz = fk_mk_app(k, meas, a, 1);
        if (same4 && fk_node(k, fuel)->tag == FE_APP && fk_check(k, sz, nat, NULL) &&
            eq_open(k, fk_node(k, fuel)->b, fk_mk_app(k, s, sz, 1), nat)) {
            FExpr bty = fk_infer(k, fk_node(k, start)->b, NULL);
            if (bty && fk_check(k, bty, k->e_prop, NULL)) {
                FExpr eager = fk_node(k, fuel)->a;
                if (fk_is_closed(k, eager)) {
                    uint32_t ft = fk_push_local(k, nat, 0); FExpr t = fk_mk_fvar(k, ft);
                    FExpr beq = op_const(k, BEQ);
                    if (beq && eq_open(k, fk_mk_app(k, eager, t, 1),
                                       if_bool_expr(k, e_app2(k, beq, t, t), t, t), nat)) {
                        FExpr rec = fk_unfold_once(k, fk_mk_app(k, go, t, 1));
                        FExpr step = fk_whnf(k, fk_mk_app(k, go, fk_mk_app(k, s, t, 1), 1), NULL);
                        if (rec && step && fk_node(k, step)->tag == FE_LAM && fk_expr_eq(k, fk_node(k, step)->a, ty)) {
                            uint32_t fa2 = fk_push_local(k, ty, 0); FExpr a2 = fk_mk_fvar(k, fa2);
                            FExpr s1 = fk_inst1(k, fk_node(k, step)->b, a2);
                            if (fk_node(k, s1)->tag == FE_LAM && fk_check(k, fk_node(k, s1)->a, k->e_prop, NULL)) {
                                uint32_t fh2 = fk_push_local(k, fk_node(k, s1)->a, 0); FExpr h2 = fk_mk_fvar(k, fh2);
                                FExpr rhs = fk_inst1(k, fk_node(k, s1)->b, h2);
                                if (fk_node(k, rhs)->tag == FE_APP &&
                                    fk_expr_eq(k, fk_node(k, rhs)->a, fk_mk_app(k, f, a2, 1))) {
                                    FExpr ih = fk_node(k, rhs)->b;
                                    if (fk_node(k, ih)->tag == FE_LAM && fk_node(k, fk_node(k, ih)->b)->tag == FE_LAM) {
                                        uint32_t fy = fk_push_local(k, fk_node(k, ih)->a, 0); FExpr yv = fk_mk_fvar(k, fy);
                                        FExpr ih1 = fk_inst1(k, fk_node(k, ih)->b, yv);
                                        uint32_t fhy = fk_push_local(k, fk_node(k, ih1)->a, 0); FExpr hyv = fk_mk_fvar(k, fhy);
                                        FExpr nxt = fk_inst1(k, fk_node(k, ih1)->b, hyv);
                                        ok = fk_node(k, nxt)->tag == FE_APP &&
                                             fk_expr_eq(k, fk_node(k, nxt)->a, fk_mk_app(k, rec, yv, 1));
                                        fk_pop_local(k, fhy); fk_pop_local(k, fy);
                                    }
                                }
                                fk_pop_local(k, fh2);
                            }
                            fk_pop_local(k, fa2);
                        }
                    }
                    fk_pop_local(k, ft);
                }
            }
        }
    }
    fk_pop_local(k, fa);
    return ok;
}

static bool recognize_bitwise(FastKernel *k, const FastDecl *d, unsigned op) {
    FExpr div = op_const(k, DIV), mod = op_const(k, MOD), add = op_const(k, ADD), beq = op_const(k, BEQ);
    FExpr dec = find_decreasing(k, "bitwise");
    bool direct = !dec;
    if (direct) dec = e_mono(k, fk_name_cstr(k, "Nat.bitwise_rec_lemma"));
    if (!div || !mod || !add || !beq || !dec || fk_node(k, d->value)->tag != FE_APP ||
        !fk_expr_eq(k, fk_node(k, d->value)->a, e_mono(k, fk_name_cstr(k, "Nat.bitwise")))) return false;
    FExpr nat = e_mono(k, k->n_nat), b = e_mono(k, k->n_bool), comb = fk_node(k, d->value)->b;
    FExpr yes = e_mono(k, k->n_true), no = e_mono(k, k->n_false);
    if (!check_conditionals(k, false) || !check_conditionals(k, true)) return false;
    for (unsigned i = 0; i < 4; ++i) {
        bool v = (op == LAND) ? (i == 3) : (op == LOR) ? (i != 0) : (i == 1 || i == 2);
        if (!eq_open(k, e_app2(k, comb, i & 2 ? yes : no, i & 1 ? yes : no), v ? yes : no, b)) return false;
    }
    uint32_t fx = fk_push_local(k, nat, 0); FExpr x = fk_mk_fvar(k, fx);
    uint32_t fy = fk_push_local(k, nat, 0); FExpr y = fk_mk_fvar(k, fy);
    bool ok = check_decision_nat(k, x, y, BEQ) &&
              eq_open(k, if_bool_expr(k, yes, x, y), x, nat) &&
              eq_open(k, if_bool_expr(k, no, x, y), y, nat);
    if (ok) {
        FExpr term = fk_unfold_once(k, e_app2(k, d->value, x, y));
        FExpr fixed = term ? fk_unfold_once(k, term) : 0;
        uint32_t argc = 0;
        FExpr hd = fixed ? e_spine(k, fixed, &argc) : 0;
        if (!fixed || argc != 5 || fk_node(k, hd)->tag != FE_CONST ||
            fk_node(k, hd)->a != fk_name_cstr(k, "WellFounded.Nat.fix") ||
            !check_fuel_recursion(k, fk_node(k, fixed)->a)) {
            ok = false;
        } else {
            FExpr pair = fk_node(k, fixed)->b;
            FExpr pack = fk_mk_lam(k, nat, fk_abstract(k, fk_mk_lam(k, nat, fk_abstract(k, pair, &fy, 1), 1), &fx, 1), 1);
            ok = eq_open(k, fk_mk_app(k, e_arg(k, fixed, 2), pair, 1), x, nat);
            if (ok) {
                FExpr fn = e_arg(k, fixed, 1), body = fk_mk_app(k, fn, pair, 1);
                FExpr bty = fk_whnf(k, fk_infer(k, body, NULL), NULL);
                if (!bty || fk_node(k, bty)->tag != FE_PI) ok = false;
                else {
                    uint32_t fih = fk_push_local(k, fk_node(k, bty)->a, 0); FExpr ih = fk_mk_fvar(k, fih);
                    FExpr lhs = fk_mk_app(k, body, ih, 1);
                    FExpr zero = fk_mk_nat_u32(k, 0, 1), one = fk_mk_nat_u32(k, 1, 1), two = fk_mk_nat_u32(k, 2, 1);
                    FExpr px = e_eq_ty(k, nat, x, zero), dx = e_app2(k, e_mono(k, fk_name_cstr(k, "Nat.decEq")), x, zero);
                    FExpr base = if_bool_expr(k, e_app2(k, comb, no, yes), y, zero);
                    FExpr not_px = fk_mk_app(k, e_mono(k, fk_name_cstr(k, "Not")), px, 1);
                    uint32_t fhx = fk_push_local(k, not_px, 0); FExpr hx = fk_mk_fvar(k, fhx);
                    FExpr next = e_app2(k, pack, e_app2(k, div, x, two), e_app2(k, div, y, two));
                    FExpr smaller = direct ? e_app2(k, dec, x, hx) : e_app3(k, dec, x, y, hx);
                    FExpr r = e_app2(k, ih, next, smaller);
                    FExpr twice = e_app2(k, add, r, r);
                    FExpr low = e_app2(k, comb, e_app2(k, beq, e_app2(k, mod, x, two), one),
                                       e_app2(k, beq, e_app2(k, mod, y, two), one));
                    FExpr step = if_bool_expr(k, low, e_app2(k, add, twice, one), twice);
                    FExpr py = e_eq_ty(k, nat, y, zero), dy = e_app2(k, e_mono(k, fk_name_cstr(k, "Nat.decEq")), y, zero);
                    FExpr rest = e_branches(k, false, nat, py, dy, if_bool_expr(k, e_app2(k, comb, yes, no), x, zero), step);
                    FExpr no_lam = fk_mk_lam(k, not_px, fk_abstract(k, rest, &fhx, 1), 1);
                    fk_pop_local(k, fhx);
                    FExpr yes_lam = fk_mk_lam(k, px, base, 1);
                    FExpr rhs = e_branches(k, true, nat, px, dx, yes_lam, no_lam);
                    ok = eq_open(k, lhs, rhs, nat);
                    fk_pop_local(k, fih);
                }
            }
        }
    }
    fk_pop_local(k, fy); fk_pop_local(k, fx);
    return ok;
}

static bool recognize_log2(FastKernel *k, const FastDecl *d) {
    FExpr div = op_const(k, DIV), ble = op_const(k, BLE);
    FExpr nat = e_mono(k, k->n_nat), b = e_mono(k, k->n_bool);
    if (!div || !ble || !fk_expr_eq(k, d->type, e_arrow(k, nat, nat))) return false;
    uint32_t fx = fk_push_local(k, nat, 0); FExpr x = fk_mk_fvar(k, fx);
    FExpr top = fk_unfold_once(k, fk_mk_app(k, e_mono(k, d->name), x, 1));
    bool ok = false;
    if (top && fk_node(k, top)->tag == FE_APP && fk_node(k, fk_node(k, top)->a)->tag == FE_APP &&
        fk_expr_eq(k, fk_node(k, top)->b, x) && fk_expr_eq(k, fk_node(k, fk_node(k, top)->a)->b, x)) {
        FExpr go = fk_node(k, fk_node(k, top)->a)->a;
        const FastDecl *bfam = fk_find_decl(k, k->n_bool);
        if (fk_is_closed(k, go) && bfam && bfam->kind == LD_FAMILY && bfam->ctors_count == 2) {
            bool ff = (k->fn_pool[bfam->ctors_off] == k->n_false);
            FExpr rec = e_const1(k, fk_name_suffix(k, k->n_bool, "rec"), fk_lvl_succ(k, 0));
            uint32_t fb = fk_push_local(k, b, 0); FExpr bv = fk_mk_fvar(k, fb);
            uint32_t fa1 = fk_push_local(k, nat, 0); FExpr a1 = fk_mk_fvar(k, fa1);
            uint32_t fa2 = fk_push_local(k, nat, 0); FExpr a2 = fk_mk_fvar(k, fa2);
            FExpr cond_bd = fk_mk_app(k, e_app3(k, rec, fk_mk_lam(k, b, nat, 1), ff ? a2 : a1, ff ? a1 : a2), bv, 1);
            FExpr cond = fk_mk_lam(k, b, fk_abstract(k, fk_mk_lam(k, nat, fk_abstract(k, fk_mk_lam(k, nat, fk_abstract(k, cond_bd, &fa2, 1), 1), &fa1, 1), 1), &fb, 1), 1);
            fk_pop_local(k, fa2); fk_pop_local(k, fa1); fk_pop_local(k, fb);
            FExpr z = e_mono(k, k->n_nat_zero), s = e_mono(k, k->n_nat_succ), two = fk_mk_app(k, s, fk_mk_app(k, s, z, 1), 1);
            uint32_t ffl = fk_push_local(k, nat, 0); FExpr fl = fk_mk_fvar(k, ffl);
            ok = fk_check(k, go, e_arrow(k, nat, e_arrow(k, nat, nat)), NULL) &&
                 eq_open(k, e_app3(k, cond, e_mono(k, k->n_true), fl, x), fl, nat) &&
                 eq_open(k, e_app3(k, cond, e_mono(k, k->n_false), fl, x), x, nat) &&
                 eq_open(k, fk_mk_app(k, e_mono(k, d->name), x, 1), e_app2(k, go, x, x), nat) &&
                 eq_open(k, e_app2(k, go, z, x), z, nat) &&
                 eq_open(k, e_app2(k, go, fk_mk_app(k, s, fl, 1), x),
                         e_app3(k, cond, e_app2(k, ble, two, x),
                                fk_mk_app(k, s, e_app2(k, go, fl, e_app2(k, div, x, two)), 1), z), nat);
            fk_pop_local(k, ffl);
        }
    }
    fk_pop_local(k, fx);
    return ok;
}

static bool recognize_gcd(FastKernel *k, const FastDecl *d) {
    FExpr add = op_const(k, ADD), mod = op_const(k, MOD), beq = op_const(k, BEQ);
    FExpr dec = find_decreasing(k, "gcd");
    FExpr nat = e_mono(k, k->n_nat), z = e_mono(k, k->n_nat_zero), s = e_mono(k, k->n_nat_succ);
    FExpr yes = e_mono(k, k->n_true), no = e_mono(k, k->n_false);
    if (!add || !mod || !beq || !dec || !fk_expr_eq(k, d->type, e_arrow(k, nat, e_arrow(k, nat, nat))))
        return false;
    if (!check_conditionals(k, false) || !check_conditionals(k, true)) return false;
    uint32_t fx = fk_push_local(k, nat, 0); FExpr x = fk_mk_fvar(k, fx);
    uint32_t fy = fk_push_local(k, nat, 0); FExpr y = fk_mk_fvar(k, fy);
    bool ok = check_decision_nat(k, x, z, BEQ) &&
              eq_open(k, if_bool_expr(k, yes, x, y), x, nat) &&
              eq_open(k, if_bool_expr(k, no, x, y), y, nat);
    if (ok) {
        FExpr top = fk_unfold_once(k, e_app2(k, e_mono(k, d->name), x, y));
        FExpr fixed = top ? fk_unfold_once(k, top) : 0;
        uint32_t argc = 0;
        FExpr hd = fixed ? e_spine(k, fixed, &argc) : 0;
        if (!fixed || argc != 5 || fk_node(k, hd)->tag != FE_CONST ||
            fk_node(k, hd)->a != fk_name_cstr(k, "WellFounded.Nat.fix") ||
            !check_fuel_recursion(k, fk_node(k, fixed)->a)) {
            ok = false;
        } else {
            FExpr pair = fk_node(k, fixed)->b;
            FExpr pack = fk_mk_lam(k, nat, fk_abstract(k, fk_mk_lam(k, nat, fk_abstract(k, pair, &fy, 1), 1), &fx, 1), 1);
            ok = eq_open(k, fk_mk_app(k, e_arg(k, fixed, 2), pair, 1), x, nat);
            if (ok) {
                FExpr fn = e_arg(k, fixed, 1), body = fk_mk_app(k, fn, pair, 1);
                FExpr bty = fk_whnf(k, fk_infer(k, body, NULL), NULL);
                if (!bty || fk_node(k, bty)->tag != FE_PI) ok = false;
                else {
                    uint32_t fih = fk_push_local(k, fk_node(k, bty)->a, 0); FExpr ih = fk_mk_fvar(k, fih);
                    FExpr lhs = fk_mk_app(k, body, ih, 1);
                    FExpr px = e_eq_ty(k, nat, x, z), dx = e_app2(k, e_mono(k, fk_name_cstr(k, "Nat.decEq")), x, z);
                    FExpr not_px = fk_mk_app(k, e_mono(k, fk_name_cstr(k, "Not")), px, 1);
                    uint32_t fhx = fk_push_local(k, not_px, 0); FExpr hx = fk_mk_fvar(k, fhx);
                    FExpr next = e_app2(k, pack, e_app2(k, mod, y, x), x);
                    FExpr smaller = e_app3(k, dec, x, y, hx);
                    FExpr call = e_app2(k, ih, next, smaller);
                    FExpr yes_lam = fk_mk_lam(k, px, y, 1);
                    FExpr no_lam = fk_mk_lam(k, not_px, fk_abstract(k, call, &fhx, 1), 1);
                    fk_pop_local(k, fhx);
                    FExpr rhs = e_branches(k, true, nat, px, dx, yes_lam, no_lam);
                    ok = eq_open(k, lhs, rhs, nat);
                    fk_pop_local(k, fih);
                }
            }
        }
    }
    (void)s;
    fk_pop_local(k, fy); fk_pop_local(k, fx);
    return ok;
}

void fk_recognize_arithmetic(FastKernel *k, FastDecl *d) {
    if (d->params_count != 0 || d->name >= k->names_len || k->names[d->name].parent != k->n_nat) return;
    if (!fk_naturals_installed(k)) return;
    for (unsigned i = PRED; i < NAT_OPS; ++i) {
        if (d->name == fk_name_suffix(k, k->n_nat, g_nat_ops[i])) {
            uint64_t saved_rem = k->remaining;
            LeanVerdict saved_st = k->status;
            const char *saved_rs = k->reason;
            LeanLimit saved_lim = k->limit;
            fk_begin_decl(k, 0, 0);
            k->checking_equations = true;
            bool ok = false;
            if (i == DIV || i == MOD || i == MOD_CORE) ok = recognize_div_mod(k, d->name, i);
            else if (i == LAND || i == LOR || i == XOR) ok = recognize_bitwise(k, d, i);
            else if (i == LOG2) ok = recognize_log2(k, d);
            else if (i == GCD) ok = recognize_gcd(k, d);
            else ok = recognize_basic_arith(k, d, i);
            k->checking_equations = false;
            if (ok && k->status == LEAN_ACCEPT) {
                d->arithmetic = i;
            } else {
                k->status = saved_st;
                k->reason = saved_rs;
                k->limit = saved_lim;
                k->remaining = saved_rem;
            }
            fk_begin_decl(k, 0, 0);
            return;
        }
    }
}

/* Open-equation recognition of List/Seq lookup (exact lean_recognize_lookup in lean_literal.c):
 *   get (cons x xs) zero     = x
 *   get (cons x xs) (succ i) = get xs i */
void fk_recognize_lookup(FastKernel *k, FastDecl *d) {
    if (d->params_count > 1 || fk_node(k, d->type)->tag != FE_PI) return;
    FExpr t = d->type;
    uint32_t arity = 0;
    while (fk_node(k, t)->tag == FE_PI) { t = fk_node(k, t)->b; ++arity; }
    if (arity < 3 || fk_node(k, t)->tag != FE_BVAR) return;
    if (!fk_naturals_installed(k)) return;

    uint64_t saved_rem = k->remaining;
    LeanVerdict saved_st = k->status;
    const char *saved_rs = k->reason;
    LeanLimit saved_lim = k->limit;
    fk_begin_decl(k, d->params_off, d->params_count);
    k->checking_equations = true;

    uint32_t pref = arity - 2u;
    uint32_t local_fvs[16], *fvs = pref <= 16 ? local_fvs : malloc((size_t)pref * sizeof(uint32_t));
    FExpr    local_fe[16],  *fes = pref <= 16 ? local_fe  : malloc((size_t)pref * sizeof(FExpr));
    if (!fvs || !fes) {
        if (fvs != local_fvs) free(fvs);
        if (fes != local_fe) free(fes);
        goto restore;
    }
    t = d->type;
    uint32_t pushed = 0;
    for (uint32_t j = 0; j < pref; ++j) {
        FExpr dom = fk_node(k, t)->a;
        if (j) dom = fk_inst_rev(k, dom, fes, j);
        uint32_t fv = fk_push_local(k, dom, 0);
        if (fv == UINT32_MAX) goto pop_pref;
        fvs[pushed] = fv;
        fes[pushed] = fk_mk_fvar(k, fv);
        ++pushed;
        t = fk_node(k, t)->b;
    }
    FExpr seq = fk_inst_rev(k, fk_node(k, t)->a, fes, pref);
    FExpr rest = fk_node(k, t)->b;
    FExpr nat = e_mono(k, k->n_nat);
    if (fk_node(k, seq)->tag != FE_APP || fk_node(k, fk_node(k, seq)->a)->tag != FE_CONST ||
        fk_node(k, fk_node(k, seq)->b)->tag != FE_FVAR ||
        fk_node(k, rest)->tag != FE_PI || !fk_expr_eq(k, fk_inst_rev(k, fk_node(k, rest)->a, fes, pref), nat))
        goto pop_pref;
    FExpr a_fv = fk_node(k, seq)->b;
    /* Check body of rest (after 2 more binders: seq and i) refers to the same parameter a_fv */
    FExpr fes_pad[18];
    FExpr *fp = pref + 2u <= 18 ? fes_pad : malloc((size_t)(pref + 2u) * sizeof(FExpr));
    if (!fp) goto pop_pref;
    memcpy(fp, fes, (size_t)pref * sizeof(FExpr));
    fp[pref] = fk_mk_bvar(k, 1, 1);
    fp[pref + 1u] = fk_mk_bvar(k, 0, 1);
    FExpr ret_e = fk_inst_rev(k, fk_node(k, rest)->b, fp, pref + 2u);
    if (fp != fes_pad) free(fp);
    if (!fk_expr_eq(k, ret_e, a_fv))
        goto pop_pref;
    FastExpr nfh = *fk_node(k, fk_node(k, seq)->a);
    const FastDecl *fam = fk_find_decl(k, nfh.a);
    if (!fam || fam->kind != LD_FAMILY || fam->num_params != 1 || fam->indices) goto pop_pref;
    FLevel seq_ibuf; uint32_t seq_uc = 0;
    const FLevel *seq_us_raw = fk_const_levels(k, &nfh, &seq_ibuf, &seq_uc);
    FLevel seq_us_cp[4];
    if (seq_uc > 4) goto pop_pref;
    if (seq_uc) memcpy(seq_us_cp, seq_us_raw, (size_t)seq_uc * sizeof(FLevel));

    FLevel dlvl = d->params_count ? fk_lvl_param(k, k->fn_pool[d->params_off]) : 0;
    FExpr get = fk_mk_const(k, d->name, d->params_count ? &dlvl : NULL, d->params_count, 1);
    get = fk_apply_spine(k, get, fes, pref, 1);

    uint32_t fx = fk_push_local(k, a_fv, 0); FExpr x = fk_mk_fvar(k, fx);
    uint32_t fxs = fk_push_local(k, seq, 0); FExpr xs = fk_mk_fvar(k, fxs);
    uint32_t fi = fk_push_local(k, nat, 0); FExpr iv = fk_mk_fvar(k, fi);
    FExpr zero = e_mono(k, k->n_nat_zero), next = fk_mk_app(k, e_mono(k, k->n_nat_succ), iv, 1);

    for (uint32_t j = 0; j < fam->ctors_count; ++j) {
        const FastDecl *c = fk_find_decl(k, k->fn_pool[fam->ctors_off + j]);
        if (!c || c->fields != 2 || c->num_params != 1 || c->params_count != seq_uc) continue;
        FExpr cons = fk_mk_const(k, c->name, seq_uc ? seq_us_cp : NULL, seq_uc, 1);
        FExpr node = e_app3(k, cons, a_fv, x, xs);
        if (eq_open(k, e_app2(k, get, node, zero), x, a_fv) &&
            eq_open(k, e_app2(k, get, node, next), e_app2(k, get, xs, iv), a_fv) &&
            k->status == LEAN_ACCEPT) {
            d->lookup_ctor = c->name;
            d->lookup_arity = arity;
            break;
        }
        if (k->status != LEAN_ACCEPT) {
            k->status = LEAN_ACCEPT; k->reason = NULL; k->limit = LEAN_NO_LIMIT; k->remaining = saved_rem;
        }
    }
    fk_pop_local(k, fi); fk_pop_local(k, fxs); fk_pop_local(k, fx);
pop_pref:
    while (pushed--) fk_pop_local(k, fvs[pushed]);
    if (fvs != local_fvs) free(fvs);
    if (fes != local_fe) free(fes);
restore:
    k->checking_equations = false;
    k->status = saved_st;
    k->reason = saved_rs;
    k->limit = saved_lim;
    k->remaining = saved_rem;
    fk_begin_decl(k, 0, 0);
}
