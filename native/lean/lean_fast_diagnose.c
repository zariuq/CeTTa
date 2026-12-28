/* Failure-only diagnostic classifier for the split-slab Lean kernel.
 *
 * Runs strictly after fk_formation() or fk_check() fails (zero cycles on
 * accepted declarations). Separates genuine type-theoretic refusals
 * (LEAN_REFUSE) from incomplete/policy declines (LEAN_DECLINE) so a failed
 * search on an unverified opaque Nat.* built-in or foreign literal type is
 * never equated with refusal. */
#include "lean_fast.h"
#include <string.h>

extern bool  fk_naturals_installed(FastKernel *k);
extern bool  fk_power_nonzero(FastKernel *k, FExpr a, FExpr b);
extern FExpr fk_field_type_pub(FastKernel *k, FExpr obj, FExpr obj_ty, FName sname, uint32_t idx, uint32_t *dep);
extern bool  fk_gives_proofs_only_pub(FastKernel *k, FLevel lvl);

static inline FExpr diag_spine(const FastKernel *k, FExpr e, uint32_t *argc) {
    uint32_t n = 0;
    while (fk_node(k, e)->tag == FE_APP) { e = fk_node(k, e)->a; ++n; }
    *argc = n;
    return e;
}

static inline FExpr diag_arg(const FastKernel *k, FExpr e, uint32_t from_right) {
    while (from_right--) e = fk_node(k, e)->a;
    return fk_node(k, e)->b;
}

static bool diag_neutral_fvar(const FastKernel *k, FExpr e) {
    const FastExpr *nd = fk_node(k, e);
    return nd->tag == FE_FVAR && (nd->a >= k->next_fvar || k->lctx[nd->a].val == 0);
}

static bool diag_saturated_rec(const FastDecl *d, uint32_t n) {
    if (!d || !n) return false;
    if (d->kind == LD_REC)
        return n >= d->num_params + d->motives + d->minors + d->indices + 1u;
    if (d->kind == LD_QUOT)
        return (d->ordinal == 2u && n >= 6u) || (d->ordinal == 3u && n >= 5u);
    return false;
}

static bool diag_partial_rec(const FastDecl *d, uint32_t n) {
    return d && d->kind == LD_REC &&
           n <= d->num_params + d->motives + d->minors + d->indices;
}

static bool diag_rigid_partial(const FastKernel *k, const FastDecl *d, uint32_t n) {
    if (!d) return false;
    if (d->kind == LD_QUOT) return d->ordinal == 1u && n < 3u;
    if (d->kind == LD_CTOR) {
        if (n >= d->num_params + d->fields) return false;
    } else {
        if (!diag_partial_rec(d, n)) return false;
        if (!k->version->extended_eta) return true;
        if (d->singleton) return false;
    }
    const FastDecl *fam = fk_find_decl(k, d->family);
    return fam && !(fam->features & LEAN_ETA);
}

/* Official Lean reduces these names even when declared opaque or axiom.
 * CeTTa refuses to trust them without verified equations, so leave failed
 * comparisons on them declined rather than rejecting stock-accepted files. */
static bool diag_stock_literal_builtin(const FastKernel *k, const FastDecl *d) {
    static const char *const ops[] = {
        "add", "sub", "mul", "pow", "gcd", "mod", "div", "beq", "ble",
        "land", "lor", "xor", "shiftLeft", "shiftRight"
    };
    if (!d) return false;
    if (d->name == k->n_byte_size || d->name == k->n_byte_get) return true;
    if (d->name >= k->names_len) return false;
    const FastName *fn = &k->names[d->name];
    if (fn->kind != FN_STR || fn->parent != k->n_nat) return false;
    const char *s = fk_bytes_ptr(k, fn->off);
    for (size_t i = 0; i < sizeof ops / sizeof *ops; ++i) {
        size_t len = strlen(ops[i]);
        if (fn->len_hi == len && !memcmp(s, ops[i], len)) return true;
    }
    return false;
}

static bool diag_rigid_constant(const FastKernel *k, const FastDecl *d) {
    return d && (d->kind == LD_OPAQUE || d->kind == LD_AXIOM) && !diag_stock_literal_builtin(k, d);
}

static bool diag_non_eta_data_ctor(FastKernel *k, const FastDecl *d, uint32_t n) {
    if (!d || d->kind != LD_CTOR || n != d->num_params + d->fields) return false;
    const FastDecl *fam = fk_find_decl(k, d->family);
    return fk_data_family(k, fam) && !(fam->features & LEAN_ETA);
}

static bool diag_projected_case(const FastKernel *k, FExpr head) {
    const FastExpr *nh = fk_node(k, head);
    if (nh->tag != FE_PROJ) return false;
    FExpr recv = nh->extra;
    uint32_t n = 0;
    FExpr hd = diag_spine(k, recv, &n);
    const FastDecl *d = fk_node(k, hd)->tag == FE_CONST ? fk_find_decl(k, fk_node(k, hd)->a) : NULL;
    return diag_saturated_rec(d, n);
}

static inline const char *diag_conflict(FastKernel *k, FExpr a, FExpr b, const char *why) {
    k->diag_lhs = a;
    k->diag_rhs = b;
    return why;
}

typedef struct {
    uint64_t *keys;
    size_t    len, cap;
} DiagPairs;

static bool diag_pair_mark(DiagPairs *p, FExpr a, FExpr b) {
    uint64_t key = ((uint64_t)a << 32) | (uint64_t)b;
    if (!key) return false;
    if (p->len * 2u >= p->cap) {
        size_t ncap = p->cap ? p->cap * 2u : 64u;
        uint64_t *nk = calloc(ncap, sizeof(uint64_t));
        if (!nk) return false;
        size_t mask = ncap - 1u;
        for (size_t i = 0; i < p->cap; ++i) {
            uint64_t k = p->keys[i];
            if (!k) continue;
            uint64_t h = (k ^ (k >> 33)) * UINT64_C(0xff51afd7ed558ccd);
            size_t slot = (size_t)(h ^ (h >> 33)) & mask;
            while (nk[slot]) slot = (slot + 1u) & mask;
            nk[slot] = k;
        }
        free(p->keys);
        p->keys = nk;
        p->cap = ncap;
    }
    size_t mask = p->cap - 1u;
    uint64_t h = (key ^ (key >> 33)) * UINT64_C(0xff51afd7ed558ccd);
    size_t slot = (size_t)(h ^ (h >> 33)) & mask;
    while (p->keys[slot]) {
        if (p->keys[slot] == key) return false;
        slot = (slot + 1u) & mask;
    }
    p->keys[slot] = key;
    ++p->len;
    return true;
}

typedef struct {
    DiagPairs mm;
    DiagPairs cls;
} DiagState;

static const char *diag_mismatch(FastKernel *k, DiagState *st, FExpr a, FExpr b);

static bool diag_nat_to_big(const FastKernel *k, FExpr e, CettaBigInteger *out) {
    const FastExpr *nd = fk_node(k, e);
    if (nd->tag != FE_NAT) return false;
    return (nd->flags & FE_F_SMALL_NAT) ? cetta_big_set_i64(out, (int64_t)nd->a)
                                        : cetta_big_abs(out, fk_big_ptr(k, nd->a));
}

/* Official Lean evaluates certain Nat.* names even when declared opaque or axiom.
 * CeTTa never grants an unverified equation for them, so matching claims stay
 * declined; however, when the reference arithmetic interpretation also disagrees
 * with the claimed numeral (e.g. u64 wraparound, negative subtraction, or
 * non-reducible exponent >= 2^32), refuse explicitly. */
static bool diag_opaque_nat_disagrees(FastKernel *k, FExpr a, FExpr b) {
    if (!fk_naturals_installed(k)) return false;
    FExpr app = 0, num = 0;
    if (fk_node(k, a)->tag == FE_APP && fk_node(k, b)->tag == FE_NAT) { app = a; num = b; }
    else if (fk_node(k, b)->tag == FE_APP && fk_node(k, a)->tag == FE_NAT) { app = b; num = a; }
    else return false;

    const FastExpr *napp = fk_node(k, app);
    FExpr f1 = napp->a, v_e = napp->b;
    if (fk_node(k, f1)->tag != FE_APP || fk_node(k, v_e)->tag != FE_NAT) return false;
    FExpr h_e = fk_node(k, f1)->a, u_e = fk_node(k, f1)->b;
    const FastExpr *nh = fk_node(k, h_e);
    if (nh->tag != FE_CONST || nh->extra != 0u || fk_node(k, u_e)->tag != FE_NAT) return false;

    const FastDecl *d = fk_find_decl(k, nh->a);
    if (!d || (d->kind != LD_OPAQUE && d->kind != LD_AXIOM) || d->params_count != 0u || d->arithmetic != 0u)
        return false;
    if (d->name >= k->names_len) return false;
    const FastName *fn = &k->names[d->name];
    if (fn->kind != FN_STR || fn->parent != k->n_nat) return false;

    const char *s = fk_bytes_ptr(k, fn->off);
    uint32_t len = fn->len_hi;
    enum { OP_NONE = 0, OP_ADD, OP_SUB, OP_POW, OP_SHL } op = OP_NONE;
    if (len == 3u && !memcmp(s, "add", 3u)) op = OP_ADD;
    else if (len == 3u && !memcmp(s, "sub", 3u)) op = OP_SUB;
    else if (len == 3u && !memcmp(s, "pow", 3u)) op = OP_POW;
    else if (len == 9u && !memcmp(s, "shiftLeft", 9u)) op = OP_SHL;
    else return false;

    CettaBigInteger u, v, n, res;
    cetta_big_init(&u); cetta_big_init(&v); cetta_big_init(&n); cetta_big_init(&res);
    bool disagrees = false;
    if (diag_nat_to_big(k, u_e, &u) && diag_nat_to_big(k, v_e, &v) && diag_nat_to_big(k, num, &n)) {
        if (op == OP_ADD) {
            if (cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, &res, &u, &v))
                disagrees = (cetta_big_cmp(&res, &n) != 0);
        } else if (op == OP_SUB) {
            if (cetta_big_cmp(&u, &v) <= 0)
                disagrees = (cetta_big_sign(&n) != 0);
            else if (cetta_big_operation(CETTA_EXACT_INTEGER_V1_SUB, &res, &u, &v))
                disagrees = (cetta_big_cmp(&res, &n) != 0);
        } else if (op == OP_POW) {
            uint64_t vb = 0;
            if (cetta_big_bit_length(&v, &vb)) {
                if (vb > 32u) {
                    disagrees = true;
                } else if (cetta_big_sign(&v) == 0) {
                    CettaBigInteger one; cetta_big_init(&one);
                    if (cetta_big_set_i64(&one, 1)) disagrees = (cetta_big_cmp(&n, &one) != 0);
                    cetta_big_free(&one);
                } else if (cetta_big_sign(&u) == 0) {
                    disagrees = (cetta_big_sign(&n) != 0);
                } else {
                    disagrees = (cetta_big_sign(&n) == 0);
                }
            }
        } else if (op == OP_SHL) {
            if (cetta_big_sign(&u) == 0) {
                disagrees = (cetta_big_sign(&n) != 0);
            } else if (cetta_big_sign(&n) == 0) {
                disagrees = true;
            } else {
                uint64_t ub = 0, vb = 0, nb = 0;
                int64_t sh = 0;
                if (cetta_big_bit_length(&u, &ub) && cetta_big_bit_length(&v, &vb) &&
                    cetta_big_bit_length(&n, &nb)) {
                    if (vb > 32u || !cetta_big_fits_i64(&v, &sh) || sh < 0 ||
                        (uint64_t)sh >= nb || ub + (uint64_t)sh != nb) {
                        disagrees = true;
                    } else {
                        CettaBigInteger two, pow2;
                        cetta_big_init(&two); cetta_big_init(&pow2);
                        if (cetta_big_set_i64(&two, 2) &&
                            cetta_big_pow(&pow2, &two, (uint64_t)sh) &&
                            cetta_big_operation(CETTA_EXACT_INTEGER_V1_MUL, &res, &u, &pow2))
                            disagrees = (cetta_big_cmp(&res, &n) != 0);
                        cetta_big_free(&two); cetta_big_free(&pow2);
                    }
                }
            }
        }
    }
    cetta_big_free(&u); cetta_big_free(&v); cetta_big_free(&n); cetta_big_free(&res);
    return disagrees;
}

static const char *classify_residual(FastKernel *k, DiagState *st, FExpr a, FExpr b, uint32_t depth) {
    if (!a || !b || a == b || depth > 64u || !fk_tick(k)) return NULL;
    if (!diag_pair_mark(&st->cls, a, b)) return NULL;
    FastExpr va = *fk_node(k, a), vb = *fk_node(k, b);
    uint8_t ta = va.tag, tb = vb.tag;
    if (ta == FE_SORT && tb == FE_SORT)
        return fk_lvl_eq(k, va.a, vb.a) ? NULL : diag_conflict(k, a, b, "conversion: different universes");
    if ((ta == FE_PI || ta == FE_LAM) && ta == tb) {
        const char *why = diag_mismatch(k, st, va.a, vb.a);
        if (why || k->status) return why;
        if (!fk_def_eq(k, va.a, vb.a, NULL)) return NULL;
        uint32_t fv = fk_push_local(k, va.a, 0u);
        if (fv == UINT32_MAX) return NULL;
        FExpr fve = fk_mk_fvar(k, fv);
        FExpr ba = fk_inst1(k, va.b, fve);
        FExpr bb = fk_inst1(k, vb.b, fve);
        why = (ba && bb) ? diag_mismatch(k, st, ba, bb) : NULL;
        fk_pop_local(k, fv);
        return why;
    }
    if (ta == FE_NAT && tb == FE_NAT) return diag_conflict(k, a, b, "conversion: different natural numbers");
    if (ta == tb && (ta == FE_STR || ta == FE_BYTES)) return diag_conflict(k, a, b, "conversion: different literals");
    if (fk_power_nonzero(k, a, b) || fk_power_nonzero(k, b, a))
        return diag_conflict(k, a, b, "conversion: positive natural power cannot equal zero");
    if ((ta == FE_NAT) != (tb == FE_NAT)) {
        FExpr lit = ta == FE_NAT ? a : b, other = lit == a ? b : a;
        uint32_t on = 0;
        FExpr oh = diag_spine(k, other, &on);
        const FastDecl *c = fk_node(k, oh)->tag == FE_CONST ? fk_find_decl(k, fk_node(k, oh)->a) : NULL;
        if (c && c->kind == LD_CTOR && c->family == k->n_nat) {
            return diag_conflict(k, a, b, "conversion: different natural numbers");
        }
    }
    if ((ta == FE_STR || ta == FE_BYTES) != (tb == FE_STR || tb == FE_BYTES)) {
        FExpr lit = (ta == FE_STR || ta == FE_BYTES) ? a : b;
        FExpr other = lit == a ? b : a;
        if (k->version->has_byte_arrays) {
            uint32_t on = 0;
            FExpr oh = diag_spine(k, other, &on);
            const FastDecl *d = fk_node(k, oh)->tag == FE_CONST ? fk_find_decl(k, fk_node(k, oh)->a) : NULL;
            FName nm = fk_node(k, lit)->tag == FE_STR ? k->n_string : k->n_byte_array;
            if (d && d->kind == LD_CTOR && d->family == nm) {
                const FastDecl *fam = fk_find_decl(k, nm);
                if (fam && !(fam->features & LEAN_ETA))
                    return diag_conflict(k, a, b, "conversion: literal and constructor without eta");
                return diag_conflict(k, a, b, "conversion: literal fields disagree after eta expansion");
            }
        }
        FExpr exp = fk_natural_reduce(k, lit, true);
        if (exp) {
            uint32_t en = 0, on = 0;
            FExpr eh = diag_spine(k, exp, &en), oh = diag_spine(k, other, &on);
            if (en == 1u && on == 1u && fk_expr_eq(k, eh, oh)) {
                const FastDecl *of = fk_node(k, eh)->tag == FE_CONST ? fk_find_decl(k, fk_node(k, eh)->a) : NULL;
                if (of && of->kind != LD_DEF) {
                    k->diag_lhs = 0; k->diag_rhs = 0;
                    k->diag_recording = true;
                    bool eq = fk_def_eq(k, fk_node(k, exp)->b, fk_node(k, other)->b, NULL);
                    k->diag_recording = false;
                    if (!eq && k->diag_lhs && k->diag_rhs)
                        return classify_residual(k, st, k->diag_lhs, k->diag_rhs, depth + 1u);
                }
            }
        }
        return NULL;
    }
    if ((ta == FE_SORT && diag_neutral_fvar(k, b)) || (tb == FE_SORT && diag_neutral_fvar(k, a)))
        return diag_conflict(k, a, b, "conversion: sort and neutral variable");
    if (diag_neutral_fvar(k, a) && diag_neutral_fvar(k, b))
        return diag_conflict(k, a, b, "conversion: different local variables");

    uint32_t m = 0, n = 0;
    FExpr f = diag_spine(k, a, &m), h = diag_spine(k, b, &n);
    FastExpr nf = *fk_node(k, f), nh = *fk_node(k, h);
    const FastDecl *d = nf.tag == FE_CONST ? fk_find_decl(k, nf.a) : NULL;
    const FastDecl *e = nh.tag == FE_CONST ? fk_find_decl(k, nh.a) : NULL;

    if ((ta == FE_SORT && e && e->kind == LD_FAMILY) || (tb == FE_SORT && d && d->kind == LD_FAMILY))
        return diag_conflict(k, a, b, "conversion: sort and inductive family");
    if (diag_saturated_rec(d, m) || diag_saturated_rec(e, n))
        return diag_conflict(k, a, b, "conversion: recursor blocked on its major premise");
    if ((ta == FE_NAT && diag_projected_case(k, h)) || (tb == FE_NAT && diag_projected_case(k, f)))
        return diag_conflict(k, a, b, "conversion: natural number and blocked recursor projection");
    if (d != e && diag_rigid_partial(k, d, m) && diag_rigid_partial(k, e, n))
        return diag_conflict(k, a, b, "conversion: distinct partial constants without eta");
    if ((diag_neutral_fvar(k, f) && diag_rigid_partial(k, e, n)) ||
        (diag_neutral_fvar(k, h) && diag_rigid_partial(k, d, m)))
        return diag_conflict(k, a, b, "conversion: neutral application and partial constant without eta");
    if (d && e && d != e) {
        if (d->kind == LD_CTOR && e->kind == LD_CTOR && d->family == e->family &&
            fk_data_family(k, fk_find_decl(k, d->family)))
            return diag_conflict(k, a, b, "conversion: different data constructors");
        if (d->kind == LD_FAMILY && e->kind == LD_FAMILY)
            return diag_conflict(k, a, b, "conversion: different inductive families");
        if (d->kind == LD_AXIOM && e->kind == LD_AXIOM)
            return diag_conflict(k, a, b, "conversion: different axiom constants");
    }
    if (nf.tag == FE_PROJ && nh.tag == FE_PROJ && !fk_expr_eq(k, nf.extra, nh.extra))
        return diag_conflict(k, a, b, "conversion: projections have different neutral receivers");
    if ((ta == FE_PI && (tb == FE_SORT || diag_neutral_fvar(k, b) || (e && e->kind == LD_FAMILY) || diag_rigid_constant(k, e))) ||
        (tb == FE_PI && (ta == FE_SORT || diag_neutral_fvar(k, a) || (d && d->kind == LD_FAMILY) || diag_rigid_constant(k, d))))
        return diag_conflict(k, a, b, "conversion: function type required on both sides");
    if ((diag_rigid_constant(k, d) && ((tb == FE_NAT && fk_naturals_installed(k)) || diag_non_eta_data_ctor(k, e, n))) ||
        (diag_rigid_constant(k, e) && ((ta == FE_NAT && fk_naturals_installed(k)) || diag_non_eta_data_ctor(k, d, m))))
        return diag_conflict(k, a, b, "conversion: opaque or axiom constant does not reduce to constructor");
    if ((diag_neutral_fvar(k, a) && e && e->kind == LD_REC) ||
        (diag_neutral_fvar(k, b) && d && d->kind == LD_REC))
        return diag_conflict(k, a, b, "conversion: local variable and stuck recursor");
    if ((diag_neutral_fvar(k, a) && e && e->kind == LD_CTOR) ||
        (diag_neutral_fvar(k, b) && d && d->kind == LD_CTOR))
        return diag_conflict(k, a, b, "conversion: local variable does not reduce to constructor");
    if ((ta == FE_LAM && diag_neutral_fvar(k, b)) || (tb == FE_LAM && diag_neutral_fvar(k, a)))
        return diag_conflict(k, a, b, "conversion: function bodies differ after eta expansion");
    if (diag_opaque_nat_disagrees(k, a, b))
        return diag_conflict(k, a, b, "conversion: opaque natural operation disagrees with numeral");
    if (ta == FE_APP && tb == FE_APP && m == n &&
        ((d && d == e && d->kind != LD_DEF && !diag_stock_literal_builtin(k, d)) || fk_expr_eq(k, f, h))) {
        for (uint32_t j = n; j; --j) {
            FExpr xa = diag_arg(k, a, j - 1u), xb = diag_arg(k, b, j - 1u);
            const char *why = diag_mismatch(k, st, xa, xb);
            if (why) return why;
        }
    }
    return NULL;
}

static bool foreign_literal_type(FastKernel *k, FExprTag kind, const FastDecl *type) {
    if (fk_find_decl(k, k->n_nat) && !fk_naturals_installed(k)) return true;
    if (kind == FE_NAT) return false;
    if (type->params_count != 0 || !fk_expr_eq(k, type->type, k->e_type0)) return true;
    if (type->kind == LD_AXIOM || type->kind == LD_OPAQUE) return false;
    if (type->kind != LD_FAMILY) return true;
    if (type->ctors_count != 1u) return true;
    const FastDecl *ctor = fk_find_decl(k, k->fn_pool[type->ctors_off]);
    return ctor && !ctor->fields;
}

static const char *diag_mismatch(FastKernel *k, DiagState *st, FExpr a, FExpr b) {
    if (!a || !b || a == b) return NULL;
    if (!diag_pair_mark(&st->mm, a, b)) return NULL;
    k->diag_lhs = 0; k->diag_rhs = 0;
    k->diag_recording = true;
    bool eq = fk_def_eq(k, a, b, NULL);
    k->diag_recording = false;
    if (eq || k->status) return NULL;
    FExpr ra = k->diag_lhs ? k->diag_lhs : a;
    FExpr rb = k->diag_rhs ? k->diag_rhs : b;
    return classify_residual(k, st, ra, rb, 0u);
}

static const char *diag_requirement(FastKernel *k, DiagState *st, FExpr term, FExpr expected, uint32_t depth) {
    for (;;) {
        if (!term || depth > 256u || !fk_tick(k)) return NULL;
        FExpr ty = fk_infer(k, term, NULL);
        if (k->status) return NULL;
        if (ty) {
            if (expected) return diag_mismatch(k, st, ty, expected);
            if (fk_node(k, ty)->tag == FE_SORT) return NULL;
            FExpr head = fk_whnf(k, ty, NULL);
            if (k->status) return NULL;
            return head && fk_node(k, head)->tag != FE_SORT ? "type must inhabit a sort" : NULL;
        }
        FastExpr nd = *fk_node(k, term);
        switch ((FExprTag)nd.tag) {
        case FE_NAT: case FE_STR: case FE_BYTES: {
            FName lnm = nd.tag == FE_NAT ? k->n_nat : nd.tag == FE_STR ? k->n_string : k->n_byte_array;
            unsigned bit = nd.tag == FE_NAT ? (1u << L_NAT) : nd.tag == FE_STR ? (1u << L_STRING) : (1u << L_BYTES);
            const FastDecl *dt = fk_find_decl(k, lnm);
            if (dt) return foreign_literal_type(k, (FExprTag)nd.tag, dt) ? "literal type declared otherwise than in Lean" : NULL;
            if (k->skipped_literals & bit) return "literal type outside the safe prefix";
            /* A missing prelude alone gives no reduction. A numeral would
             * require the inductive Nat, which cannot be the unrelated
             * rigid type named by this particular obligation. */
            if (nd.tag == FE_NAT && expected && fk_node(k, expected)->tag == FE_CONST) {
                const FastDecl *wanted = fk_find_decl(k, fk_node(k, expected)->a);
                if (diag_rigid_constant(k, wanted) || (wanted && wanted->kind == LD_FAMILY))
                    return "numeral at a different declared type";
            }
            return NULL;
        }
        case FE_CONST: {
            const FastDecl *decl = fk_find_decl(k, nd.a);
            if (!decl) return "constant not in the admitted prefix";
            return nd.extra != decl->params_count ? "constant universe arity" : NULL;
        }
        case FE_APP: {
            FExpr fn = fk_infer(k, nd.a, NULL);
            if (k->status) return NULL;
            if (!fn) { term = nd.a; expected = 0; continue; }
            if (fk_node(k, fn)->tag != FE_PI) fn = fk_whnf(k, fn, NULL);
            if (k->status || !fn) return NULL;
            if (fk_node(k, fn)->tag != FE_PI) return "application requires a function";
            term = nd.b;
            expected = fk_node(k, fn)->a;
            continue;
        }
        case FE_PI: case FE_LAM: case FE_LET: {
            const char *why = diag_requirement(k, st, nd.a, 0, depth + 1u);
            if (why || k->status) return why;
            FExpr dom_ty = fk_infer(k, nd.a, NULL);
            if (!dom_ty) return NULL;
            if (nd.tag == FE_LET) {
                why = diag_requirement(k, st, nd.b, nd.a, depth + 1u);
                if (why || k->status) return why;
                if (!fk_check(k, nd.b, nd.a, NULL)) return NULL;
            }
            uint32_t fv = fk_push_local(k, nd.a, nd.tag == FE_LET ? nd.b : 0u);
            if (fv == UINT32_MAX) return NULL;
            FExpr fve = fk_mk_fvar(k, fv);
            FExpr raw_body = nd.tag == FE_LET ? nd.extra : nd.b;
            FExpr body = fk_inst1(k, raw_body, fve);
            why = diag_requirement(k, st, body, 0, depth + 1u);
            fk_pop_local(k, fv);
            return why;
        }
        case FE_PROJ: {
            FExpr obj = nd.extra;
            FExpr t = fk_infer(k, obj, NULL);
            if (k->status) return NULL;
            if (!t) { term = obj; expected = 0; continue; }
            t = fk_whnf(k, t, NULL);
            if (k->status || !t) return NULL;
            const FastDecl *fam = fk_find_decl(k, nd.a);
            if (!fam || fam->kind != LD_FAMILY || fam->ctors_count != 1u)
                return "projection requires a single-constructor family";
            if (!(fam->features & LEAN_PROJECTIONS))
                return "projection out of a type that declares none";
            uint32_t ac = 0;
            FExpr th = diag_spine(k, t, &ac);
            const FastDecl *tfam = fk_node(k, th)->tag == FE_CONST ? fk_find_decl(k, fk_node(k, th)->a) : NULL;
            if (tfam != fam) return "projection receiver has a different type";
            const FastDecl *ctor = fk_find_decl(k, k->fn_pool[fam->ctors_off]);
            if (ctor && nd.b >= ctor->fields) return "projection field out of range";
            uint32_t dep = UINT32_MAX;
            FExpr field = fk_field_type_pub(k, obj, t, nd.a, nd.b, &dep);
            if (!field) return NULL;
            FExpr srt = fk_infer(k, t, NULL);
            if (srt && fk_node(k, srt)->tag != FE_SORT) srt = fk_whnf(k, srt, NULL);
            if (srt && fk_node(k, srt)->tag != FE_SORT)
                return "type of a projection receiver must inhabit a sort";
            if (!srt || !fk_gives_proofs_only_pub(k, fk_node(k, srt)->a)) return NULL;
            if (dep != UINT32_MAX) {
                FExpr prev = fk_mk_proj(k, nd.a, dep, obj, 1);
                const char *pwhy = diag_requirement(k, st, prev, 0, depth + 1u);
                if (pwhy) return pwhy;
            }
            FExpr u = fk_infer(k, field, NULL);
            if (u && fk_node(k, u)->tag != FE_SORT) u = fk_whnf(k, u, NULL);
            return u && fk_node(k, u)->tag == FE_SORT && !fk_lvl_eq(k, fk_node(k, u)->a, 0)
                ? diag_conflict(k, u, k->e_prop, "projection from Prop requires a proposition field") : NULL;
        }
        default:
            return NULL;
        }
    }
}

bool fk_diagnose(FastKernel *k, FExpr term, FExpr expected) {
    if (k->status) return false;
    uint32_t flen = k->exp_len;
    uint8_t *fbits = flen ? calloc(((size_t)flen + 7u) / 8u, 1) : NULL;
    k->diag_failed_exp = fbits;
    k->diag_failed_len = fbits ? flen : 0u;
    DiagState st = {0};
    const char *why = diag_requirement(k, &st, term, expected, 0u);
    free(st.mm.keys);
    free(st.cls.keys);
    free(fbits);
    k->diag_failed_exp = NULL;
    k->diag_failed_len = 0u;
    if (k->status) return false;
    if (why) return fk_fail(k, LEAN_REFUSE, why);
    return fk_fail(k, LEAN_DECLINE, expected ? "value typing" : "type formation");
}
