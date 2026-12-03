/* hol_host_views.inc - zero-copy host views binding HOLLightKernel.module's
 * Str, Type, and Term sorts directly to HolKernel's interned name table and
 * hash-consed HolType/HolTerm objects.
 *
 * Included by native/rule_module/rc_kernel_instance.inc right before hol_module.c.
 * Zero native HOL Light logical rules are called here: only HolKernel's hash-cons
 * storage, name table, and environment declaration lookup.
 */
#ifndef HOL_HOST_VIEWS_INC
#define HOL_HOST_VIEWS_INC

#include "hol_internal.h"

#include <stdlib.h>
#include <string.h>

static HolKernel *g_hck_cur_k = NULL;
static HolDecl *g_hck_cur_env = NULL;
static HolName g_hck_empty_name = 0;

static inline HolDecl *hck_lookup_type_prov(HolKernel *k, HolDecl *env, HolName name) {
    if (__builtin_expect(env != NULL && env->committed, 1)) {
        HolDecl *d = k->names[name].types;
        if (__builtin_expect(d != NULL && d->branch == env->branch && d->bindex <= env->bindex, 1))
            return d;
        return hk_lookup_type(k, env, name);
    }
    for (HolDecl *d = env; d && !d->committed; d = d->parent) {
        if ((d->kind == HOL_DECL_TYPE || d->kind == HOL_DECL_TYDEF) && d->name == name)
            return d;
    }
    return hk_lookup_type(k, env, name);
}

static inline HolDecl *hck_lookup_const_prov(HolKernel *k, HolDecl *env, HolName name) {
    if (__builtin_expect(env != NULL && env->committed, 1)) {
        HolDecl *d = k->names[name].consts;
        if (__builtin_expect(d != NULL && d->branch == env->branch && d->bindex <= env->bindex, 1))
            return d;
        return hk_lookup_const(k, env, name);
    }
    for (HolDecl *d = env; d && !d->committed; d = d->parent) {
        if ((d->kind == HOL_DECL_CONST || d->kind == HOL_DECL_DEF ||
             d->kind == HOL_DECL_TYDEF_ABS || d->kind == HOL_DECL_TYDEF_REP) &&
            d->name == name)
            return d;
    }
    return hk_lookup_const(k, env, name);
}

static inline _Noreturn void hck_fail_from_kernel(HolKernel *k) {
    if (k && k->status == HOL_NOMEM)
        rc_refinement_fail("out of memory in HOL store");
    rc_refinement_fail("HOL store limit");
}

/* ── Str: direct view of HolName (tagged with k->tag to isolate coexisting kernels) */
#define HCK_STR_VAL(ktag, id) \
    ((T *)((((uintptr_t)(uint16_t)(ktag)) << 35) | (((uintptr_t)(uint32_t)(id)) << 3) | (uintptr_t)RC_HOST_TAG))
#define HCK_STR_ID(x) ((HolName)((((uintptr_t)(x)) >> 3) & UINT32_C(0xFFFFFFFF)))

static inline T *hck_str_intern(const char *s, size_t n) {
    HolKernel *k = g_hck_cur_k;
    HolName id = hk_name_intern(k, s, n);
    if (__builtin_expect(!id, 0))
        hck_fail_from_kernel(k);
    return HCK_STR_VAL(k->tag, id);
}
static inline T *hck_str_empty(void) {
    HolKernel *k = g_hck_cur_k;
    if (__builtin_expect(!g_hck_empty_name, 0)) {
        g_hck_empty_name = hk_name_intern(k, "", 0u);
        if (!g_hck_empty_name)
            hck_fail_from_kernel(k);
    }
    return HCK_STR_VAL(k->tag, g_hck_empty_name);
}
static inline const uint8_t *hck_str_ptr(T *x) {
    return (const uint8_t *)g_hck_cur_k->names[HCK_STR_ID(x)].bytes;
}
static inline size_t hck_str_len(T *x) {
    return (size_t)g_hck_cur_k->names[HCK_STR_ID(x)].len;
}
static inline uint16_t hck_str_tag(T *x) {
    return g_hck_cur_k->names[HCK_STR_ID(x)].len ? rc_bytes_cons : rc_bytes_nil;
}
static inline T *hck_str_kid(T *x, int i) {
    const HolNameRec *r = &g_hck_cur_k->names[HCK_STR_ID(x)];
    if (i == 0)
        return rc_byte_term((unsigned char)r->bytes[0]);
    return hck_str_intern(r->bytes + 1, (size_t)r->len - 1u);
}
static inline T *hck_str_mk2(uint16_t c, T *b, T *s) {
    (void)c;
    HolKernel *k = g_hck_cur_k;
    uint8_t v = (uint8_t)rc_byte_value(b);
    const HolNameRec *r = &k->names[HCK_STR_ID(s)];
    size_t ls = r->len;
    char small[256];
    char *buf = ls + 1u <= sizeof small ? small : (char *)malloc(ls + 1u);
    if (!buf)
        rc_refinement_fail("out of memory building HOL string");
    buf[0] = (char)v;
    if (ls)
        memcpy(buf + 1, r->bytes, ls);
    HolName id = hk_name_intern(k, buf, ls + 1u);
    if (buf != small)
        free(buf);
    if (!id)
        hck_fail_from_kernel(k);
    return HCK_STR_VAL(k->tag, id);
}
static inline int hck_str_cmp(T *a, T *b) {
    return hk_name_cmp(g_hck_cur_k, HCK_STR_ID(a), HCK_STR_ID(b));
}
static inline T *hck_str_snoc(T *a, const uint8_t *s, size_t n) {
    HolKernel *k = g_hck_cur_k;
    HolName id = HCK_STR_ID(a);
    if (__builtin_expect(n == 1u && s[0] == (uint8_t)'\'', 1)) {
        HolName out = hk_name_prime(k, id);
        if (!out)
            hck_fail_from_kernel(k);
        return HCK_STR_VAL(k->tag, out);
    }
    const HolNameRec *r = &k->names[id];
    size_t la = r->len;
    char small[256];
    char *buf = la + n <= sizeof small ? small : (char *)malloc(la + n);
    if (!buf)
        rc_refinement_fail("out of memory appending HOL string");
    if (la)
        memcpy(buf, r->bytes, la);
    if (n)
        memcpy(buf + la, s, n);
    HolName out = hk_name_intern(k, buf, la + n);
    if (buf != small)
        free(buf);
    if (!out)
        hck_fail_from_kernel(k);
    return HCK_STR_VAL(k->tag, out);
}

#define RC_HOST_VIEW_Str 1
#define RC_VIEW_ACCEPTS_Str(x) (RC_IS_HOST(x) && g_hck_cur_k && \
    ((uintptr_t)(x) >> 35) == g_hck_cur_k->tag && HCK_STR_ID(x) > 0 && HCK_STR_ID(x) <= g_hck_cur_k->nnames)
#define RC_TAG_s_Str(x)             hck_str_tag(x)
#define RC_KID_s_Str(x, i)          hck_str_kid((x), (i))
#define RC_NUL_s_Str(c)             ((void)(c), hck_str_empty())
#define RC_MK2_s_Str(c, b, s)       hck_str_mk2((uint16_t)(c), (b), (s))
#define RC_BYTES_PTR_s_Str(x)       hck_str_ptr(x)
#define RC_BYTES_LEN_s_Str(x)       hck_str_len(x)
#define RC_BYTES_MK_s_Str(p, n)     hck_str_intern((const char *)(p), (n))
#define RC_BYTES_CMP_s_Str(a, b)    hck_str_cmp((a), (b))
#define RC_BYTES_SNOC_s_Str(a, s, n) hck_str_snoc((a), (s), (n))
#define RC_EQ_s_Str(a, b)           ((a) == (b))

/* ── Type: direct view of HolType* (with rc_intern fallback for templates) */
static inline uint16_t hck_ty_tag(T *x) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        const HolType *ty = (const HolType *)RC_HOST_PTR(x);
        return ty->kind == HOL_TY_VAR ? (uint16_t)C_hl_Tyvar : (uint16_t)C_hl_Tyapp;
    }
    return RC_TAG_intern(x);
}
static __attribute__((noinline)) T *hck_ty_kid_slow(HolType *ty, uint32_t cgen) {
    T *acc = RC_NUL_intern(C_hl_tynil);
    for (uint32_t j = ty->nargs; j-- > 0u;)
        acc = RC_MK2_intern(C_hl_tycons, RC_HOST_VAL(ty->args[j]), acc);
    ty->rc_tys = acc;
    ty->rc_tys_gen = cgen;
    return acc;
}
static inline T *hck_ty_kid(T *x, int i) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        HolType *ty = (HolType *)RC_HOST_PTR(x);
        if (i == 0)
            return HCK_STR_VAL(g_hck_cur_k->tag, ty->name);
        if (ty->nargs == 0u)
            return RC_NUL_intern(C_hl_tynil);
        uint32_t cgen = (uint32_t)rc_intern_collect_gen();
        if (__builtin_expect(ty->rc_tys_gen == cgen && ty->rc_tys != NULL, 1))
            return (T *)ty->rc_tys;
        return hck_ty_kid_slow(ty, cgen);
    }
    return RC_KID_intern(x, i);
}
static inline T *hck_ty_mk1(uint16_t c, T *nm) {
    (void)c;
    HolKernel *k = g_hck_cur_k;
    HolType *ty = hk_ty_var(k, HCK_STR_ID(nm));
    if (__builtin_expect(!ty, 0))
        hck_fail_from_kernel(k);
    return RC_HOST_VAL(ty);
}
static inline T *hck_ty_mk2(uint16_t c, T *nm, T *args_list) {
    HolKernel *k = g_hck_cur_k;
    HolDecl *env = g_hck_cur_env;
    if (__builtin_expect(env != NULL, 1)) {
        HolDecl *op = hck_lookup_type_prov(k, env, HCK_STR_ID(nm));
        if (__builtin_expect(op != NULL, 1)) {
            uint32_t arity = op->arity;
            HolType *small[8];
            HolType **args = small;
            if (__builtin_expect(arity > 8u, 0)) {
                args = (HolType **)malloc((size_t)arity * sizeof(HolType *));
                if (!args)
                    rc_refinement_fail("out of memory building HOL type");
            }
            uint32_t nargs = 0u;
            bool ok = true;
            for (T *p = args_list; RC_TAG_intern(p) == C_hl_tycons; p = RC_KID_intern(p, 1)) {
                T *elem = RC_KID_intern(p, 0);
                if (__builtin_expect(nargs >= arity || !RC_IS_HOST(elem), 0)) {
                    ok = false;
                    break;
                }
                args[nargs++] = (HolType *)RC_HOST_PTR(elem);
            }
            if (__builtin_expect(ok && nargs == arity, 1)) {
                HolType *ty = hk_ty_app(k, op, nargs ? args : NULL, nargs);
                if (__builtin_expect(args != small, 0))
                    free(args);
                if (__builtin_expect(ty != NULL, 1)) {
                    if (nargs > 0u) {
                        ty->rc_tys = args_list;
                        ty->rc_tys_gen = (uint32_t)rc_intern_collect_gen();
                    }
                    return RC_HOST_VAL(ty);
                }
                if (k->status == HOL_FOREIGN) {
                    /* Preserve module error priority over branch-anchor check. */
                    k->status = HOL_OK;
                    k->reason = HOL_R_NONE;
                    return RC_MK2_intern(c, nm, args_list);
                }
                hck_fail_from_kernel(k);
            }
            if (__builtin_expect(args != small, 0))
                free(args);
        }
    }
    return RC_MK2_intern(c, nm, args_list);
}
static inline bool hck_ty_worthy(T *x, uint32_t min_h) {
    if (__builtin_expect(RC_IS_HOST(x), 1))
        return ((const HolType *)RC_HOST_PTR(x))->height >= min_h;
    return rc_intern_memo_worthy(x, min_h);
}
static inline bool hck_eq_ty(T *a, T *b) {
    if (a == b) return true;
    if (__builtin_expect((((uintptr_t)a ^ (uintptr_t)b) & 7u) == 0u, 1)) return false;
    return rc_order_cmp(S_Type, a, b) == 0;
}

#define RC_HOST_VIEW_Type 1
#define RC_VIEW_ACCEPTS_Type(x) (RC_IS_HOST(x) || (RC_IS_INODE(x) && RC_INODE(x)->ctor != RC_INTERN_BYTES))
#define RC_TAG_s_Type(x)        hck_ty_tag(x)
#define RC_KID_s_Type(x, i)     hck_ty_kid((x), (i))
#define RC_MK1_s_Type(c, a)     hck_ty_mk1((uint16_t)(c), (a))
#define RC_MK2_s_Type(c, a, b)  hck_ty_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_s_Type(x, i)    (RC_IS_HOST(x) ? (rc_refinement_fail("unexpected Type slot"), (T **)NULL) : rc_intern_slot((x), (i)))
#define RC_LAW_HAS_s_Type(x, b) ((void)(x), (void)(b), false)
#define RC_LAW_SET_s_Type(x, b) ((void)(x), (void)(b))
#define RC_WORTHY_s_Type(x, h)  hck_ty_worthy((x), (h))
#define RC_DIAG_s_Type(x)       ((void)(x), false)
#define RC_EQ_s_Type(a, b)      hck_eq_ty((a), (b))

/* ── Term: direct view of HolTerm* (with rc_intern fallback for templates) */
static inline uint16_t hck_tm_tag(T *x) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        static const uint16_t tbl[4] = {C_hl_Var, C_hl_Const, C_hl_Comb, C_hl_Abs};
        return tbl[((const HolTerm *)RC_HOST_PTR(x))->kind];
    }
    return RC_TAG_intern(x);
}
static inline T *hck_tm_kid(T *x, int i) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        const HolTerm *tm = (const HolTerm *)RC_HOST_PTR(x);
        if (tm->kind <= HOL_TM_CONST)
            return i == 0 ? HCK_STR_VAL(g_hck_cur_k->tag, tm->u.leaf.name) : RC_HOST_VAL(tm->type);
        return i == 0 ? RC_HOST_VAL(tm->u.node.l) : RC_HOST_VAL(tm->u.node.r);
    }
    return RC_KID_intern(x, i);
}
static inline T *hck_tm_mk2(uint16_t c, T *a, T *b) {
    HolKernel *k = g_hck_cur_k;
    switch (c) {
    case C_hl_Var:
        if (__builtin_expect(RC_IS_HOST(b), 1)) {
            HolTerm *tm = hk_tm_var(k, HCK_STR_ID(a), (HolType *)RC_HOST_PTR(b));
            if (__builtin_expect(!tm, 0))
                hck_fail_from_kernel(k);
            return RC_HOST_VAL(tm);
        }
        return RC_MK2_intern(c, a, b);
    case C_hl_Const:
        if (__builtin_expect(RC_IS_HOST(b) && g_hck_cur_env != NULL, 1)) {
            HolDecl *d = hck_lookup_const_prov(k, g_hck_cur_env, HCK_STR_ID(a));
            if (__builtin_expect(d != NULL, 1)) {
                HolTerm *tm = hk_tm_const(k, d, (HolType *)RC_HOST_PTR(b));
                if (__builtin_expect(tm != NULL, 1))
                    return RC_HOST_VAL(tm);
                if (k->status == HOL_FOREIGN) {
                    k->status = HOL_OK;
                    k->reason = HOL_R_NONE;
                    return RC_MK2_intern(c, a, b);
                }
                hck_fail_from_kernel(k);
            }
        }
        return RC_MK2_intern(c, a, b);
    case C_hl_Comb:
        if (__builtin_expect(RC_IS_HOST(a) && RC_IS_HOST(b), 1)) {
            HolTerm *l = (HolTerm *)RC_HOST_PTR(a);
            HolTerm *r = (HolTerm *)RC_HOST_PTR(b);
            if (__builtin_expect(hk_ty_is_fun(k, l->type) && l->type->args[0] == r->type, 1)) {
                HolTerm *tm = hk_tm_node(k, HOL_TM_COMB, l, r, l->type->args[1]);
                if (__builtin_expect(tm != NULL, 1))
                    return RC_HOST_VAL(tm);
                if (k->status == HOL_FOREIGN) {
                    k->status = HOL_OK;
                    k->reason = HOL_R_NONE;
                    return RC_MK2_intern(c, a, b);
                }
                hck_fail_from_kernel(k);
            }
        }
        return RC_MK2_intern(c, a, b);
    case C_hl_Abs:
        if (__builtin_expect(RC_IS_HOST(a) && RC_IS_HOST(b), 1)) {
            HolTerm *l = (HolTerm *)RC_HOST_PTR(a);
            HolTerm *r = (HolTerm *)RC_HOST_PTR(b);
            if (__builtin_expect(l->kind == HOL_TM_VAR, 1)) {
                HolType *fty = hk_ty_fun(k, l->type, r->type);
                if (__builtin_expect(!fty, 0)) {
                    if (k->status == HOL_FOREIGN) {
                        k->status = HOL_OK;
                        k->reason = HOL_R_NONE;
                        return RC_MK2_intern(c, a, b);
                    }
                    hck_fail_from_kernel(k);
                }
                HolTerm *tm = hk_tm_node(k, HOL_TM_ABS, l, r, fty);
                if (__builtin_expect(tm != NULL, 1))
                    return RC_HOST_VAL(tm);
                if (k->status == HOL_FOREIGN) {
                    k->status = HOL_OK;
                    k->reason = HOL_R_NONE;
                    return RC_MK2_intern(c, a, b);
                }
                hck_fail_from_kernel(k);
            }
        }
        return RC_MK2_intern(c, a, b);
    default:
        return RC_MK2_intern(c, a, b);
    }
}
static inline T *hck_tm_slot_get(T *x, int i) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        (void)i;
        const HolTerm *tm = (const HolTerm *)RC_HOST_PTR(x);
        return (tm->flags & HOL_TMF_RC_TYPED) ? RC_HOST_VAL(tm->type) : NULL;
    }
    return *rc_intern_slot(x, i);
}
static inline void hck_tm_slot_set(T *x, int i, T *v) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        (void)i;
        HolTerm *tm = (HolTerm *)RC_HOST_PTR(x);
        if (__builtin_expect(v == RC_HOST_VAL(tm->type), 1))
            tm->flags |= HOL_TMF_RC_TYPED;
        return;
    }
    *rc_intern_slot(x, i) = v;
}
static inline bool hck_tm_law_has(T *x, unsigned bit) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        const HolTerm *tm = (const HolTerm *)RC_HOST_PTR(x);
        return (tm->flags & (uint16_t)(HOL_TMF_RC_LAW0 << bit)) != 0u;
    }
    return rc_intern_law_has(x, bit);
}
static inline void hck_tm_law_set(T *x, unsigned bit) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        HolTerm *tm = (HolTerm *)RC_HOST_PTR(x);
        tm->flags |= (uint16_t)(HOL_TMF_RC_LAW0 << bit);
        return;
    }
    rc_intern_law_set(x, bit);
}
static inline bool hck_tm_worthy(T *x, uint32_t min_h) {
    if (__builtin_expect(RC_IS_HOST(x), 1)) {
        const HolTerm *tm = (const HolTerm *)RC_HOST_PTR(x);
        return (tm->flags & HOL_TMF_SHARED) != 0u && tm->height >= min_h;
    }
    return rc_intern_memo_worthy(x, min_h);
}
static inline bool hck_eq_tm(T *a, T *b) {
    if (a == b) return true;
    if (__builtin_expect((((uintptr_t)a ^ (uintptr_t)b) & 7u) == 0u, 1)) return false;
    return rc_order_cmp(S_Term, a, b) == 0;
}

#define RC_HOST_VIEW_Term 1
#define RC_VIEW_ACCEPTS_Term(x) (RC_IS_HOST(x) || (RC_IS_INODE(x) && RC_INODE(x)->ctor != RC_INTERN_BYTES))
#define RC_TAG_s_Term(x)        hck_tm_tag(x)
#define RC_KID_s_Term(x, i)     hck_tm_kid((x), (i))
#define RC_MK2_s_Term(c, a, b)  hck_tm_mk2((uint16_t)(c), (a), (b))
#define RC_SLOT_GET_s_Term(x, i)    hck_tm_slot_get((x), (i))
#define RC_SLOT_SET_s_Term(x, i, v) hck_tm_slot_set((x), (i), (v))
#define RC_LAW_HAS_s_Term(x, b) hck_tm_law_has((x), (b))
#define RC_LAW_SET_s_Term(x, b) hck_tm_law_set((x), (b))
#define RC_WORTHY_s_Term(x, h)  hck_tm_worthy((x), (h))
#define RC_DIAG_s_Term(x)       rc_intern_is_diag(x)
#define RC_EQ_s_Term(a, b)      hck_eq_tm((a), (b))

#endif /* HOL_HOST_VIEWS_INC */
