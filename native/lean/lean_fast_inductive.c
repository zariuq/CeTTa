/* Mutual & Nested Inductive Admission Checker
 * Exact 1-to-1 semantics of native/lean/lean_inductive.c using native
 * locally-nameless FE_FVAR + fk_abstract, covering Lean 4.36, 4.37.0,
 * 4.37.1, and 4.38.0-rc1 (declared features & computed features). */
#include "lean_fast.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    uint32_t fv;
    FExpr    fve;
    FExpr    type;
} IBind;

typedef struct {
    IBind   *items;
    uint32_t count;
} ITel;

typedef struct {
    ITel     inputs;
    FExpr    target;
    uint32_t family; /* 1-based, 0 = non-recursive */
} IRec;

typedef struct {
    FName     name;
    FExpr     prefix, result;
    FastDecl *decl;
    ITel      fields;
    IRec     *rec;
    IBind     minor;
} ICtor;

typedef struct {
    FName     name, rec_name;
    FExpr     prefix;
    uint32_t  mark_fv;
    FExpr     mark;
    FastDecl *decl;
    ITel      indices;
    IBind     motive, major;
    ICtor    *ctors;
    uint32_t  count;
    FastDecl *claim;
} IFam;

typedef struct {
    FExpr    key;
    uint32_t val;
    uint32_t stamp;
    uint8_t  tag;
} IndMemoSlot;

typedef struct {
    FastKernel *k;
    FastDecl   *decls;
    uint32_t    n_fam, n_ctor, n_rec, n_total;
    FLevel     *levels;
    uint32_t    n_levels;
    FLevel      result_level;
    FLevel     *rec_levels;
    uint32_t    n_rec_levels;
    ITel        params, marks, motives, minors;
    struct { uint32_t *fvs; FExpr *types; uint32_t count; } front;
    IFam       *fams;
    uint32_t    size;
    bool        recursive, reflexive, impredicative, large, singleton;
    /* Lossless stamped DAG memo table (immune to k->walk_memo re-entrancy) */
    IndMemoSlot *memo;
    uint32_t     memo_mask;
    uint32_t     memo_used;
    /* Simple cleanup list for heap allocations inside inductive check */
    void      **allocs;
    uint32_t    alloc_cnt, alloc_cap;
} IndCtx;

static inline uint32_t ind_memo_hash(FExpr key, uint8_t tag, uint32_t stamp) {
    uint32_t h = key * 0x9e3779b1u ^ ((uint32_t)tag * 0x85ebca77u) ^ (stamp * 0xc2b2ae3du);
    h ^= h >> 16;
    h *= 0x7feb352du;
    h ^= h >> 15;
    return h;
}

static bool ind_memo_get(const IndCtx *b, FExpr key, uint8_t tag, uint32_t stamp, uint32_t *out) {
    if (!b->memo) return false;
    uint32_t mask = b->memo_mask;
    uint32_t s = ind_memo_hash(key, tag, stamp) & mask;
    while (b->memo[s].key) {
        if (b->memo[s].key == key && b->memo[s].tag == tag && b->memo[s].stamp == stamp) {
            *out = b->memo[s].val;
            return true;
        }
        s = (s + 1u) & mask;
    }
    return false;
}

static void ind_memo_put(IndCtx *b, FExpr key, uint8_t tag, uint32_t stamp, uint32_t val) {
    if (!b->memo) {
        uint32_t cap = 1024u;
        b->memo = calloc(cap, sizeof(*b->memo));
        if (!b->memo) return;
        b->memo_mask = cap - 1u;
        b->memo_used = 0u;
    } else if ((b->memo_used + 1u) * 2u > b->memo_mask + 1u) {
        uint32_t ncap = (b->memo_mask + 1u) * 2u;
        IndMemoSlot *nm = calloc(ncap, sizeof(*nm));
        if (!nm) return;
        uint32_t nmask = ncap - 1u;
        for (uint32_t i = 0; i <= b->memo_mask; ++i) {
            if (b->memo[i].key) {
                uint32_t s = ind_memo_hash(b->memo[i].key, b->memo[i].tag, b->memo[i].stamp) & nmask;
                while (nm[s].key) s = (s + 1u) & nmask;
                nm[s] = b->memo[i];
            }
        }
        free(b->memo);
        b->memo = nm;
        b->memo_mask = nmask;
    }
    uint32_t mask = b->memo_mask;
    uint32_t s = ind_memo_hash(key, tag, stamp) & mask;
    while (b->memo[s].key) {
        if (b->memo[s].key == key && b->memo[s].tag == tag && b->memo[s].stamp == stamp) {
            b->memo[s].val = val;
            return;
        }
        s = (s + 1u) & mask;
    }
    b->memo[s] = (IndMemoSlot){key, val, stamp, tag};
    ++b->memo_used;
}

static void *i_alloc(IndCtx *b, size_t cnt, size_t elem) {
    if (!cnt) return NULL;
    if (cnt > SIZE_MAX / elem) { fk_fail(b->k, LEAN_RESOURCE, "inductive alloc"); return NULL; }
    void *p = calloc(cnt, elem);
    if (!p) { fk_fail(b->k, LEAN_RESOURCE, "inductive alloc"); return NULL; }
    if (b->alloc_cnt == b->alloc_cap) {
        uint32_t ncap = b->alloc_cap ? b->alloc_cap * 2u : 64u;
        void **na = realloc(b->allocs, (size_t)ncap * sizeof(*na));
        if (!na) { free(p); fk_fail(b->k, LEAN_RESOURCE, "inductive alloc"); return NULL; }
        b->allocs = na; b->alloc_cap = ncap;
    }
    b->allocs[b->alloc_cnt++] = p;
    return p;
}

static void i_free_all(IndCtx *b) {
    free(b->memo);
    for (uint32_t i = 0; i < b->alloc_cnt; ++i) free(b->allocs[i]);
    free(b->allocs);
}

static uint32_t i_fresh(IndCtx *b, FExpr type) {
    return fk_push_local(b->k, type, 0);
}

static FExpr i_apply(FastKernel *k, FExpr x, ITel tel) {
    for (uint32_t i = 0; x && i < tel.count; ++i) x = fk_mk_app(k, x, tel.items[i].fve, 1);
    return x;
}

static FExpr i_spine(const FastKernel *k, FExpr e, uint32_t *argc) {
    uint32_t n = 0;
    while (fk_node(k, e)->tag == FE_APP) { e = fk_node(k, e)->a; ++n; }
    *argc = n;
    return e;
}

static FExpr i_arg(const FastKernel *k, FExpr e, uint32_t from_right) {
    while (from_right--) e = fk_node(k, e)->a;
    return fk_node(k, e)->b;
}

static FExpr i_abstract(IndCtx *b, FExprTag op, ITel tel, FExpr body) {
    FastKernel *k = b->k;
    if (!tel.count) return body;
    uint32_t *fvs = i_alloc(b, tel.count, sizeof(uint32_t));
    if (!fvs) return 0;
    for (uint32_t i = 0; i < tel.count; ++i) fvs[i] = tel.items[i].fv;
    body = fk_abstract(k, body, fvs, tel.count);
    for (uint32_t i = tel.count; body && i; --i) {
        FExpr ty = (i > 1) ? fk_abstract(k, tel.items[i - 1u].type, fvs, i - 1u) : tel.items[i - 1u].type;
        body = ty ? (op == FE_PI ? fk_mk_pi(k, ty, body, 1) : fk_mk_lam(k, ty, body, 1)) : 0;
    }
    return body;
}

static FExpr i_arrow(FastKernel *k, FExpr a, FExpr b) {
    /* Both a and b are locally-nameless (no loose bvars!) so b needs zero shift! */
    return fk_mk_pi(k, a, b, 1);
}

static bool i_occurs(IndCtx *b, FExpr e) {
    FastKernel *k = b->k;
    if (!e || !fk_tick(k)) return true;
    const FastExpr *nd = fk_node(k, e);
    if (nd->tag == FE_CONST) {
        for (uint32_t i = 0; i < b->n_fam; ++i)
            if (nd->a == b->decls[i].name) return true;
        return false;
    }
    if (nd->tag == FE_FVAR) {
        for (uint32_t i = 0; i < b->marks.count; ++i)
            if (nd->a == b->marks.items[i].fv) return true;
        return false;
    }
    if (nd->tag < FE_APP || nd->tag > FE_PROJ) return false;
    uint32_t stamp = b->marks.count + 1u, cached = 0u;
    if (ind_memo_get(b, e, 2u, stamp, &cached)) return cached != 0u;
    bool res = false;
    switch ((FExprTag)nd->tag) {
    case FE_APP: case FE_LAM: case FE_PI:
        res = i_occurs(b, nd->a) || i_occurs(b, nd->b);
        break;
    case FE_LET:
        res = i_occurs(b, nd->a) || i_occurs(b, nd->b) || i_occurs(b, nd->extra);
        break;
    case FE_PROJ:
        res = i_occurs(b, nd->extra);
        break;
    default: break;
    }
    if (!k->status) ind_memo_put(b, e, 2u, stamp, res ? 1u : 0u);
    return res;
}

static bool i_uniform(IndCtx *b, FExpr t) {
    FastKernel *k = b->k;
    if (!i_occurs(b, t)) return !k->status;
    if (!fk_tick(k)) return false;
    uint32_t stamp = b->marks.count + 1u, cached = 0u;
    if (ind_memo_get(b, t, 3u, stamp, &cached)) return cached != 0u;
    const FastExpr *nd = fk_node(k, t);
    bool res = true;
    if (nd->tag == FE_APP || nd->tag == FE_CONST) {
        for (uint32_t i = 0; i < b->n_fam; ++i)
            if (fk_expr_eq(k, t, b->fams[i].prefix)) {
                ind_memo_put(b, t, 3u, stamp, 1u);
                return true;
            }
        if (nd->tag == FE_CONST) {
            ind_memo_put(b, t, 3u, stamp, 0u);
            return false;
        }
    }
    switch ((FExprTag)nd->tag) {
    case FE_APP: case FE_LAM: case FE_PI:
        res = i_uniform(b, nd->a) && i_uniform(b, nd->b);
        break;
    case FE_LET:
        res = i_uniform(b, nd->a) && i_uniform(b, nd->b) && i_uniform(b, nd->extra);
        break;
    case FE_PROJ:
        res = i_uniform(b, nd->extra);
        break;
    default: res = true; break;
    }
    if (!k->status) ind_memo_put(b, t, 3u, stamp, res ? 1u : 0u);
    return res;
}

static bool is_reserved_name(const FastKernel *k, FName nm) {
    while (nm > FNAME_ANON && k->names[nm].parent != FNAME_ANON) nm = k->names[nm].parent;
    return nm == k->n_nested;
}

static bool uses_reserved(IndCtx *b, FExpr e) {
    FastKernel *k = b->k;
    if (!e || !fk_tick(k)) return true;
    const FastExpr *nd = fk_node(k, e);
    if ((nd->tag == FE_CONST || nd->tag == FE_PROJ) && is_reserved_name(k, nd->a)) return true;
    if (nd->tag < FE_APP || nd->tag > FE_PROJ) return false;
    uint32_t cached = 0u;
    if (ind_memo_get(b, e, 1u, 1u, &cached)) return cached != 0u;
    bool res = false;
    switch ((FExprTag)nd->tag) {
    case FE_APP: case FE_LAM: case FE_PI:
        res = uses_reserved(b, nd->a) || uses_reserved(b, nd->b);
        break;
    case FE_LET:
        res = uses_reserved(b, nd->a) || uses_reserved(b, nd->b) || uses_reserved(b, nd->extra);
        break;
    case FE_PROJ:
        res = uses_reserved(b, nd->extra);
        break;
    default: break;
    }
    if (!k->status) ind_memo_put(b, e, 1u, 1u, res ? 1u : 0u);
    return res;
}

static FastDecl *find_input(IndCtx *b, LeanDeclKind kind, FName nm) {
    for (uint32_t i = 0; i < b->n_total; ++i)
        if (b->decls[i].kind == kind && b->decls[i].name == nm) return &b->decls[i];
    return NULL;
}

static FExpr strip_param_hints(FastKernel *k, FExpr ty) {
    while (fk_node(k, ty)->tag == FE_APP) {
        FExpr f = fk_node(k, ty)->a;
        bool two = fk_node(k, f)->tag == FE_APP;
        FExpr h = two ? fk_node(k, f)->a : f;
        if (fk_node(k, h)->tag != FE_CONST) break;
        FName nm = fk_node(k, h)->a;
        if (two ? (nm != k->n_opt_param && nm != k->n_auto_param)
                : (nm != k->n_out_param && nm != k->n_semi_out_param)) break;
        FExpr plain = fk_node(k, two ? f : ty)->b;
        if (!fk_def_eq(k, ty, plain, NULL)) break;
        ty = plain;
    }
    return ty;
}

/* Forward from lean_fast_check.c */
bool fk_formation(FastKernel *k, FExpr e, FLevel *out_lvl, FastTraceBuf *tr);
FLevel fk_level_of(FastKernel *k, FExpr e, FLevel *out_raw_field_lvl);

static FExpr open_params(IndCtx *b, FExpr type, bool initial) {
    FastKernel *k = b->k;
    for (uint32_t i = 0; i < b->params.count; ++i) {
        type = fk_whnf(k, type, NULL);
        if (!type || fk_node(k, type)->tag != FE_PI) return 0;
        FExpr dom = fk_node(k, type)->a, body = fk_node(k, type)->b;
        IBind *p = &b->params.items[i];
        if (initial) {
            uint32_t fv = i_fresh(b, dom);
            *p = (IBind){fv, fk_mk_fvar(k, fv), strip_param_hints(k, dom)};
        } else {
            if (!fk_def_eq(k, dom, p->type, NULL)) return 0;
        }
        type = fk_inst1(k, body, p->fve);
    }
    return type;
}

static bool read_family(IndCtx *b, IFam *f, FExpr type, uint32_t claimed) {
    FastKernel *k = b->k;
    FExpr t = fk_whnf(k, type, NULL);
    IBind *args = NULL;
    uint32_t cnt = 0, cap = 0;
    while (t && fk_node(k, t)->tag == FE_PI) {
        FExpr dom = fk_node(k, t)->a, body = fk_node(k, t)->b;
        uint32_t fv = i_fresh(b, dom);
        FExpr fve = fk_mk_fvar(k, fv);
        if (cnt == cap) {
            uint32_t ncap = cap ? cap * 2u : 8u;
            IBind *na = realloc(args, (size_t)ncap * sizeof(*na));
            if (!na) { free(args); return fk_fail(k, LEAN_RESOURCE, "indices"); }
            args = na; cap = ncap;
        }
        args[cnt++] = (IBind){fv, fve, strip_param_hints(k, dom)};
        t = fk_whnf(k, fk_inst1(k, body, fve), NULL);
    }
    if (!t || fk_node(k, t)->tag != FE_SORT || cnt != claimed) {
        for (uint32_t i = cnt; i; --i) fk_pop_local(k, args[i - 1u].fv);
        free(args);
        return false;
    }
    f->indices.count = cnt;
    f->indices.items = cnt ? i_alloc(b, cnt, sizeof(IBind)) : NULL;
    if (cnt && !f->indices.items) { free(args); return false; }
    if (cnt) memcpy(f->indices.items, args, (size_t)cnt * sizeof(IBind));
    free(args);
    FExpr maj_ty = i_apply(k, f->prefix, f->indices);
    uint32_t mfv = i_fresh(b, maj_ty);
    f->major = (IBind){mfv, fk_mk_fvar(k, mfv), maj_ty};
    fk_pop_local(k, mfv);
    for (uint32_t i = cnt; i; --i) fk_pop_local(k, f->indices.items[i - 1u].fv);
    FLevel lvl = fk_node(k, t)->a;
    if (b->result_level == UINT32_MAX) b->result_level = lvl;
    return fk_lvl_eq(k, b->result_level, lvl);
}

static FExpr specialize_container(FastKernel *k, const FastDecl *d, FExpr prefix) {
    uint32_t cnt;
    FExpr h = i_spine(k, prefix, &cnt);
    FLevel ibuf; uint32_t uc = 0;
    const FLevel *us = fk_const_levels(k, fk_node(k, h), &ibuf, &uc);
    if (uc != d->params_count) return 0;
    bool prev_rebuild = k->lvl_rebuild;
    k->lvl_rebuild = true;
    FExpr t = uc ? fk_inst_levels(k, d->type, &k->fn_pool[d->params_off], us, uc) : d->type;
    k->lvl_rebuild = prev_rebuild;
    for (uint32_t i = cnt; i; --i) {
        if (fk_node(k, t)->tag != FE_PI) return 0;
        t = fk_inst1(k, fk_node(k, t)->b, i_arg(k, prefix, i - 1u));
    }
    return t;
}

static bool add_nested(IndCtx *b, const FastDecl *d, FExpr prefix) {
    FastKernel *k = b->k;
    if (b->size == b->n_rec || d->kind != LD_FAMILY) return false;
    if (fk_exact_lbb(k, prefix) != 0) return false;
    /* Check prefix mentions ONLY block parameters (no constructor fields) */
    FExpr closed = i_abstract(b, FE_LAM, b->params, prefix);
    if (!closed || !fk_is_closed_exact(k, closed)) return false;
    FExpr fam_ty = specialize_container(k, d, prefix);
    if (!fam_ty || i_occurs(b, fam_ty)) return false;
    FExpr pi_ty = i_abstract(b, FE_PI, b->params, fam_ty);
    /* Temporarily verify closed : pi_ty at empty lctx */
    if (!fk_formation(k, pi_ty, NULL, NULL) || !fk_check(k, closed, pi_ty, NULL)) return false;
    IFam *f = &b->fams[b->size++];
    f->name = d->name;
    f->prefix = prefix;
    uint32_t mfv = i_fresh(b, fam_ty);
    f->mark_fv = mfv;
    f->mark = fk_mk_fvar(k, mfv);
    b->marks.items[b->marks.count++] = (IBind){mfv, f->mark, fam_ty};
    char suffix[32];
    snprintf(suffix, sizeof suffix, "rec_%u", b->size - b->n_fam);
    f->rec_name = fk_name_suffix(k, b->fams[0].name, suffix);
    if (!read_family(b, f, fam_ty, d->indices)) return false;
    f->count = d->ctors_count;
    f->ctors = f->count ? i_alloc(b, f->count, sizeof(ICtor)) : NULL;
    if (f->count && !f->ctors) return false;
    for (uint32_t j = 0; j < f->count; ++j) f->ctors[j].name = k->fn_pool[d->ctors_off + j];
    return true;
}

static uint32_t add_container(IndCtx *b, const FastDecl *d, FExpr prefix) {
    FastKernel *k = b->k;
    uint32_t cnt, family = 0;
    FExpr h = i_spine(k, prefix, &cnt);
    FLevel ibuf; uint32_t uc = 0;
    const FLevel *us = fk_const_levels(k, fk_node(k, h), &ibuf, &uc);
    for (uint32_t i = 0; i < d->members_count; ++i) {
        FName mnm = k->fn_pool[d->members_off + i];
        FExpr mem = fk_mk_const(k, mnm, us, uc, 1);
        for (uint32_t j = cnt; j; --j) mem = fk_mk_app(k, mem, i_arg(k, prefix, j - 1u), 1);
        const FastDecl *md = fk_find_decl(k, mnm);
        if (!md || !add_nested(b, md, mem)) return 0;
        if (fk_expr_eq(k, mem, prefix)) family = b->size;
    }
    return family;
}

static FExpr mark_containers(IndCtx *b, FExpr t) {
    FastKernel *k = b->k;
    if (!i_occurs(b, t)) return k->status ? 0 : t;
    FastExpr nd = *fk_node(k, t);
    if (nd.tag == FE_CONST) return t;
    if (!fk_tick(k)) return 0;
    uint32_t marks_before = b->marks.count;
    uint32_t stamp = marks_before + 1u, cached = 0u;
    if (ind_memo_get(b, t, 4u, stamp, &cached)) return (FExpr)cached;
    FExpr out = t;
    if (nd.tag == FE_APP) {
        uint32_t n;
        FExpr h = i_spine(k, t, &n);
        const FastDecl *d = (fk_node(k, h)->tag == FE_CONST && !i_occurs(b, h))
                            ? fk_find_decl(k, fk_node(k, h)->a) : NULL;
        if (d && d->kind == LD_FAMILY && n >= d->num_params) {
            FExpr prefix = t;
            for (uint32_t i = d->num_params; i < n; ++i) prefix = fk_node(k, prefix)->a;
            if (i_occurs(b, prefix)) {
                uint32_t fam = b->n_fam;
                while (fam < b->size && !fk_expr_eq(k, b->fams[fam].prefix, prefix)) ++fam;
                if (fam == b->size) fam = add_container(b, d, prefix) - 1u;
                if (fam >= b->size) return 0;
                FExpr marked = b->fams[fam].mark;
                for (uint32_t i = n - d->num_params; i; --i)
                    marked = fk_mk_app(k, marked, i_arg(k, t, i - 1u), 1);
                if (marked && b->marks.count == marks_before) ind_memo_put(b, t, 4u, stamp, marked);
                return marked;
            }
        }
        FExpr f = mark_containers(b, nd.a), a = f ? mark_containers(b, nd.b) : 0;
        out = a ? fk_mk_app(k, f, a, 1) : 0;
    } else if (nd.tag == FE_LAM || nd.tag == FE_PI) {
        FExpr d = mark_containers(b, nd.a), bd = d ? mark_containers(b, nd.b) : 0;
        out = bd ? (nd.tag == FE_LAM ? fk_mk_lam(k, d, bd, 1) : fk_mk_pi(k, d, bd, 1)) : 0;
    } else if (nd.tag == FE_LET) {
        FExpr ty = mark_containers(b, nd.a), va = ty ? mark_containers(b, nd.b) : 0,
              bd = va ? mark_containers(b, nd.extra) : 0;
        out = bd ? fk_mk_let(k, ty, va, bd, 1) : 0;
    } else if (nd.tag == FE_PROJ) {
        FExpr o = mark_containers(b, nd.extra);
        out = o ? fk_mk_proj(k, nd.a, nd.b, o, 1) : 0;
    }
    if (out && !k->status && b->marks.count == marks_before) ind_memo_put(b, t, 4u, stamp, out);
    return out;
}

static uint32_t target_family(IndCtx *b, FExpr type) {
    FastKernel *k = b->k;
    for (uint32_t i = 0; i < b->size; ++i) {
        FExpr t = type;
        uint32_t n = b->fams[i].indices.count;
        for (; n && fk_node(k, t)->tag == FE_APP && !i_occurs(b, fk_node(k, t)->b); --n)
            t = fk_node(k, t)->a;
        if (!n && fk_expr_eq(k, t, b->fams[i].mark)) return i + 1u;
    }
    return 0;
}

static bool read_recursive(IndCtx *b, FExpr type, IRec *out) {
    FastKernel *k = b->k;
    FExpr t = fk_whnf(k, type, NULL);
    IBind *args = NULL;
    uint32_t cnt = 0, cap = 0;
    while (t && fk_node(k, t)->tag == FE_PI) {
        FExpr dom = fk_node(k, t)->a, body = fk_node(k, t)->b;
        if (i_occurs(b, dom)) {
            for (uint32_t i = cnt; i; --i) fk_pop_local(k, args[i - 1u].fv);
            free(args);
            return false;
        }
        uint32_t fv = i_fresh(b, dom);
        FExpr fve = fk_mk_fvar(k, fv);
        if (cnt == cap) {
            uint32_t ncap = cap ? cap * 2u : 8u;
            IBind *na = realloc(args, (size_t)ncap * sizeof(*na));
            if (!na) { free(args); return fk_fail(k, LEAN_RESOURCE, "rec inputs"); }
            args = na; cap = ncap;
        }
        args[cnt++] = (IBind){fv, fve, strip_param_hints(k, dom)};
        t = fk_whnf(k, fk_inst1(k, body, fve), NULL);
    }
    if (cnt) {
        out->inputs.items = i_alloc(b, cnt, sizeof(IBind));
        if (!out->inputs.items) { free(args); return false; }
        memcpy(out->inputs.items, args, (size_t)cnt * sizeof(IBind));
    }
    out->inputs.count = cnt;
    for (uint32_t i = cnt; i; --i) fk_pop_local(k, args[i - 1u].fv);
    free(args);
    if (!t) return false;
    out->target = t;
    if (!i_occurs(b, t)) return !k->status;
    out->family = target_family(b, t);
    return out->family != 0;
}

static bool fvar_occurs_rec(FastKernel *k, FExpr e, uint32_t fv, uint32_t stamp) {
    const FastExpr *nd = fk_node(k, e);
    if (!(nd->flags & FE_F_HAS_FVAR)) return false;
    if (nd->tag == FE_FVAR) return nd->a == fv;
    uint32_t slot = (e * 0x9e3779b1u) & k->walk_memo_mask;
    if (k->walk_memo[slot].stamp == stamp && k->walk_memo[slot].key == e)
        return k->walk_memo[slot].val != 0u;
    bool res = false;
    switch ((FExprTag)nd->tag) {
    case FE_APP: case FE_LAM: case FE_PI:
        res = fvar_occurs_rec(k, nd->a, fv, stamp) || fvar_occurs_rec(k, nd->b, fv, stamp);
        break;
    case FE_LET:
        res = fvar_occurs_rec(k, nd->a, fv, stamp) || fvar_occurs_rec(k, nd->b, fv, stamp) ||
              fvar_occurs_rec(k, nd->extra, fv, stamp);
        break;
    case FE_PROJ:
        res = fvar_occurs_rec(k, nd->extra, fv, stamp);
        break;
    default: break;
    }
    k->walk_memo[slot] = (FastCache1){e, res ? 1u : 0u, stamp, 0u};
    return res;
}

static bool fvar_occurs_in(FastKernel *k, FExpr e, uint32_t fv) {
    if (!(fk_node(k, e)->flags & FE_F_HAS_FVAR)) return false;
    uint32_t stamp = ++k->walk_stamp;
    if (!stamp) {
        memset(k->walk_memo, 0, ((size_t)k->walk_memo_mask + 1u) * sizeof(FastCache1));
        stamp = ++k->walk_stamp;
    }
    return fvar_occurs_rec(k, e, fv, stamp);
}

static bool read_constructor(IndCtx *b, uint32_t fam_idx, ICtor *c) {
    FastKernel *k = b->k;
    IFam *f = &b->fams[fam_idx];
    bool gen = (fam_idx >= b->n_fam);
    FastDecl *src = gen ? NULL : find_input(b, LD_CTOR, c->name);
    c->decl = src;
    const FastDecl *d = gen ? fk_find_decl(k, c->name) : src;
    if (!d || d->kind != LD_CTOR || d->family != f->name) return false;

    FExpr type = 0;
    if (!gen) {
        if (d->params_count != k->cur_params_count ||
            (d->params_count && memcmp(&k->fn_pool[d->params_off], &k->fn_pool[k->cur_params_off],
                                       (size_t)d->params_count * sizeof(FName))) ||
            d->num_params != b->params.count ||
            d->ordinal != (uint32_t)(c - f->ctors) ||
            !fk_formation(k, d->type, NULL, NULL))
            return fk_fail(k, LEAN_REFUSE, "constructor type");
        FExpr raw = d->type;
        for (uint32_t i = 0; i < b->params.count; ++i) {
            if (fk_node(k, raw)->tag != FE_PI || i_occurs(b, fk_node(k, raw)->a))
                return fk_fail(k, LEAN_REFUSE, "constructor parameter domain");
            raw = fk_node(k, raw)->b;
        }
        type = open_params(b, d->type, false);
        if (!type) return fk_fail(k, LEAN_REFUSE, "constructor parameters");
        if (!i_uniform(b, type)) return fk_fail(k, LEAN_REFUSE, "nonuniform inductive occurrence");
        c->prefix = i_apply(k, fk_mk_const(k, d->name, b->levels, b->n_levels, 1), b->params);
    } else {
        uint32_t argc;
        FExpr h = i_spine(k, f->prefix, &argc);
        FLevel ibuf; uint32_t uc = 0;
        const FLevel *us = fk_const_levels(k, fk_node(k, h), &ibuf, &uc);
        type = specialize_container(k, d, f->prefix);
        c->prefix = fk_mk_const(k, d->name, us, uc, 1);
        for (uint32_t i = argc; i; --i) c->prefix = fk_mk_app(k, c->prefix, i_arg(k, f->prefix, i - 1u), 1);
    }

    FExpr marked = type ? mark_containers(b, type) : 0;
    if (!marked) return fk_fail(k, LEAN_REFUSE, "nested occurrence");
    if (gen || !fk_expr_eq(k, marked, type)) {
        FExpr rest = i_abstract(b, FE_PI, b->params, i_abstract(b, FE_PI, b->marks, marked));
        if (!rest || !fk_formation(k, rest, NULL, NULL))
            return fk_fail(k, LEAN_REFUSE, "constructor of a nested type");
    }

    uint32_t n = 0;
    for (FExpr it = type; fk_node(k, it)->tag == FE_PI; it = fk_node(k, it)->b) ++n;
    if (n != d->fields) return fk_fail(k, LEAN_REFUSE, "constructor field count");
    c->fields = (ITel){n ? i_alloc(b, n, sizeof(IBind)) : NULL, n};
    c->rec = n ? i_alloc(b, n, sizeof(IRec)) : NULL;
    FLevel *flvls = (src && n) ? i_alloc(b, n, sizeof(FLevel)) : NULL;
    if (n && (!c->fields.items || !c->rec || (src && !flvls))) return false;
    if (src && n > 64) {
        src->field_uses_ext = calloc(n, 1);
        if (!src->field_uses_ext) return fk_fail(k, LEAN_RESOURCE, "field uses");
    }

    bool check_large = !k->version->declares_features && b->n_fam == 1 &&
                       b->n_ctor == 1 && !fk_lvl_is_pos(k, b->result_level);
    bool split_ctx = (src != NULL && !fk_expr_eq(k, marked, type));
    FExpr *dom_ws = (split_ctx && n) ? i_alloc(b, n, sizeof(FExpr)) : NULL;
    FExpr *dom_ms = (split_ctx && n) ? i_alloc(b, n, sizeof(FExpr)) : NULL;
    if (split_ctx && n && (!dom_ws || !dom_ms)) return false;
    FExpr cur_written = type, cur_marked = marked;
    for (uint32_t i = 0; i < n; ++i) {
        FExpr dom_w = fk_node(k, cur_written)->a, bd_w = fk_node(k, cur_written)->b;
        FExpr dom_m = fk_node(k, cur_marked)->a,  bd_m = fk_node(k, cur_marked)->b;
        if (split_ctx) { dom_ws[i] = dom_w; dom_ms[i] = dom_m; }
        /* Keep k->lctx on the written (own) domain for src!=NULL and marked (scope) for gen;
         * temporarily swap to marked types ONLY for read_recursive when split_ctx is active! */
        if (i_occurs(b, dom_w)) {
            b->recursive = true;
            b->reflexive |= (fk_node(k, dom_w)->tag == FE_PI);
            if (split_ctx && i > 0) {
                for (uint32_t j = 0; j < i; ++j) k->lctx[c->fields.items[j].fv].type = dom_ms[j];
                fk_bump_decl_stamp(k);
            }
            bool rec_ok = read_recursive(b, dom_m, &c->rec[i]);
            if (split_ctx && i > 0) {
                for (uint32_t j = 0; j < i; ++j) k->lctx[c->fields.items[j].fv].type = dom_ws[j];
                fk_bump_decl_stamp(k);
            }
            if (!rec_ok) {
                for (uint32_t j = i; j; --j) fk_pop_local(k, c->fields.items[j - 1u].fv);
                return fk_fail(k, LEAN_REFUSE, "strict positivity");
            }
        }
        FLevel raw_fl = 0;
        FLevel lvl = fk_level_of(k, src ? dom_w : dom_m, &raw_fl);
        if (k->status) {
            for (uint32_t j = i; j; --j) fk_pop_local(k, c->fields.items[j - 1u].fv);
            return false;
        }
        if (!b->impredicative && !fk_lvl_le(k, lvl, b->result_level)) {
            for (uint32_t j = i; j; --j) fk_pop_local(k, c->fields.items[j - 1u].fv);
            return fk_fail(k, LEAN_REFUSE, "constructor universe");
        }
        uint32_t fv = i_fresh(b, src ? dom_w : dom_m);
        if (fv == UINT32_MAX) {
            for (uint32_t j = i; j; --j) fk_pop_local(k, c->fields.items[j - 1u].fv);
            return false;
        }
        FExpr fve = fk_mk_fvar(k, fv);
        c->fields.items[i] = (IBind){fv, fve, strip_param_hints(k, dom_w)};
        if (src) {
            flvls[i] = raw_fl;
            if (check_large && !fk_lvl_eq(k, lvl, 0)) {
                FExpr end = bd_w;
                uint32_t dp = 0;
                while (fk_node(k, end)->tag == FE_PI) { end = fk_node(k, end)->b; ++dp; }
                bool forced = false;
                for (; fk_node(k, end)->tag == FE_APP; end = fk_node(k, end)->a) {
                    const FastExpr *arg = fk_node(k, fk_node(k, end)->b);
                    if (arg->tag == FE_BVAR && arg->a == dp) forced = true;
                }
                if (!forced) b->large = false;
            }
        }
        FExpr next_w = fk_inst1(k, bd_w, fve);
        FExpr next_m = fk_inst1(k, bd_m, fve);
        if (src && fvar_occurs_in(k, next_w, fv)) {
            if (i < 64) src->field_uses_mask |= UINT64_C(1) << i;
            if (src->field_uses_ext) src->field_uses_ext[i] = 1;
        }
        cur_written = next_w;
        cur_marked = next_m;
    }
    c->result = cur_written;
    if (src && n) {
        src->field_lvls_off = fk_push_levels(k, flvls, n);
        src->field_lvls_count = n;
    }
    uint32_t tf = target_family(b, cur_marked);
    for (uint32_t i = n; i; --i) fk_pop_local(k, c->fields.items[i - 1u].fv);
    if (tf != fam_idx + 1u) return fk_fail(k, LEAN_REFUSE, "constructor result");
    return true;
}

static FExpr apply_indices(FastKernel *k, FExpr fn, FExpr tgt, uint32_t cnt) {
    for (uint32_t i = cnt; i; --i) fn = fk_mk_app(k, fn, i_arg(k, tgt, i - 1u), 1);
    return fn;
}

static FExpr mk_hyp(IndCtx *b, FExprTag op, const IRec *r, FExpr field) {
    FastKernel *k = b->k;
    IFam *f = &b->fams[r->family - 1u];
    FExpr fn = f->motive.fve;
    if (op == FE_LAM) {
        fn = fk_mk_const(k, f->rec_name, b->rec_levels, b->n_rec_levels, 1);
        fn = i_apply(k, i_apply(k, i_apply(k, fn, b->params), b->motives), b->minors);
    }
    fn = apply_indices(k, fn, r->target, f->indices.count);
    FExpr val = fk_mk_app(k, fn, i_apply(k, field, r->inputs), 1);
    return i_abstract(b, op, r->inputs, val);
}

static FExpr mk_minor_type(IndCtx *b, IFam *f, ICtor *c) {
    FastKernel *k = b->k;
    FExpr mot = apply_indices(k, f->motive.fve, c->result, f->indices.count);
    FExpr ty = fk_mk_app(k, mot, i_apply(k, c->prefix, c->fields), 1);
    for (uint32_t i = c->fields.count; i; --i) {
        IRec *r = &c->rec[i - 1u];
        if (r->family) ty = i_arrow(k, mk_hyp(b, FE_PI, r, c->fields.items[i - 1u].fve), ty);
    }
    return i_abstract(b, FE_PI, c->fields, ty);
}

static bool open_front(IndCtx *b) {
    ITel parts[3] = {b->params, b->motives, b->minors};
    uint32_t n = b->params.count + b->motives.count + b->minors.count, at = 0;
    b->front.fvs = i_alloc(b, n, sizeof(uint32_t));
    b->front.types = i_alloc(b, n, sizeof(FExpr));
    b->front.count = n;
    for (unsigned j = 0; b->front.types && j < 3; ++j)
        for (uint32_t i = 0; i < parts[j].count; ++i, ++at) {
            b->front.types[at] = at ? fk_abstract(b->k, parts[j].items[i].type, b->front.fvs, at)
                                    : parts[j].items[i].type;
            b->front.fvs[at] = parts[j].items[i].fv;
            if (!b->front.types[at]) return false;
        }
    return !b->k->status;
}

static FExpr close_front(IndCtx *b, FExprTag op, FExpr body) {
    FastKernel *k = b->k;
    body = fk_abstract(k, body, b->front.fvs, b->front.count);
    for (uint32_t i = b->front.count; body && i; --i)
        body = (op == FE_PI) ? fk_mk_pi(k, b->front.types[i - 1u], body, 1)
                             : fk_mk_lam(k, b->front.types[i - 1u], body, 1);
    return body;
}

static FExpr mk_equation(IndCtx *b, ICtor *c) {
    FastKernel *k = b->k;
    FExpr body = i_apply(k, c->minor.fve, c->fields);
    for (uint32_t i = 0; i < c->fields.count; ++i)
        if (c->rec[i].family) body = fk_mk_app(k, body, mk_hyp(b, FE_LAM, &c->rec[i], c->fields.items[i].fve), 1);
    return close_front(b, FE_LAM, i_abstract(b, FE_LAM, c->fields, body));
}

static FExpr mk_eq_type(IndCtx *b, IFam *f, ICtor *c) {
    FastKernel *k = b->k;
    FExpr head = fk_mk_app(k, apply_indices(k, f->motive.fve, c->result, f->indices.count),
                           i_apply(k, c->prefix, c->fields), 1);
    return close_front(b, FE_PI, i_abstract(b, FE_PI, c->fields, head));
}

static FName elim_name(FastKernel *k) {
    char label[16] = "u";
    for (uint32_t i = 1;; ++i) {
        FName nm = fk_name_cstr(k, label);
        const FName *ps = k->cur_params_count ? &k->fn_pool[k->cur_params_off] : NULL;
        uint32_t j = 0;
        while (j < k->cur_params_count && ps[j] != nm) ++j;
        if (j == k->cur_params_count) return nm;
        snprintf(label, sizeof label, "u_%u", i);
    }
}

static bool same_declared(IndCtx *b) {
    const FastDecl *d = b->fams[0].decl;
    const unsigned shared = LEAN_IMPREDICATIVE | LEAN_LARGE;
    for (uint32_t i = 1; i < b->n_fam; ++i)
        if ((b->fams[i].decl->features ^ d->features) & shared) return false;
    b->impredicative = (d->features & LEAN_IMPREDICATIVE) != 0;
    b->large = (d->features & LEAN_LARGE) != 0;
    b->singleton = (d->features & LEAN_K) != 0;
    return !b->impredicative || fk_lvl_eq(b->k, b->result_level, 0);
}

static bool check_declared_features(IndCtx *b) {
    FastKernel *k = b->k;
    uint32_t total = 0;
    for (uint32_t i = 0; i < b->size; ++i) {
        const IFam *f = &b->fams[i];
        bool added = (i >= b->n_fam);
        unsigned feat = (added ? fk_find_decl(k, f->name) : f->decl)->features;
        if (!(feat & LEAN_K) != !b->singleton) return false;
        if ((feat & LEAN_PROJECTIONS) && (f->count != 1 || f->indices.count || b->impredicative)) return false;
        if (!added && (feat & LEAN_ETA) && (!(feat & LEAN_PROJECTIONS) || b->recursive)) return false;
        total += f->count;
    }
    if (b->singleton && (b->size != 1 || total != 1 || b->fams[0].ctors[0].fields.count ||
                         !fk_lvl_eq(k, b->result_level, 0))) return false;
    if (!b->large) return true;
    if (b->impredicative) return false;
    if (fk_lvl_is_pos(k, b->result_level)) return true;
    return b->size == 1 && (!total || (total == 1 && (b->singleton || (b->fams[0].decl->features & LEAN_ETA))));
}

bool fk_admit_inductive(FastKernel *k, FastDecl *decls, uint32_t n_fam, uint32_t n_ctor, uint32_t n_rec) {
    IndCtx b = {.k = k, .decls = decls, .n_fam = n_fam, .n_ctor = n_ctor, .n_rec = n_rec,
                .n_total = n_fam + n_ctor + n_rec, .result_level = UINT32_MAX};
    bool ok = false;
    FastDecl *d0 = &decls[0];
    fk_begin_decl(k, d0->params_off, d0->params_count);

    if (n_fam > n_rec || d0->members_count != n_fam) { fk_fail(k, LEAN_REFUSE, "mutual block"); goto done; }
    for (uint32_t i = 0; i < b.n_total; ++i) {
        FName nm = decls[i].name;
        if (fk_find_decl(k, nm) || fk_is_quot_name(k, nm) ||
            (decls[i].kind != LD_REC && uses_reserved(&b, decls[i].type))) {
            fk_fail(k, LEAN_REFUSE, "inductive name"); goto done;
        }
        for (uint32_t j = 0; j < i; ++j)
            if (decls[j].name == nm) { fk_fail(k, LEAN_REFUSE, "duplicate block name"); goto done; }
    }

    b.n_levels = d0->params_count;
    b.levels = b.n_levels ? i_alloc(&b, b.n_levels, sizeof(FLevel)) : NULL;
    for (uint32_t i = 0; i < b.n_levels; ++i)
        b.levels[i] = fk_lvl_param(k, k->fn_pool[d0->params_off + i]);
    b.fams = i_alloc(&b, n_rec, sizeof(IFam));
    if (k->status) goto done;

    uint32_t max_params = 0;
    for (FExpr it = d0->type; fk_node(k, it)->tag == FE_PI; it = fk_node(k, it)->b) ++max_params;
    if (max_params < d0->num_params) { fk_fail(k, LEAN_REFUSE, "parameter count"); goto done; }
    b.params = (ITel){d0->num_params ? i_alloc(&b, d0->num_params, sizeof(IBind)) : NULL, d0->num_params};
    b.marks = (ITel){n_rec > n_fam ? i_alloc(&b, n_rec - n_fam, sizeof(IBind)) : NULL, 0};
    if (k->status) goto done;

    /* Check & install each declared family (allowing export permutation of types[]) */
    uint32_t declared_ctors = 0;
    for (uint32_t i = 0; i < n_fam; ++i) {
        FName fname = k->fn_pool[d0->members_off + i];
        FastDecl *fd = find_input(&b, LD_FAMILY, fname);
        if (!fd || fd->params_count != d0->params_count ||
            (fd->params_count && memcmp(&k->fn_pool[fd->params_off], &k->fn_pool[d0->params_off],
                                        (size_t)fd->params_count * sizeof(FName))) ||
            fd->members_count != d0->members_count ||
            memcmp(&k->fn_pool[fd->members_off], &k->fn_pool[d0->members_off],
                   (size_t)fd->members_count * sizeof(FName)) ||
            fd->num_params != d0->num_params || !fk_formation(k, fd->type, NULL, NULL)) {
            fk_fail(k, LEAN_REFUSE, "inductive family"); goto done;
        }
        if (fd->ctors_count > UINT32_MAX - declared_ctors) {
            fk_fail(k, LEAN_REFUSE, "constructor count"); goto done;
        }
        declared_ctors += fd->ctors_count;
        IFam *f = &b.fams[b.size++];
        f->decl = fd;
        f->name = fd->name;
        f->rec_name = fk_name_suffix(k, fd->name, "rec");
        FExpr rest = open_params(&b, fd->type, i == 0);
        if (!rest) { fk_fail(k, LEAN_REFUSE, "family parameters"); goto done; }
        f->prefix = i_apply(k, fk_mk_const(k, fd->name, b.levels, b.n_levels, 1), b.params);
        f->mark = f->prefix;
        if (!read_family(&b, f, rest, fd->indices)) { fk_fail(k, LEAN_REFUSE, "family indices"); goto done; }
        f->count = fd->ctors_count;
        f->ctors = f->count ? i_alloc(&b, f->count, sizeof(ICtor)) : NULL;
        for (uint32_t j = 0; j < f->count; ++j) f->ctors[j].name = k->fn_pool[fd->ctors_off + j];
        fd->level = b.result_level;
    }
    if (declared_ctors != n_ctor) { fk_fail(k, LEAN_REFUSE, "constructor count"); goto done; }

    if (k->version->declares_features) {
        if (!same_declared(&b)) { fk_fail(k, LEAN_REFUSE, "inconsistent declared features"); goto done; }
    } else {
        b.impredicative = fk_lvl_eq(k, b.result_level, 0);
        b.large = fk_lvl_is_pos(k, b.result_level) || (n_fam == 1 && n_ctor <= 1);
    }

    /* Tentatively install families in declared member order so constructors can reference them */
    for (uint32_t i = 0; i < n_fam; ++i)
        if (!fk_install_decl(k, b.fams[i].decl)) goto done;

    /* Check all constructors (including added nested container families!) */
    for (uint32_t i = 0; i < b.size; ++i)
        for (uint32_t j = 0; j < b.fams[i].count; ++j)
            if (!read_constructor(&b, i, &b.fams[i].ctors[j])) goto done;

    /* Nested occurrences add families that count like a mutual block for large elimination! */
    if (b.size > 1 && !k->version->declares_features)
        b.large = fk_lvl_is_pos(k, b.result_level);

    /* Set computed features for 4.36/4.37 (matching lean_inductive.c:835-839) */
    if (!k->version->declares_features) {
        for (uint32_t i = 0; i < n_fam; ++i) {
            FastDecl *fd = &k->decls[k->name_to_decl[b.fams[i].name] - 1u];
            unsigned feat = 0;
            if (b.impredicative) feat |= LEAN_IMPREDICATIVE;
            if (b.large) feat |= LEAN_LARGE;
            if (b.fams[i].count == 1) {
                feat |= LEAN_PROJECTIONS;
                if (!b.recursive && !b.fams[i].indices.count) feat |= LEAN_ETA;
            }
            fd->features = feat;
            b.fams[i].decl->features = feat;
        }
    }

    /* Check recursor count, flags, metadata, types, and equations */
    if (b.size != n_rec) { fk_fail(k, LEAN_REFUSE, "recursor count"); goto done; }
    if (k->version->declares_features && !check_declared_features(&b)) {
        fk_fail(k, LEAN_REFUSE, "declared features"); goto done;
    }
    for (uint32_t i = 0; i < n_fam; ++i) {
        FastDecl *fd = &decls[i];
        if (fd->nested != b.size - n_fam || fd->recursive != b.recursive ||
            (!k->version->declares_features && fd->reflexive != b.reflexive)) {
            fk_fail(k, LEAN_REFUSE, "inductive flags"); goto done;
        }
    }
    uint32_t total_ctors = 0;
    for (uint32_t i = 0; i < b.size; ++i) {
        b.fams[i].claim = find_input(&b, LD_REC, b.fams[i].rec_name);
        if (!b.fams[i].claim || total_ctors > UINT32_MAX - b.fams[i].count) {
            fk_fail(k, LEAN_REFUSE, "recursor name"); goto done;
        }
        total_ctors += b.fams[i].count;
    }
    if (!k->version->declares_features) {
        b.singleton = (b.size == 1 && fk_lvl_eq(k, b.result_level, 0) &&
                       b.fams[0].count == 1 && b.fams[0].ctors[0].fields.count == 0);
        if (b.singleton) k->decls[k->name_to_decl[b.fams[0].name] - 1u].features |= LEAN_K;
    }

    bool computes = b.large || !k->version->declares_features;
    FastDecl *r0 = b.fams[0].claim;
    if (r0->params_count != k->cur_params_count + (b.large ? 1u : 0u)) {
        fk_fail(k, LEAN_REFUSE, "recursor universe count"); goto done;
    }
    for (uint32_t j = 0; j < k->cur_params_count; ++j)
        if (k->fn_pool[k->cur_params_off + j] != k->fn_pool[r0->params_off + j + (b.large ? 1u : 0u)]) {
            fk_fail(k, LEAN_REFUSE, "recursor universe"); goto done;
        }
    if (b.large && k->fn_pool[r0->params_off] != elim_name(k)) {
        fk_fail(k, LEAN_REFUSE, "recursor universe"); goto done;
    }
    FLevel elim = b.large ? fk_lvl_param(k, k->fn_pool[r0->params_off]) : 0;
    b.n_rec_levels = r0->params_count;
    b.rec_levels = b.n_rec_levels ? i_alloc(&b, b.n_rec_levels, sizeof(FLevel)) : NULL;
    for (uint32_t j = 0; j < b.n_rec_levels; ++j)
        b.rec_levels[j] = fk_lvl_param(k, k->fn_pool[r0->params_off + j]);

    b.motives = (ITel){i_alloc(&b, b.size, sizeof(IBind)), b.size};
    b.minors = (ITel){total_ctors ? i_alloc(&b, total_ctors, sizeof(IBind)) : NULL, total_ctors};
    if (k->status) goto done;

    for (uint32_t i = 0; i < b.size; ++i) {
        IFam *f = &b.fams[i];
        FExpr mty = i_abstract(&b, FE_PI, f->indices, i_arrow(k, f->major.type, fk_mk_sort(k, elim, 1)));
        uint32_t fv = i_fresh(&b, mty);
        f->motive = (IBind){fv, fk_mk_fvar(k, fv), mty};
        b.motives.items[i] = f->motive;
    }
    uint32_t mi = 0;
    for (uint32_t i = 0; i < b.size; ++i) {
        IFam *f = &b.fams[i];
        for (uint32_t j = 0; j < f->count; ++j) {
            ICtor *c = &f->ctors[j];
            FExpr mty = mk_minor_type(&b, f, c);
            uint32_t fv = i_fresh(&b, mty);
            c->minor = (IBind){fv, fk_mk_fvar(k, fv), mty};
            b.minors.items[mi++] = c->minor;
        }
    }
    if (!open_front(&b)) goto done;

    /* Install constructors before checking recursors */
    for (uint32_t i = 0; i < n_ctor; ++i)
        if (!fk_install_decl(k, &decls[n_fam + i])) goto done;

    for (uint32_t i = 0; i < b.size; ++i) {
        IFam *f = &b.fams[i];
        FastDecl *r = f->claim;
        if (r->params_count != r0->params_count ||
            (r->params_count && memcmp(&k->fn_pool[r->params_off], &k->fn_pool[r0->params_off],
                                       (size_t)r->params_count * sizeof(FName))) ||
            r->members_count != d0->members_count ||
            memcmp(&k->fn_pool[r->members_off], &k->fn_pool[d0->members_off],
                   (size_t)r->members_count * sizeof(FName)) ||
            r->num_params != b.params.count || r->indices != f->indices.count ||
            r->motives != b.size || r->minors != total_ctors || r->singleton != b.singleton ||
            r->rule_count != (computes ? f->count : 0u)) {
            fk_fail(k, LEAN_REFUSE, "recursor metadata"); goto done;
        }
        FExpr rbody = fk_mk_app(k, i_apply(k, f->motive.fve, f->indices), f->major.fve, 1);
        FExpr rty = fk_mk_pi(k, f->major.type, fk_abstract(k, rbody, &f->major.fv, 1), 1);
        rty = close_front(&b, FE_PI, i_abstract(&b, FE_PI, f->indices, rty));
        if (!rty || !fk_expr_eq(k, rty, r->type)) {
            fk_fail(k, LEAN_REFUSE, "recursor type"); goto done;
        }
        for (uint32_t j = 0; j < r->rule_count; ++j) {
            ICtor *ct = &f->ctors[j];
            FastEquation *eq = &r->rules[j];
            FExpr exp_eq = mk_equation(&b, ct);
            if (eq->constructor != ct->name || eq->fields != ct->fields.count ||
                !exp_eq || !fk_expr_eq(k, eq->value, exp_eq)) {
                fk_fail(k, LEAN_REFUSE, "recursor equation"); goto done;
            }
        }
        r->family = f->name;
        if (!fk_install_decl(k, r)) goto done;
    }

    /* Build expected equation types before resetting ephemeral slab, clone into export slab */
    FExpr **eq_tys = i_alloc(&b, b.size, sizeof(FExpr *));
    for (uint32_t i = 0; eq_tys && i < b.size; ++i) {
        IFam *f = &b.fams[i];
        uint32_t rc = f->claim->rule_count;
        if (rc) {
            eq_tys[i] = i_alloc(&b, rc, sizeof(FExpr));
            for (uint32_t j = 0; eq_tys[i] && j < rc; ++j)
                eq_tys[i][j] = mk_eq_type(&b, f, &f->ctors[j]);
        }
    }
    if (k->status) goto done;

    /* Switch active universe parameters to r0->params (keeping eph alive!) and check well_typed! */
    fk_set_params(k, r0->params_off, r0->params_count);
    for (uint32_t i = 0; i < b.size; ++i) {
        IFam *f = &b.fams[i];
        if (!fk_formation(k, f->claim->type, NULL, NULL)) goto done;
        for (uint32_t j = 0; j < f->claim->rule_count; ++j)
            if (!fk_check(k, f->claim->rules[j].value, eq_tys[i][j], NULL)) goto done;
    }
    ok = (k->status == LEAN_ACCEPT);

done:
    if (!ok && k->status == LEAN_ACCEPT)
        fk_fail(k, LEAN_REFUSE, "inductive declaration");
    i_free_all(&b);
    fk_begin_decl(k, 0, 0);
    return ok && k->status == LEAN_ACCEPT;
}
