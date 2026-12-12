/*
 * mm0_spec_parse.h — Strictly syntactic .mm0 specification reader (C11).
 *
 * Parses MM0 specification files (sort, term, def [abstract & concrete],
 * axiom, theorem, delimiter, prefix, infixl, infixr, notation, coercion,
 * import) into a flat list of public SpDecl AST entries for declarative
 * specification matching inside mm0_paper.tcalc.
 *
 * Zero proof-kernel or alpha-equivalence decisions live here; blank `_`
 * binders become distinct unreferencable names ("_#0", "_#1", ...).
 */
#ifndef MM0_SPEC_PARSE_H
#define MM0_SPEC_PARSE_H

#include <limits.h>
#include <setjmp.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef enum {
    SPD_SORT = 1,
    SPD_TERM,
    SPD_DEF_ABS,
    SPD_DEF,
    SPD_AXIOM,
    SPD_THEOREM
} SpDeclKind;

typedef struct {
    char *name;       /* NULL if blank '_' (assigned distinct _#k on encode) */
    uint32_t blank_id;
    char *sort_name;
    uint32_t sort_id;
    bool bound;
    uint32_t *deps;   /* indices into binder array (0..nbinders-1) */
    uint32_t ndeps;
} SpBinder;

typedef struct {
    char *name;
    uint32_t blank_id;
    char *sort_name;
    uint32_t sort_id;
} SpDummy;

typedef struct {
    bool is_var;
    uint32_t var_idx;   /* 0..nbinders-1 = param, >= nbinders = dummy (idx - nbinders) */
    uint32_t term_id;
    uint32_t *args;     /* indices into SpExprPool */
    uint32_t nargs;
} SpExprNode;

typedef struct {
    SpExprNode *v;
    uint32_t n, cap;
} SpExprPool;

typedef struct {
    SpDeclKind kind;
    char *name;
    uint8_t sort_mods;  /* bit0=pure, bit1=strict, bit2=provable, bit3=free */
    SpBinder *binders;
    uint32_t nbinders;
    SpDummy *dummies;
    uint32_t ndummies;
    char *ret_sort;
    uint32_t *ret_deps; /* indices into binders */
    uint32_t nret_deps;
    uint32_t body;      /* index into expr_pool (for SPD_DEF) */
    uint32_t *hyps;     /* indices into expr_pool (for AXIOM/THEOREM) */
    uint32_t nhyps;
    uint32_t concl;     /* index into expr_pool (for AXIOM/THEOREM) */
} SpDecl;

typedef struct {
    SpDecl *decls;
    uint32_t ndecls, dcap;
    char **term_names;  /* indexed by term_id */
    uint32_t nterms, tcap;
    SpExprPool pool;
} SpDoc;

static void sp_doc_free(SpDoc *D) {
    if (!D) return;
    for (uint32_t i = 0; i < D->ndecls; i++) {
        SpDecl *d = &D->decls[i];
        free(d->name);
        for (uint32_t j = 0; j < d->nbinders; j++) {
            free(d->binders[j].name);
            free(d->binders[j].sort_name);
            free(d->binders[j].deps);
        }
        free(d->binders);
        for (uint32_t j = 0; j < d->ndummies; j++) {
            free(d->dummies[j].name);
            free(d->dummies[j].sort_name);
        }
        free(d->dummies);
        free(d->ret_sort);
        free(d->ret_deps);
        free(d->hyps);
    }
    free(D->decls);
    for (uint32_t i = 0; i < D->nterms; i++) free(D->term_names[i]);
    free(D->term_names);
    for (uint32_t i = 0; i < D->pool.n; i++) free(D->pool.v[i].args);
    free(D->pool.v);
    memset(D, 0, sizeof *D);
}

/* ---- Internal parser state ---- */
enum {
    SP_MOD_PURE = 1, SP_MOD_STRICT = 2, SP_MOD_PROV = 4, SP_MOD_FREE = 8
};
enum { SP_DL_SPACE = 1, SP_DL_LEFT = 2, SP_DL_RIGHT = 4 };
enum { SP_COE_NONE = 0, SP_COE_ONE = 1, SP_COE_TRANS = 2, SP_COE_PROV = 3 };
#define SP_MAX_SORTS 128u
#define SP_PROV_SLOT 128u
#define SP_APP_PREC  1024u

typedef struct { uint8_t tag; uint32_t term_id; uint8_t trans; } SpCoeEnt;
typedef struct { char *name; uint8_t mods; } SpSortInfo;
typedef struct {
    char *name;
    uint32_t nargs;
    uint32_t *arg_sorts;
    bool *arg_bound;
    bool *arg_has_deps;
    uint32_t ret_sort;
    bool ret_has_deps;
} SpTermSig;

typedef struct {
    bool is_var;
    uint32_t tok_id;
    uint32_t var_idx;
    uint16_t prec;
} SpNotLit;

typedef struct {
    bool active;
    uint32_t term_id;
    uint32_t nargs;
    SpNotLit *lits;
    uint32_t nlits;
} SpPfxNot;

typedef struct {
    bool active;
    uint32_t term_id;
    bool rassoc;
} SpIfxNot;

typedef struct {
    char *text;
    size_t len;
    bool prec_set;
    uint16_t prec;
    SpPfxNot pfx;
    SpIfxNot ifx;
} SpTokEnt;

typedef struct {
    char *name;      /* NULL if blank */
    uint32_t var_id; /* 0..nbinders-1 or nbinders+d */
    uint32_t sort_id;
    bool is_bound;
    bool is_dummy;
} SpVarBind;

typedef struct { uint16_t prec; bool rassoc; } SpPrecAssoc;

typedef struct {
    SpDoc *doc;
    jmp_buf fail_jb;
    char *err;
    size_t esz;
    const uint8_t *cur, *end;
    int depth;
    uint32_t blank_seq;

    SpSortInfo sorts[SP_MAX_SORTS];
    uint32_t nsorts;
    uint8_t coe_uf[SP_MAX_SORTS];
    SpCoeEnt coes[SP_MAX_SORTS][SP_MAX_SORTS + 1u];

    SpTermSig *terms;
    uint32_t nterms, tcap;

    char **thm_names;
    uint32_t nthms, thcap;

    uint8_t delims[256];
    SpTokEnt *toks;
    uint32_t ntoks, tkcap;
    uint32_t tok_lparen, tok_rparen;

    SpPrecAssoc *passoc;
    uint32_t npassoc, pacap;

    /* Active variable scope for current declaration/notation */
    SpVarBind *vars;
    uint32_t nvars, vcap;

    /* Visited / in-progress import paths */
    char **imp_done; uint32_t nimp_done;
    char **imp_active; uint32_t nimp_active;
    /* Heap buffers to free cleanly on longjmp */
    uint8_t **file_bufs; uint32_t nfile_bufs;
    SpDecl cur_decl;
    bool has_cur_decl;
} SpParser;

static void sp_fail(SpParser *P, const char *msg) {
    if (P->err && P->esz && !P->err[0]) snprintf(P->err, P->esz, "%s", msg);
    longjmp(P->fail_jb, 1);
}

static void *sp_alloc(SpParser *P, size_t n) {
    void *p = calloc(n ? n : 1u, 1u);
    if (!p) sp_fail(P, "out of memory in .mm0 parser");
    return p;
}
static void *sp_realloc(SpParser *P, void *p, size_t n) {
    void *q = realloc(p, n ? n : 1u);
    if (!q) sp_fail(P, "out of memory in .mm0 parser");
    return q;
}
static char *sp_ndup(SpParser *P, const char *s, size_t n) {
    char *r = (char *)sp_alloc(P, n + 1u);
    if (n) memcpy(r, s, n);
    r[n] = '\0';
    return r;
}

static inline bool sp_ws_c(uint8_t c) { return c == ' ' || c == '\n'; }
static inline bool sp_id0(uint8_t c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
}
static inline bool sp_id1(uint8_t c) { return sp_id0(c) || (c >= '0' && c <= '9'); }

static uint32_t sp_pool_var(SpParser *P, uint32_t vidx) {
    SpExprPool *E = &P->doc->pool;
    if (E->n == E->cap) {
        E->cap = E->cap ? E->cap * 2u : 256u;
        E->v = (SpExprNode *)sp_realloc(P, E->v, E->cap * sizeof(SpExprNode));
    }
    uint32_t id = E->n++;
    E->v[id] = (SpExprNode){.is_var = true, .var_idx = vidx, .term_id = 0, .args = NULL, .nargs = 0};
    return id;
}

static uint32_t sp_pool_app(SpParser *P, uint32_t tid, const uint32_t *args, uint32_t nargs) {
    SpExprPool *E = &P->doc->pool;
    if (E->n == E->cap) {
        E->cap = E->cap ? E->cap * 2u : 256u;
        E->v = (SpExprNode *)sp_realloc(P, E->v, E->cap * sizeof(SpExprNode));
    }
    uint32_t *cp = NULL;
    if (nargs) {
        cp = (uint32_t *)sp_alloc(P, nargs * sizeof(uint32_t));
        memcpy(cp, args, nargs * sizeof(uint32_t));
    }
    uint32_t id = E->n++;
    E->v[id] = (SpExprNode){.is_var = false, .var_idx = 0, .term_id = tid, .args = cp, .nargs = nargs};
    return id;
}

static void sp_skip_ws(SpParser *P) {
    while (P->cur < P->end) {
        if (P->cur + 1 < P->end && P->cur[0] == '-' && P->cur[1] == '-') {
            P->cur += 2;
            while (P->cur < P->end && *P->cur != '\n') P->cur++;
        } else if (sp_ws_c(*P->cur)) {
            P->cur++;
        } else break;
    }
}

static bool sp_eat_ch(SpParser *P, uint8_t c) {
    if (P->cur < P->end && *P->cur == c) { P->cur++; sp_skip_ws(P); return true; }
    return false;
}

static bool sp_eat_kw(SpParser *P, const char *kw) {
    size_t l = strlen(kw);
    if ((size_t)(P->end - P->cur) >= l && memcmp(P->cur, kw, l) == 0 &&
        (P->cur + l == P->end || !sp_id1(P->cur[l]))) {
        P->cur += l;
        sp_skip_ws(P);
        return true;
    }
    return false;
}

static bool sp_read_ident_raw(SpParser *P, const char **ptr, size_t *len, bool *is_blank) {
    if (P->cur >= P->end || !sp_id0(*P->cur)) return false;
    const uint8_t *st = P->cur++;
    while (P->cur < P->end && sp_id1(*P->cur)) P->cur++;
    *ptr = (const char *)st;
    *len = (size_t)(P->cur - st);
    *is_blank = (*len == 1u && st[0] == '_');
    sp_skip_ws(P);
    return true;
}

static void sp_req_ident(SpParser *P, const char **ptr, size_t *len) {
    bool blank = false;
    if (!sp_read_ident_raw(P, ptr, len, &blank) || blank)
        sp_fail(P, "expected non-blank identifier in .mm0");
}

static int sp_find_sort(const SpParser *P, const char *s, size_t n) {
    for (uint32_t i = 0; i < P->nsorts; i++)
        if (strlen(P->sorts[i].name) == n && memcmp(P->sorts[i].name, s, n) == 0) return (int)i;
    return -1;
}

static int sp_find_term(const SpParser *P, const char *s, size_t n) {
    for (uint32_t i = 0; i < P->nterms; i++)
        if (strlen(P->terms[i].name) == n && memcmp(P->terms[i].name, s, n) == 0) return (int)i;
    return -1;
}

static int sp_find_thm(const SpParser *P, const char *s, size_t n) {
    for (uint32_t i = 0; i < P->nthms; i++)
        if (strlen(P->thm_names[i]) == n && memcmp(P->thm_names[i], s, n) == 0) return (int)i;
    return -1;
}

static int sp_find_var(const SpParser *P, const char *s, size_t n) {
    for (uint32_t i = 0; i < P->nvars; i++)
        if (P->vars[i].name && strlen(P->vars[i].name) == n && memcmp(P->vars[i].name, s, n) == 0)
            return (int)i;
    return -1;
}

static void sp_clear_vars(SpParser *P) {
    for (uint32_t i = 0; i < P->nvars; i++) free(P->vars[i].name);
    P->nvars = 0;
}

static void sp_push_var(SpParser *P, const char *nm, size_t nmlen, bool blank,
                        uint32_t var_id, uint32_t sort_id, bool is_bound, bool is_dummy) {
    if (!blank && sp_find_var(P, nm, nmlen) >= 0) sp_fail(P, "duplicate variable in .mm0 binder");
    if (P->nvars == P->vcap) {
        P->vcap = P->vcap ? P->vcap * 2u : 32u;
        P->vars = (SpVarBind *)sp_realloc(P, P->vars, P->vcap * sizeof(SpVarBind));
    }
    P->vars[P->nvars++] = (SpVarBind){
        .name = blank ? NULL : sp_ndup(P, nm, nmlen),
        .var_id = var_id, .sort_id = sort_id, .is_bound = is_bound, .is_dummy = is_dummy
    };
}

static uint32_t sp_intern_tok(SpParser *P, const char *s, size_t n, bool create) {
    for (uint32_t i = 1; i < P->ntoks; i++)
        if (P->toks[i].len == n && memcmp(P->toks[i].text, s, n) == 0) return i;
    if (!create) return 0u;
    if (P->ntoks == P->tkcap) {
        P->tkcap = P->tkcap ? P->tkcap * 2u : 128u;
        P->toks = (SpTokEnt *)sp_realloc(P, P->toks, P->tkcap * sizeof(SpTokEnt));
    }
    uint32_t id = P->ntoks++;
    memset(&P->toks[id], 0, sizeof(SpTokEnt));
    P->toks[id].text = sp_ndup(P, s, n);
    P->toks[id].len = n;
    return id;
}

static uint16_t sp_parse_prec(SpParser *P) {
    if (sp_eat_kw(P, "max")) return 0xFFFFu;
    if (P->cur >= P->end || *P->cur < '0' || *P->cur > '9')
        sp_fail(P, "expected precedence integer or 'max'");
    if (*P->cur == '0') {
        P->cur++;
        if (P->cur < P->end && ((*P->cur >= '0' && *P->cur <= '9') || sp_id1(*P->cur)))
            sp_fail(P, "leading zero in precedence");
        sp_skip_ws(P);
        return 0u;
    }
    uint32_t v = 0;
    while (P->cur < P->end && *P->cur >= '0' && *P->cur <= '9') {
        v = v * 10u + (uint32_t)(*P->cur - '0');
        if (v >= 0xFFFFu) sp_fail(P, "precedence out of range");
        P->cur++;
    }
    if (P->cur < P->end && sp_id1(*P->cur)) sp_fail(P, "invalid integer literal");
    sp_skip_ws(P);
    return (uint16_t)v;
}

static void sp_set_tok_prec(SpParser *P, uint32_t tid, uint16_t pr) {
    if (P->toks[tid].prec_set) {
        if (P->toks[tid].prec != pr) sp_fail(P, "conflicting token precedence");
    } else {
        P->toks[tid].prec_set = true;
        P->toks[tid].prec = pr;
    }
}

static void sp_add_prec_assoc(SpParser *P, uint16_t pr, bool rassoc) {
    for (uint32_t i = 0; i < P->npassoc; i++) {
        if (P->passoc[i].prec == pr) {
            if (P->passoc[i].rassoc != rassoc) sp_fail(P, "conflicting associativity at prec");
            return;
        }
    }
    if (P->npassoc == P->pacap) {
        P->pacap = P->pacap ? P->pacap * 2u : 64u;
        P->passoc = (SpPrecAssoc *)sp_realloc(P, P->passoc, P->pacap * sizeof(SpPrecAssoc));
    }
    P->passoc[P->npassoc++] = (SpPrecAssoc){pr, rassoc};
}

static uint32_t sp_parse_const_tok(SpParser *P) {
    if (P->cur >= P->end || *P->cur != '$') sp_fail(P, "expected '$'");
    P->cur++;
    while (P->cur < P->end && sp_ws_c(*P->cur)) P->cur++;
    const uint8_t *st = P->cur;
    if (P->cur >= P->end || *P->cur == '$') sp_fail(P, "empty notation token");
    while (P->cur < P->end && !sp_ws_c(*P->cur) && *P->cur != '$') P->cur++;
    size_t len = (size_t)(P->cur - st);
    while (P->cur < P->end && sp_ws_c(*P->cur)) P->cur++;
    if (!sp_eat_ch(P, '$')) sp_fail(P, "expected closing '$' on notation token");
    uint32_t tid = sp_intern_tok(P, (const char *)st, len, true);
    if (tid == P->tok_lparen || tid == P->tok_rparen)
        sp_fail(P, "parentheses cannot be declared as notation tokens");
    return tid;
}

static void sp_math_tok(SpParser *P, const char **ptr, size_t *len) {
    if (P->cur >= P->end || *P->cur == '$') sp_fail(P, "unexpected end of math string");
    const uint8_t *st = P->cur;
    do {
        uint8_t c = *P->cur++;
        if (P->delims[c] & SP_DL_LEFT) break;
    } while (P->cur < P->end && !(P->delims[*P->cur] & SP_DL_RIGHT));
    *ptr = (const char *)st;
    *len = (size_t)(P->cur - st);
    while (P->cur < P->end && sp_ws_c(*P->cur)) P->cur++;
}

typedef struct { uint32_t expr; uint32_t sort; } SpES;

static uint32_t sp_apply_coe(SpParser *P, SpES es, uint32_t tgt) {
    if (es.sort == tgt) return es.expr;
    if (es.sort >= SP_MAX_SORTS || tgt > SP_MAX_SORTS) sp_fail(P, "sort index out of range");
    SpCoeEnt c = P->coes[es.sort][tgt];
    if (c.tag == SP_COE_ONE) {
        uint32_t a[1] = {es.expr};
        return sp_pool_app(P, c.term_id, a, 1u);
    }
    if (c.tag == SP_COE_TRANS) {
        uint32_t mid = sp_apply_coe(P, es, c.trans);
        return sp_apply_coe(P, (SpES){mid, c.trans}, tgt);
    }
    if (c.tag == SP_COE_PROV) return es.expr;
    sp_fail(P, "sort mismatch / missing coercion in .mm0");
    return 0u;
}

static SpES sp_parse_expr(SpParser *P, uint16_t prec);

static SpES sp_parse_prefix(SpParser *P, uint16_t prec) {
    const char *ts = NULL; size_t tl = 0;
    sp_math_tok(P, &ts, &tl);
    uint32_t tk = sp_intern_tok(P, ts, tl, false);
    if (tk == P->tok_lparen) {
        SpES e = sp_parse_expr(P, 0u);
        const char *cs = NULL; size_t cl = 0;
        sp_math_tok(P, &cs, &cl);
        if (sp_intern_tok(P, cs, cl, false) != P->tok_rparen) sp_fail(P, "expected ')' in math string");
        return e;
    }
    if (tk && P->toks[tk].pfx.active) {
        if (P->toks[tk].prec < prec) sp_fail(P, "prefix precedence violation");
        SpPfxNot pfx = P->toks[tk].pfx;
        uint32_t tid = pfx.term_id;
        uint32_t nargs = pfx.nargs;
        uint32_t *args = nargs ? (uint32_t *)sp_alloc(P, nargs * sizeof(uint32_t)) : NULL;
        for (uint32_t i = 0; i < pfx.nlits; i++) {
            SpNotLit lit = pfx.lits[i];
            if (!lit.is_var) {
                const char *ls = NULL; size_t ll = 0;
                sp_math_tok(P, &ls, &ll);
                if (sp_intern_tok(P, ls, ll, false) != lit.tok_id) {
                    free(args);
                    sp_fail(P, "expected literal token in notation");
                }
            } else {
                SpES sub = sp_parse_expr(P, lit.prec);
                args[lit.var_idx] = sp_apply_coe(P, sub, P->terms[tid].arg_sorts[lit.var_idx]);
            }
        }
        uint32_t e = sp_pool_app(P, tid, args, nargs);
        free(args);
        return (SpES){e, P->terms[tid].ret_sort};
    }
    int vi = sp_find_var(P, ts, tl);
    if (vi >= 0) return (SpES){sp_pool_var(P, P->vars[vi].var_id), P->vars[vi].sort_id};
    int ti = sp_find_term(P, ts, tl);
    if (ti < 0) sp_fail(P, "unknown token/var/term in .mm0 math string");
    uint32_t nargs = P->terms[ti].nargs;
    if (nargs == 0u) return (SpES){sp_pool_app(P, (uint32_t)ti, NULL, 0u), P->terms[ti].ret_sort};
    if (prec > SP_APP_PREC) sp_fail(P, "application precedence violation");
    uint32_t *args = (uint32_t *)sp_alloc(P, nargs * sizeof(uint32_t));
    for (uint32_t i = 0; i < nargs; i++) {
        SpES sub = sp_parse_expr(P, 0xFFFFu);
        args[i] = sp_apply_coe(P, sub, P->terms[ti].arg_sorts[i]);
    }
    uint32_t e = sp_pool_app(P, (uint32_t)ti, args, nargs);
    free(args);
    return (SpES){e, P->terms[ti].ret_sort};
}

static SpES sp_parse_lhs(SpParser *P, uint16_t prec, SpES lhs) {
    while (P->cur < P->end && *P->cur != '$') {
        const uint8_t *save = P->cur;
        const char *ts = NULL; size_t tl = 0;
        sp_math_tok(P, &ts, &tl);
        uint32_t tk = sp_intern_tok(P, ts, tl, false);
        if (!tk || !P->toks[tk].ifx.active || P->toks[tk].prec < prec) {
            P->cur = save; break;
        }
        uint16_t p1 = P->toks[tk].prec;
        SpIfxNot ifx = P->toks[tk].ifx;
        uint16_t p2 = ifx.rassoc ? p1 : (uint16_t)(p1 + 1u);
        SpES rhs = sp_parse_prefix(P, p2);
        while (P->cur < P->end && *P->cur != '$') {
            const uint8_t *s2 = P->cur;
            const char *t2s = NULL; size_t t2l = 0;
            sp_math_tok(P, &t2s, &t2l);
            P->cur = s2;
            uint32_t tk2 = sp_intern_tok(P, t2s, t2l, false);
            if (!tk2 || !P->toks[tk2].ifx.active || P->toks[tk2].prec < p2) break;
            rhs = sp_parse_lhs(P, P->toks[tk2].prec, rhs);
        }
        uint32_t a[2];
        a[0] = sp_apply_coe(P, lhs, P->terms[ifx.term_id].arg_sorts[0]);
        a[1] = sp_apply_coe(P, rhs, P->terms[ifx.term_id].arg_sorts[1]);
        lhs = (SpES){sp_pool_app(P, ifx.term_id, a, 2u), P->terms[ifx.term_id].ret_sort};
    }
    return lhs;
}

static SpES sp_parse_expr(SpParser *P, uint16_t prec) {
    if (++P->depth > 4096) sp_fail(P, "expression depth exceeded in .mm0");
    SpES r = sp_parse_lhs(P, prec, sp_parse_prefix(P, prec));
    P->depth--;
    return r;
}

static uint32_t sp_parse_math_formula(SpParser *P, uint32_t tgt_sort) {
    if (P->cur >= P->end || *P->cur != '$') sp_fail(P, "expected '$'");
    P->cur++;
    while (P->cur < P->end && sp_ws_c(*P->cur)) P->cur++;
    SpES es = sp_parse_expr(P, 0u);
    if (!sp_eat_ch(P, '$')) sp_fail(P, "expected closing '$'");
    return sp_apply_coe(P, es, tgt_sort);
}

static void sp_parse_decl_sig(SpParser *P, SpDecl *D, bool allow_dummies, bool is_thm, bool is_notation) {
    sp_clear_vars(P);
    uint32_t bcap = 0, dcap = 0, hcap = 0;
    while (!sp_eat_ch(P, ':')) {
        bool curly = sp_eat_ch(P, '{');
        if (!curly && !sp_eat_ch(P, '(')) sp_fail(P, "expected binder '(' or '{'");
        uint8_t close = curly ? '}' : ')';
        const uint8_t *save = P->cur;
        while (!sp_eat_ch(P, ':')) {
            (void)sp_eat_ch(P, '.');
            const char *ns = NULL; size_t nl = 0; bool bl = false;
            if (!sp_read_ident_raw(P, &ns, &nl, &bl)) sp_fail(P, "expected binder var");
        }
        bool is_hyp = (P->cur < P->end && *P->cur == '$');
        P->cur = save;

        if (is_hyp) {
            if (!is_thm || curly) sp_fail(P, "hypotheses only in '(h: $ ... $)' of axiom/theorem");
            uint32_t hcount = 0;
            while (!sp_eat_ch(P, ':')) {
                const char *hs = NULL; size_t hl = 0; bool bl = false;
                if (!sp_read_ident_raw(P, &hs, &hl, &bl)) sp_fail(P, "expected hyp name");
                hcount++;
            }
            if (hcount == 0u) sp_fail(P, "empty hypothesis group");
            uint32_t e = sp_parse_math_formula(P, SP_PROV_SLOT);
            if (!sp_eat_ch(P, ')')) sp_fail(P, "expected ')' after hypothesis");
            for (uint32_t k = 0; k < hcount; k++) {
                if (D->nhyps == hcap) {
                    hcap = hcap ? hcap * 2u : 8u;
                    D->hyps = (uint32_t *)sp_realloc(P, D->hyps, hcap * sizeof(uint32_t));
                }
                D->hyps[D->nhyps++] = e;
            }
            continue;
        }
        if (D->nhyps > 0u) sp_fail(P, "variable binder after hypothesis");

        uint32_t bstart = D->nbinders, dstart = D->ndummies;
        uint32_t ngrp = 0;
        while (!sp_eat_ch(P, ':')) {
            bool is_dum = sp_eat_ch(P, '.');
            const char *vs = NULL; size_t vl = 0; bool bl = false;
            if (!sp_read_ident_raw(P, &vs, &vl, &bl)) sp_fail(P, "expected binder variable name");
            if (is_dum) {
                if (!allow_dummies) sp_fail(P, "dummy binder only allowed in def");
                if (D->ndummies == dcap) {
                    dcap = dcap ? dcap * 2u : 8u;
                    D->dummies = (SpDummy *)sp_realloc(P, D->dummies, dcap * sizeof(SpDummy));
                }
                D->dummies[D->ndummies++] = (SpDummy){
                    .name = bl ? NULL : sp_ndup(P, vs, vl),
                    .blank_id = bl ? P->blank_seq++ : 0u,
                    .sort_name = NULL, .sort_id = 0u
                };
            } else {
                if (D->nbinders == bcap) {
                    bcap = bcap ? bcap * 2u : 8u;
                    D->binders = (SpBinder *)sp_realloc(P, D->binders, bcap * sizeof(SpBinder));
                }
                D->binders[D->nbinders++] = (SpBinder){
                    .name = bl ? NULL : sp_ndup(P, vs, vl),
                    .blank_id = bl ? P->blank_seq++ : 0u,
                    .sort_name = NULL, .sort_id = 0u,
                    .bound = curly, .deps = NULL, .ndeps = 0u
                };
            }
            ngrp++;
        }
        if (ngrp == 0u) sp_fail(P, "empty binder group");

        const char *ss = NULL; size_t sl = 0;
        sp_req_ident(P, &ss, &sl);
        int sid = sp_find_sort(P, ss, sl);
        if (sid < 0) sp_fail(P, "unknown sort in binder");
        if (curly && (P->sorts[sid].mods & SP_MOD_STRICT))
            sp_fail(P, "strict sort cannot be bound binder");

        uint32_t *deps = NULL, ndeps = 0u, dpcap = 0u;
        if (!sp_eat_ch(P, close)) {
            if (curly || dstart < D->ndummies)
                sp_fail(P, "bound/dummy variable cannot have dependencies");
            do {
                const char *ds = NULL; size_t dl = 0;
                sp_req_ident(P, &ds, &dl);
                int vi = sp_find_var(P, ds, dl);
                if (vi < 0 || !P->vars[vi].is_bound || P->vars[vi].is_dummy)
                    sp_fail(P, "dependency must be prior bound variable");
                if (ndeps == dpcap) {
                    dpcap = dpcap ? dpcap * 2u : 8u;
                    deps = (uint32_t *)sp_realloc(P, deps, dpcap * sizeof(uint32_t));
                }
                deps[ndeps++] = P->vars[vi].var_id;
            } while (!sp_eat_ch(P, close));
        }
        for (uint32_t i = bstart; i < D->nbinders; i++) {
            D->binders[i].sort_name = sp_ndup(P, ss, sl);
            D->binders[i].sort_id = (uint32_t)sid;
            if (ndeps) {
                D->binders[i].deps = (uint32_t *)sp_alloc(P, ndeps * sizeof(uint32_t));
                memcpy(D->binders[i].deps, deps, ndeps * sizeof(uint32_t));
                D->binders[i].ndeps = ndeps;
            }
            sp_push_var(P, D->binders[i].name, D->binders[i].name ? strlen(D->binders[i].name) : 0u,
                        D->binders[i].name == NULL, i, (uint32_t)sid, curly, false);
        }
        free(deps);
        for (uint32_t j = dstart; j < D->ndummies; j++) {
            if (P->sorts[sid].mods & (SP_MOD_STRICT | SP_MOD_FREE))
                sp_fail(P, "dummy sort cannot be strict or free");
            D->dummies[j].sort_name = sp_ndup(P, ss, sl);
            D->dummies[j].sort_id = (uint32_t)sid;
        }
    }

    /* Arrow-type tail after ':' */
    for (;;) {
        if (P->cur < P->end && *P->cur == '$') {
            if (!is_thm) sp_fail(P, "math hypothesis/conclusion only in axiom/theorem");
            uint32_t e = sp_parse_math_formula(P, SP_PROV_SLOT);
            if (sp_eat_ch(P, '>')) {
                if (D->nhyps == hcap) {
                    hcap = hcap ? hcap * 2u : 8u;
                    D->hyps = (uint32_t *)sp_realloc(P, D->hyps, hcap * sizeof(uint32_t));
                }
                D->hyps[D->nhyps++] = e;
            } else {
                D->concl = e;
                break;
            }
        } else {
            if (D->nhyps > 0u) sp_fail(P, "sort argument after hypothesis");
            const char *ss = NULL; size_t sl = 0;
            sp_req_ident(P, &ss, &sl);
            int sid = sp_find_sort(P, ss, sl);
            if (sid < 0) sp_fail(P, "unknown sort in arrow type");
            uint32_t *deps = NULL, ndeps = 0u, dpcap = 0u;
            while (P->cur < P->end && sp_id0(*P->cur)) {
                const char *ds = NULL; size_t dl = 0;
                sp_req_ident(P, &ds, &dl);
                int vi = sp_find_var(P, ds, dl);
                if (vi < 0 || !P->vars[vi].is_bound || P->vars[vi].is_dummy)
                    sp_fail(P, "arrow dep must be prior bound variable");
                if (ndeps == dpcap) {
                    dpcap = dpcap ? dpcap * 2u : 8u;
                    deps = (uint32_t *)sp_realloc(P, deps, dpcap * sizeof(uint32_t));
                }
                deps[ndeps++] = P->vars[vi].var_id;
            }
            if (sp_eat_ch(P, '>')) {
                if (D->nbinders == bcap) {
                    bcap = bcap ? bcap * 2u : 8u;
                    D->binders = (SpBinder *)sp_realloc(P, D->binders, bcap * sizeof(SpBinder));
                }
                uint32_t idx = D->nbinders++;
                D->binders[idx] = (SpBinder){
                    .name = NULL, .blank_id = P->blank_seq++,
                    .sort_name = sp_ndup(P, ss, sl), .sort_id = (uint32_t)sid,
                    .bound = false, .deps = deps, .ndeps = ndeps
                };
                sp_push_var(P, NULL, 0u, true, idx, (uint32_t)sid, false, false);
            } else {
                if (is_thm) { free(deps); sp_fail(P, "theorem must end in math statement"); }
                if (!is_notation && (P->sorts[sid].mods & SP_MOD_PURE)) {
                    free(deps); sp_fail(P, "pure sort cannot be term/def return sort");
                }
                D->ret_sort = sp_ndup(P, ss, sl);
                D->ret_deps = deps;
                D->nret_deps = ndeps;
                break;
            }
        }
    }

    /* Register dummy variables in scope AFTER arrow params so var_id = nbinders + j */
    for (uint32_t j = 0; j < D->ndummies; j++) {
        sp_push_var(P, D->dummies[j].name, D->dummies[j].name ? strlen(D->dummies[j].name) : 0u,
                    D->dummies[j].name == NULL, D->nbinders + j, D->dummies[j].sort_id, true, true);
    }
}

static void sp_register_term(SpParser *P, const SpDecl *D, uint32_t ret_sid) {
    if (P->nterms == P->tcap) {
        P->tcap = P->tcap ? P->tcap * 2u : 128u;
        P->terms = (SpTermSig *)sp_realloc(P, P->terms, P->tcap * sizeof(SpTermSig));
    }
    if (P->doc->nterms == P->doc->tcap) {
        P->doc->tcap = P->doc->tcap ? P->doc->tcap * 2u : 128u;
        P->doc->term_names = (char **)sp_realloc(P, P->doc->term_names, P->doc->tcap * sizeof(char *));
    }
    uint32_t tid = P->nterms++;
    SpTermSig *T = &P->terms[tid];
    memset(T, 0, sizeof *T);
    T->name = sp_ndup(P, D->name, strlen(D->name));
    T->nargs = D->nbinders;
    if (D->nbinders) {
        T->arg_sorts = (uint32_t *)sp_alloc(P, D->nbinders * sizeof(uint32_t));
        T->arg_bound = (bool *)sp_alloc(P, D->nbinders * sizeof(bool));
        T->arg_has_deps = (bool *)sp_alloc(P, D->nbinders * sizeof(bool));
        for (uint32_t i = 0; i < D->nbinders; i++) {
            T->arg_sorts[i] = D->binders[i].sort_id;
            T->arg_bound[i] = D->binders[i].bound;
            T->arg_has_deps[i] = D->binders[i].ndeps > 0u;
        }
    }
    T->ret_sort = ret_sid;
    T->ret_has_deps = D->nret_deps > 0u;
    P->doc->term_names[P->doc->nterms++] = sp_ndup(P, D->name, strlen(D->name));
}

static void sp_push_decl(SpParser *P, SpDecl D) {
    if (P->doc->ndecls == P->doc->dcap) {
        P->doc->dcap = P->doc->dcap ? P->doc->dcap * 2u : 128u;
        P->doc->decls = (SpDecl *)sp_realloc(P, P->doc->decls, P->doc->dcap * sizeof(SpDecl));
    }
    P->doc->decls[P->doc->ndecls++] = D;
}

static void sp_free_decl_tmp(SpDecl *d) {
    free(d->name);
    for (uint32_t j = 0; j < d->nbinders; j++) {
        free(d->binders[j].name); free(d->binders[j].sort_name); free(d->binders[j].deps);
    }
    free(d->binders);
    for (uint32_t j = 0; j < d->ndummies; j++) {
        free(d->dummies[j].name); free(d->dummies[j].sort_name);
    }
    free(d->dummies);
    free(d->ret_sort); free(d->ret_deps); free(d->hyps);
    memset(d, 0, sizeof *d);
}

static void sp_validate_bytes(SpParser *P, const uint8_t *buf, size_t len) {
    bool in_comment = false, in_math = false;
    for (size_t i = 0; i < len; i++) {
        uint8_t c = buf[i];
        if (in_comment) {
            if (c == 0u || c == '\r') sp_fail(P, "invalid char in .mm0 comment");
            if (c == '\n') in_comment = false;
        } else {
            if (!(c == '\n' || (c >= 32u && c <= 126u)))
                sp_fail(P, "invalid non-ASCII or control char in .mm0");
            if (c == '$') in_math = !in_math;
            else if (!in_math && c == '-' && i + 1u < len && buf[i + 1u] == '-') {
                in_comment = true; i++;
            }
        }
    }
    if (in_math) sp_fail(P, "unterminated '$' math string in .mm0");
}

static void sp_parse_buffer(SpParser *P, const uint8_t *buf, size_t len, const char *base_path);

static void sp_parse_import(SpParser *P, const char *base_path) {
    if (P->cur >= P->end || *P->cur != '"') sp_fail(P, "expected quoted path in import");
    P->cur++;
    const uint8_t *st = P->cur;
    while (P->cur < P->end && *P->cur != '"') {
        if (*P->cur == '\n' || *P->cur == '\\') sp_fail(P, "unsupported char in import path");
        P->cur++;
    }
    if (P->cur >= P->end) sp_fail(P, "unterminated import string");
    size_t rlen = (size_t)(P->cur - st);
    P->cur++;
    sp_skip_ws(P);
    if (!sp_eat_ch(P, ';')) sp_fail(P, "expected ';' after import");
    if (!base_path) sp_fail(P, "import requires base file path");

    const char *sl = strrchr(base_path, '/');
    size_t dlen = sl ? (size_t)(sl - base_path + 1) : 0u;
    char *joined = (char *)sp_alloc(P, dlen + rlen + 1u);
    if (dlen) memcpy(joined, base_path, dlen);
    memcpy(joined + dlen, st, rlen);
    joined[dlen + rlen] = '\0';

    char *canon = realpath(joined, NULL);
    free(joined);
    if (!canon) sp_fail(P, "cannot resolve imported .mm0 file");

    for (uint32_t i = 0; i < P->nimp_active; i++)
        if (strcmp(P->imp_active[i], canon) == 0) { free(canon); sp_fail(P, "cyclic .mm0 import"); }
    for (uint32_t i = 0; i < P->nimp_done; i++)
        if (strcmp(P->imp_done[i], canon) == 0) { free(canon); return; }

    FILE *f = fopen(canon, "rb");
    if (!f) { free(canon); sp_fail(P, "cannot open imported .mm0 file"); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    rewind(f);
    if (sz < 0) { fclose(f); free(canon); sp_fail(P, "ftell failed on import"); }
    uint8_t *ibuf = (uint8_t *)sp_alloc(P, (size_t)sz + 1u);
    size_t got = sz > 0 ? fread(ibuf, 1u, (size_t)sz, f) : 0u;
    fclose(f);
    if (got != (size_t)sz) { free(ibuf); free(canon); sp_fail(P, "read failed on import"); }

    P->file_bufs = (uint8_t **)sp_realloc(P, P->file_bufs, (P->nfile_bufs + 1u) * sizeof(uint8_t *));
    P->file_bufs[P->nfile_bufs++] = ibuf;
    P->imp_active = (char **)sp_realloc(P, P->imp_active, (P->nimp_active + 1u) * sizeof(char *));
    P->imp_active[P->nimp_active++] = canon;

    const uint8_t *sc = P->cur, *se = P->end;
    sp_parse_buffer(P, ibuf, (size_t)sz, canon);
    P->cur = sc; P->end = se;

    P->nimp_active--;
    P->imp_done = (char **)sp_realloc(P, P->imp_done, (P->nimp_done + 1u) * sizeof(char *));
    P->imp_done[P->nimp_done++] = canon;
}

static void sp_parse_buffer(SpParser *P, const uint8_t *buf, size_t len, const char *base_path) {
    sp_validate_bytes(P, buf, len);
    P->cur = buf; P->end = buf + len;
    sp_skip_ws(P);
    while (P->cur < P->end) {
        uint8_t mods = 0;
        for (;;) {
            uint8_t m = 0;
            if (sp_eat_kw(P, "pure")) m = SP_MOD_PURE;
            else if (sp_eat_kw(P, "strict")) m = SP_MOD_STRICT;
            else if (sp_eat_kw(P, "provable")) m = SP_MOD_PROV;
            else if (sp_eat_kw(P, "free")) m = SP_MOD_FREE;
            else break;
            if (mods >= m) sp_fail(P, "invalid sort modifier order in .mm0");
            mods |= m;
        }
        if (sp_eat_kw(P, "sort")) {
            if (P->nsorts >= SP_MAX_SORTS) sp_fail(P, "too many sorts in .mm0");
            const char *ns = NULL; size_t nl = 0;
            sp_req_ident(P, &ns, &nl);
            if (sp_find_sort(P, ns, nl) >= 0) sp_fail(P, "duplicate sort in .mm0");
            if (!sp_eat_ch(P, ';')) sp_fail(P, "expected ';' after sort");
            uint32_t sid = P->nsorts++;
            P->sorts[sid].name = sp_ndup(P, ns, nl);
            P->sorts[sid].mods = mods;
            P->coe_uf[sid] = (uint8_t)sid;
            if (mods & SP_MOD_PROV) P->coes[sid][SP_PROV_SLOT].tag = SP_COE_PROV;
            SpDecl D = {0};
            D.kind = SPD_SORT; D.name = sp_ndup(P, ns, nl); D.sort_mods = mods;
            sp_push_decl(P, D);
            continue;
        }
        if (mods != 0u) sp_fail(P, "sort modifiers only allowed before 'sort'");

        if (sp_eat_kw(P, "import")) {
            sp_parse_import(P, base_path);
        } else if (sp_eat_kw(P, "term")) {
            const char *ns = NULL; size_t nl = 0;
            sp_req_ident(P, &ns, &nl);
            if (sp_find_term(P, ns, nl) >= 0) sp_fail(P, "duplicate term/def in .mm0");
            memset(&P->cur_decl, 0, sizeof P->cur_decl);
            P->has_cur_decl = true;
            P->cur_decl.kind = SPD_TERM;
            P->cur_decl.name = sp_ndup(P, ns, nl);
            sp_parse_decl_sig(P, &P->cur_decl, false, false, false);
            if (!sp_eat_ch(P, ';')) sp_fail(P, "expected ';' after term");
            int rsid = sp_find_sort(P, P->cur_decl.ret_sort, strlen(P->cur_decl.ret_sort));
            sp_register_term(P, &P->cur_decl, (uint32_t)rsid);
            sp_push_decl(P, P->cur_decl);
            P->has_cur_decl = false;
            sp_clear_vars(P);
        } else if (sp_eat_kw(P, "def")) {
            const char *ns = NULL; size_t nl = 0;
            sp_req_ident(P, &ns, &nl);
            if (sp_find_term(P, ns, nl) >= 0) sp_fail(P, "duplicate term/def in .mm0");
            memset(&P->cur_decl, 0, sizeof P->cur_decl);
            P->has_cur_decl = true;
            P->cur_decl.name = sp_ndup(P, ns, nl);
            sp_parse_decl_sig(P, &P->cur_decl, true, false, false);
            int rsid = sp_find_sort(P, P->cur_decl.ret_sort, strlen(P->cur_decl.ret_sort));
            if (sp_eat_ch(P, '=')) {
                P->cur_decl.kind = SPD_DEF;
                P->cur_decl.body = sp_parse_math_formula(P, (uint32_t)rsid);
            } else {
                P->cur_decl.kind = SPD_DEF_ABS;
            }
            if (!sp_eat_ch(P, ';')) sp_fail(P, "expected ';' after def");
            sp_register_term(P, &P->cur_decl, (uint32_t)rsid);
            sp_push_decl(P, P->cur_decl);
            P->has_cur_decl = false;
            sp_clear_vars(P);
        } else if (sp_eat_kw(P, "axiom")) {
            const char *ns = NULL; size_t nl = 0;
            sp_req_ident(P, &ns, &nl);
            if (sp_find_thm(P, ns, nl) >= 0) sp_fail(P, "duplicate axiom/theorem in .mm0");
            memset(&P->cur_decl, 0, sizeof P->cur_decl);
            P->has_cur_decl = true;
            P->cur_decl.kind = SPD_AXIOM;
            P->cur_decl.name = sp_ndup(P, ns, nl);
            sp_parse_decl_sig(P, &P->cur_decl, false, true, false);
            if (!sp_eat_ch(P, ';')) sp_fail(P, "expected ';' after axiom");
            if (P->nthms == P->thcap) {
                P->thcap = P->thcap ? P->thcap * 2u : 128u;
                P->thm_names = (char **)sp_realloc(P, P->thm_names, P->thcap * sizeof(char *));
            }
            P->thm_names[P->nthms++] = sp_ndup(P, ns, nl);
            sp_push_decl(P, P->cur_decl);
            P->has_cur_decl = false;
            sp_clear_vars(P);
        } else if (sp_eat_kw(P, "theorem")) {
            const char *ns = NULL; size_t nl = 0;
            sp_req_ident(P, &ns, &nl);
            if (sp_find_thm(P, ns, nl) >= 0) sp_fail(P, "duplicate axiom/theorem in .mm0");
            memset(&P->cur_decl, 0, sizeof P->cur_decl);
            P->has_cur_decl = true;
            P->cur_decl.kind = SPD_THEOREM;
            P->cur_decl.name = sp_ndup(P, ns, nl);
            sp_parse_decl_sig(P, &P->cur_decl, false, true, false);
            if (!sp_eat_ch(P, ';')) sp_fail(P, "expected ';' after theorem");
            if (P->nthms == P->thcap) {
                P->thcap = P->thcap ? P->thcap * 2u : 128u;
                P->thm_names = (char **)sp_realloc(P, P->thm_names, P->thcap * sizeof(char *));
            }
            P->thm_names[P->nthms++] = sp_ndup(P, ns, nl);
            sp_push_decl(P, P->cur_decl);
            P->has_cur_decl = false;
            sp_clear_vars(P);
        } else if (sp_eat_kw(P, "delimiter")) {
            if (P->cur >= P->end || *P->cur != '$') sp_fail(P, "expected '$' in delimiter");
            P->cur++;
            while (P->cur < P->end && sp_ws_c(*P->cur)) P->cur++;
            const uint8_t *start = P->cur;
            while (!sp_eat_ch(P, '$')) {
                if (P->cur >= P->end) sp_fail(P, "unterminated delimiter");
                uint8_t c = *P->cur++;
                if (sp_ws_c(c) || sp_id1(c)) sp_fail(P, "invalid delimiter char");
                P->delims[c] |= SP_DL_LEFT;
                if (P->cur >= P->end || (!sp_ws_c(*P->cur) && *P->cur != '$'))
                    sp_fail(P, "multi-char delimiter in .mm0");
                while (P->cur < P->end && sp_ws_c(*P->cur)) P->cur++;
            }
            if (P->cur < P->end && *P->cur == ';') {
                const uint8_t *q = start;
                while (q < P->end && *q != '$') {
                    uint8_t c = *q++;
                    P->delims[c] |= SP_DL_RIGHT;
                    while (q < P->end && sp_ws_c(*q)) q++;
                }
            } else {
                if (P->cur >= P->end || *P->cur != '$') sp_fail(P, "expected second '$' or ';' in delimiter");
                P->cur++;
                while (P->cur < P->end && sp_ws_c(*P->cur)) P->cur++;
                while (!sp_eat_ch(P, '$')) {
                    if (P->cur >= P->end) sp_fail(P, "unterminated right delimiter");
                    uint8_t c = *P->cur++;
                    if (sp_ws_c(c) || sp_id1(c)) sp_fail(P, "invalid right delimiter char");
                    P->delims[c] |= SP_DL_RIGHT;
                    if (P->cur >= P->end || (!sp_ws_c(*P->cur) && *P->cur != '$'))
                        sp_fail(P, "multi-char right delimiter in .mm0");
                    while (P->cur < P->end && sp_ws_c(*P->cur)) P->cur++;
                }
            }
            if (!sp_eat_ch(P, ';')) sp_fail(P, "expected ';' after delimiter");
        } else if (sp_eat_kw(P, "prefix")) {
            const char *ts = NULL; size_t tl = 0;
            sp_req_ident(P, &ts, &tl);
            int ti = sp_find_term(P, ts, tl);
            if (ti < 0) sp_fail(P, "unknown term in prefix");
            if (!sp_eat_ch(P, ':')) sp_fail(P, "expected ':' in prefix");
            uint32_t tk = sp_parse_const_tok(P);
            if (!sp_eat_kw(P, "prec")) sp_fail(P, "expected 'prec' in prefix");
            uint16_t pr = sp_parse_prec(P);
            if (!sp_eat_ch(P, ';')) sp_fail(P, "expected ';' after prefix");
            sp_set_tok_prec(P, tk, pr);
            if (P->toks[tk].pfx.active) sp_fail(P, "duplicate prefix token");
            uint32_t nargs = P->terms[ti].nargs;
            SpNotLit *lits = nargs ? (SpNotLit *)sp_alloc(P, nargs * sizeof(SpNotLit)) : NULL;
            for (uint32_t i = 0; i < nargs; i++) {
                lits[i] = (SpNotLit){.is_var = true, .tok_id = 0u, .var_idx = i,
                                     .prec = (i + 1u < nargs) ? 0xFFFFu : pr};
            }
            if (nargs > 0u) sp_add_prec_assoc(P, pr, true);
            P->toks[tk].pfx = (SpPfxNot){.active = true, .term_id = (uint32_t)ti,
                                         .nargs = nargs, .lits = lits, .nlits = nargs};
        } else if (sp_eat_kw(P, "infixl")) {
            const char *ts = NULL; size_t tl = 0;
            sp_req_ident(P, &ts, &tl);
            int ti = sp_find_term(P, ts, tl);
            if (ti < 0 || P->terms[ti].nargs != 2u) sp_fail(P, "infixl requires binary term");
            if (!sp_eat_ch(P, ':')) sp_fail(P, "expected ':' in infixl");
            uint32_t tk = sp_parse_const_tok(P);
            if (!sp_eat_kw(P, "prec")) sp_fail(P, "expected 'prec' in infixl");
            uint16_t pr = sp_parse_prec(P);
            if (pr >= 0xFFFEu) sp_fail(P, "infixl prec out of range");
            if (!sp_eat_ch(P, ';')) sp_fail(P, "expected ';' after infixl");
            sp_set_tok_prec(P, tk, pr);
            if (P->toks[tk].ifx.active) sp_fail(P, "duplicate infix token");
            sp_add_prec_assoc(P, pr, false);
            P->toks[tk].ifx = (SpIfxNot){.active = true, .term_id = (uint32_t)ti, .rassoc = false};
        } else if (sp_eat_kw(P, "infixr")) {
            const char *ts = NULL; size_t tl = 0;
            sp_req_ident(P, &ts, &tl);
            int ti = sp_find_term(P, ts, tl);
            if (ti < 0 || P->terms[ti].nargs != 2u) sp_fail(P, "infixr requires binary term");
            if (!sp_eat_ch(P, ':')) sp_fail(P, "expected ':' in infixr");
            uint32_t tk = sp_parse_const_tok(P);
            if (!sp_eat_kw(P, "prec")) sp_fail(P, "expected 'prec' in infixr");
            uint16_t pr = sp_parse_prec(P);
            if (pr >= 0xFFFEu) sp_fail(P, "infixr prec out of range");
            if (!sp_eat_ch(P, ';')) sp_fail(P, "expected ';' after infixr");
            sp_set_tok_prec(P, tk, pr);
            if (P->toks[tk].ifx.active) sp_fail(P, "duplicate infix token");
            sp_add_prec_assoc(P, pr, true);
            P->toks[tk].ifx = (SpIfxNot){.active = true, .term_id = (uint32_t)ti, .rassoc = true};
        } else if (sp_eat_kw(P, "notation")) {
            const char *ts = NULL; size_t tl = 0;
            sp_req_ident(P, &ts, &tl);
            int ti = sp_find_term(P, ts, tl);
            if (ti < 0) sp_fail(P, "unknown term in notation");
            memset(&P->cur_decl, 0, sizeof P->cur_decl);
            P->has_cur_decl = true;
            sp_parse_decl_sig(P, &P->cur_decl, false, false, true);
            if (P->cur_decl.nbinders != P->terms[ti].nargs)
                sp_fail(P, "notation binder count mismatch");
            if (!sp_eat_ch(P, '=') || !sp_eat_ch(P, '('))
                sp_fail(P, "expected '= (' in notation");
            uint32_t tk = sp_parse_const_tok(P);
            if (P->toks[tk].pfx.active) sp_fail(P, "duplicate notation prefix token");
            if (!sp_eat_ch(P, ':')) sp_fail(P, "expected ':' in notation head");
            uint16_t pr = sp_parse_prec(P);
            if (!sp_eat_ch(P, ')')) sp_fail(P, "expected ')' in notation head");
            sp_set_tok_prec(P, tk, pr);
            uint32_t nargs = P->terms[ti].nargs;
            bool *seen = nargs ? (bool *)sp_alloc(P, nargs * sizeof(bool)) : NULL;
            SpNotLit *lits = NULL; uint32_t nlits = 0u, lcap = 0u;
            int last_var_lit = -1;
            while (P->cur < P->end && *P->cur != ';') {
                if (nlits == lcap) {
                    lcap = lcap ? lcap * 2u : 8u;
                    lits = (SpNotLit *)sp_realloc(P, lits, lcap * sizeof(SpNotLit));
                }
                if (sp_eat_ch(P, '(')) {
                    uint32_t ctk = sp_parse_const_tok(P);
                    if (!sp_eat_ch(P, ':')) { free(seen); free(lits); sp_fail(P, "expected ':' in notation lit"); }
                    uint16_t q = sp_parse_prec(P);
                    if (!sp_eat_ch(P, ')')) { free(seen); free(lits); sp_fail(P, "expected ')' in notation lit"); }
                    sp_set_tok_prec(P, ctk, q);
                    if (last_var_lit >= 0) {
                        if (q >= 0xFFFEu) { free(seen); free(lits); sp_fail(P, "notation prec overflow"); }
                        lits[last_var_lit].prec = (uint16_t)(q + 1u);
                        last_var_lit = -1;
                    }
                    lits[nlits++] = (SpNotLit){.is_var = false, .tok_id = ctk, .var_idx = 0u, .prec = 0u};
                } else {
                    const char *vs = NULL; size_t vl = 0;
                    sp_req_ident(P, &vs, &vl);
                    int vi = sp_find_var(P, vs, vl);
                    if (vi < 0 || P->vars[vi].var_id >= nargs || seen[P->vars[vi].var_id]) {
                        free(seen); free(lits); sp_fail(P, "bad/duplicate var in notation");
                    }
                    seen[P->vars[vi].var_id] = true;
                    if (last_var_lit >= 0) lits[last_var_lit].prec = 0xFFFFu;
                    last_var_lit = (int)nlits;
                    lits[nlits++] = (SpNotLit){.is_var = true, .tok_id = 0u,
                                               .var_idx = P->vars[vi].var_id, .prec = 0xFFFFu};
                }
            }
            for (uint32_t i = 0; i < nargs; i++)
                if (!seen[i]) { free(seen); free(lits); sp_fail(P, "missing var in notation"); }
            free(seen);
            if (last_var_lit >= 0) { lits[last_var_lit].prec = pr; sp_add_prec_assoc(P, pr, true); }
            if (!sp_eat_ch(P, ';')) { free(lits); sp_fail(P, "expected ';' after notation"); }
            P->toks[tk].pfx = (SpPfxNot){.active = true, .term_id = (uint32_t)ti,
                                         .nargs = nargs, .lits = lits, .nlits = nlits};
            sp_free_decl_tmp(&P->cur_decl);
            P->has_cur_decl = false;
            sp_clear_vars(P);
        } else if (sp_eat_kw(P, "coercion")) {
            const char *ts = NULL; size_t tl = 0;
            sp_req_ident(P, &ts, &tl);
            int ti = sp_find_term(P, ts, tl);
            if (ti < 0 || P->terms[ti].nargs != 1u || !sp_eat_ch(P, ':'))
                sp_fail(P, "coercion requires unary term");
            const char *s1s = NULL, *s2s = NULL; size_t s1l = 0, s2l = 0;
            sp_req_ident(P, &s1s, &s1l);
            int s1 = sp_find_sort(P, s1s, s1l);
            if (s1 < 0 || !sp_eat_ch(P, '>')) sp_fail(P, "expected source sort '>' in coercion");
            sp_req_ident(P, &s2s, &s2l);
            int s2 = sp_find_sort(P, s2s, s2l);
            if (s2 < 0 || !sp_eat_ch(P, ';')) sp_fail(P, "expected target sort ';' in coercion");
            const SpTermSig *T = &P->terms[ti];
            if (T->arg_sorts[0] != (uint32_t)s1 || T->arg_bound[0] || T->arg_has_deps[0] ||
                T->ret_sort != (uint32_t)s2 || T->ret_has_deps)
                sp_fail(P, "coercion term signature mismatch");
            if (s1 == s2 || P->coes[s1][s2].tag != SP_COE_NONE) sp_fail(P, "coercion cycle/dup");
            uint8_t r1 = (uint8_t)s1, r2 = (uint8_t)s2;
            while (P->coe_uf[r1] != r1) r1 = P->coe_uf[r1];
            while (P->coe_uf[r2] != r2) r2 = P->coe_uf[r2];
            if (r1 == r2) sp_fail(P, "coercion diamond");
            P->coe_uf[r1] = r2;
            for (uint32_t sl = 0; sl < P->nsorts; sl++) {
                if (P->coes[sl][s1].tag != SP_COE_NONE) {
                    if (sl == (uint32_t)s2 || P->coes[sl][s2].tag != SP_COE_NONE)
                        sp_fail(P, "coercion cycle");
                    P->coes[sl][s2] = (SpCoeEnt){.tag = SP_COE_TRANS, .term_id = 0u, .trans = (uint8_t)s1};
                }
            }
            P->coes[s1][s2] = (SpCoeEnt){.tag = SP_COE_ONE, .term_id = (uint32_t)ti, .trans = 0u};
            for (uint32_t sl = 0; sl < P->nsorts; sl++) {
                if (sl == (uint32_t)s1 || P->coes[sl][s1].tag != SP_COE_NONE) {
                    for (uint32_t sr = 0; sr < P->nsorts; sr++) {
                        if (P->coes[s2][sr].tag != SP_COE_NONE) {
                            if (sl == sr || P->coes[sl][sr].tag != SP_COE_NONE)
                                sp_fail(P, "coercion cycle");
                            P->coes[sl][sr] = (SpCoeEnt){.tag = SP_COE_TRANS, .term_id = 0u, .trans = (uint8_t)s2};
                        }
                    }
                    if (P->coes[s2][SP_PROV_SLOT].tag != SP_COE_NONE) {
                        if (P->coes[sl][SP_PROV_SLOT].tag != SP_COE_NONE)
                            sp_fail(P, "coercion diamond to provable");
                        P->coes[sl][SP_PROV_SLOT] = (SpCoeEnt){.tag = SP_COE_TRANS, .term_id = 0u, .trans = (uint8_t)s2};
                    }
                }
            }
        } else {
            sp_fail(P, "unexpected token/keyword at .mm0 statement level");
        }
    }
}

static void sp_parser_cleanup(SpParser *P) {
    if (P->has_cur_decl) sp_free_decl_tmp(&P->cur_decl);
    sp_clear_vars(P);
    free(P->vars);
    for (uint32_t i = 0; i < P->nsorts; i++) free(P->sorts[i].name);
    for (uint32_t i = 0; i < P->nterms; i++) {
        free(P->terms[i].name);
        free(P->terms[i].arg_sorts);
        free(P->terms[i].arg_bound);
        free(P->terms[i].arg_has_deps);
    }
    free(P->terms);
    for (uint32_t i = 0; i < P->nthms; i++) free(P->thm_names[i]);
    free(P->thm_names);
    for (uint32_t i = 1; i < P->ntoks; i++) {
        free(P->toks[i].text);
        free(P->toks[i].pfx.lits);
    }
    free(P->toks);
    free(P->passoc);
    for (uint32_t i = 0; i < P->nimp_done; i++) free(P->imp_done[i]);
    free(P->imp_done);
    for (uint32_t i = 0; i < P->nimp_active; i++) free(P->imp_active[i]);
    free(P->imp_active);
    for (uint32_t i = 0; i < P->nfile_bufs; i++) free(P->file_bufs[i]);
    free(P->file_bufs);
}

static bool mm0_spec_parse_bytes(const uint8_t *buf, size_t len, const char *base_path,
                                 SpDoc *out, char *err, size_t esz) {
    memset(out, 0, sizeof *out);
    if (err && esz) err[0] = '\0';
    SpParser *P = (SpParser *)calloc(1u, sizeof(SpParser));
    if (!P) return false;
    P->doc = out; P->err = err; P->esz = esz;
    P->ntoks = 1u; P->tkcap = 16u;
    P->toks = (SpTokEnt *)calloc(P->tkcap, sizeof(SpTokEnt));
    P->delims[' '] = SP_DL_SPACE | SP_DL_RIGHT;
    P->delims['\n'] = SP_DL_SPACE | SP_DL_RIGHT;
    P->delims['$'] = SP_DL_RIGHT;
    volatile bool ok = false;
    if (setjmp(P->fail_jb) == 0) {
        P->tok_lparen = sp_intern_tok(P, "(", 1u, true);
        P->tok_rparen = sp_intern_tok(P, ")", 1u, true);
        if (base_path) {
            char *canon = realpath(base_path, NULL);
            if (canon) {
                P->imp_active = (char **)sp_alloc(P, sizeof(char *));
                P->imp_active[P->nimp_active++] = canon;
            }
        }
        sp_parse_buffer(P, buf, len, base_path);
        ok = true;
    } else {
        sp_doc_free(out);
    }
    sp_parser_cleanup(P);
    free(P);
    return ok;
}

#endif /* MM0_SPEC_PARSE_H */
