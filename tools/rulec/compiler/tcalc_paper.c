/* tcalc_paper.c - generic compiler & flat-tcalc lowerer for single-file,
 * paper-readable declarative Transform Calculus logic definitions (--tcalc-paper).
 *
 * Accepts:
 *   - Declarative binding signatures: (signature (ctor Name Arity [:sort S] [:fields (...)] [:abs]) ...)
 *   - Reversible acyclic reader notation: (notation Name RHS) or (notation (Head $p1 ... $pk) RHS)
 *   - Equations and oriented rewrites: (rewrite Name LHS ~> RHS [:when (Pred args...)])
 *                                      (equation Name LHS = RHS)
 *   - Premises-above-conclusion inference rules:
 *       (infer Name Premise1 ... PremiseM --- Conclusion)
 *     where any token of >= 3 '-' or '=' characters is the inference bar.
 *     Supports (fresh $x P...) binder opening (automatically threading a level counter
 *     and generating generic constructor-driven @text abstraction for output Miller
 *     patterns (@apply $P $x)), (check ...), (absent ...), and store-map/store-set reads.
 *   - Sequential theory admission rules:
 *       (admit Name Premise1 ... PremiseM --- Conclusion1 ... ConclusionK)
 *     with (take ...), (read ...), (absent ...), (check ...), and judgment premises.
 *   - Plain Transform rules (rule ...) for collectors and transitive Datalog closures.
 *   - SEPARATE strategy, store & step-trigger declarations (never baked into the rules):
 *       (strategy Name (kind weak-head) ...)
 *       (strategy Name (kind lazy-compare) ...)
 *       (mode Pred (in ...) [(out ...)] [(via Strat)] [export] [(memo Size pure|epoch)])
 *       (store-set Pred Arity)
 *       (admit-step RuleName Pat1 ... PatK)
 *
 * Emits:
 *   1. Self-contained flat .tcalc rules (--emit-flat-tcalc) runnable directly on the
 *      unmodified Transform reference engine (tr_fire_ext / tc_find_matches) with
 *      zero hidden C logic.
 *   2. Matching binder bindings (--emit-bindings) and readable C11 (--emit / --emit-h)
 *      via rulec's generic compile_tcalc_binder backend.
 *
 * Nothing in this file mentions any specific object logic, theorem prover, or module.
 */
#include "rulec.h"

/* ---- comment-aware S-expression reader (local) ---- */

static void tp_skip_ws(const char **pp) {
    const char *p = *pp;
    for (;;) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == ';') {
            while (*p && *p != '\n') p++;
            continue;
        }
        break;
    }
    *pp = p;
}

static Sx *tp_sx_read(const char **pp) {
    tp_skip_ws(pp);
    const char *p = *pp;
    if (!*p) return NULL;
    Sx *x = xcalloc(1, sizeof *x);
    if (*p == '(') {
        p++;
        int cap = 0;
        x->k = SX_LIST;
        for (;;) {
            *pp = p;
            tp_skip_ws(pp);
            p = *pp;
            if (!*p) die("tcalc-paper: unterminated list");
            if (*p == ')') { p++; break; }
            Sx *e = tp_sx_read(pp);
            p = *pp;
            VEC_PUSH(x->v, x->n, cap, e);
        }
    } else if (*p == '"') {
        p++;
        size_t cap = 16, n = 0;
        char *b = xmalloc(cap);
        while (*p != '"') {
            if (!*p) die("tcalc-paper: unterminated string");
            char c = *p++;
            if (c == '\\') {
                c = *p++;
                if (c == 'n') c = '\n';
                else if (c == 't') c = '\t';
                else if (c == 'r') c = '\r';
                else if (c != '"' && c != '\\') die("tcalc-paper: unsupported escape \\%c", c);
            }
            if (n + 2 > cap) { cap *= 2; b = xrealloc(b, cap); }
            b[n++] = c;
        }
        p++;
        b[n] = 0;
        x->k = SX_STR;
        x->s = b;
        x->n = (int)n;
    } else if (*p == ')') {
        die("tcalc-paper: unexpected ')'");
    } else {
        const char *q = p;
        while (*q && !isspace((unsigned char)*q) && *q != '(' && *q != ')' && *q != '"' && *q != ';') q++;
        x->k = SX_SYM;
        x->s = strndup(p, (size_t)(q - p));
        if (!x->s) die("out of memory");
        x->n = (int)(q - p);
        p = q;
    }
    *pp = p;
    return x;
}

static char *tp_read_file(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) die("tcalc-paper: cannot open %s", path);
    size_t cap = 1 << 16, n = 0;
    char *buf = xmalloc(cap);
    for (;;) {
        if (n + 32768 > cap) { cap *= 2; buf = xrealloc(buf, cap); }
        size_t r = fread(buf + n, 1, cap - n - 1, f);
        if (!r) break;
        n += r;
    }
    buf[n] = 0;
    fclose(f);
    return buf;
}

static Sx *tp_sym(const char *s) {
    Sx *x = xcalloc(1, sizeof *x);
    x->k = SX_SYM;
    x->s = xstrdup(s);
    x->n = (int)strlen(s);
    return x;
}

static Sx *tp_list_new(int n) {
    Sx *x = xcalloc(1, sizeof *x);
    x->k = SX_LIST;
    x->n = n;
    if (n > 0) x->v = xcalloc((size_t)n, sizeof(Sx *));
    return x;
}

static Sx *tp_list2(Sx *a, Sx *b) { Sx *x = tp_list_new(2); x->v[0] = a; x->v[1] = b; return x; }
static Sx *tp_list4(Sx *a, Sx *b, Sx *c, Sx *d) { Sx *x = tp_list_new(4); x->v[0] = a; x->v[1] = b; x->v[2] = c; x->v[3] = d; return x; }

static Sx *tp_clone(const Sx *x) {
    if (!x) return NULL;
    Sx *c = xcalloc(1, sizeof *c);
    c->k = x->k;
    c->n = x->n;
    if (x->k == SX_SYM || x->k == SX_STR) {
        c->s = xstrdup(x->s);
    } else if (x->n > 0) {
        c->v = xmalloc((size_t)x->n * sizeof(Sx *));
        for (int i = 0; i < x->n; i++) c->v[i] = tp_clone(x->v[i]);
    }
    return c;
}

static bool tp_is_sym(const Sx *x, const char *s) { return x && x->k == SX_SYM && !strcmp(x->s, s); }
static bool tp_head(const Sx *x, const char *s) { return x && x->k == SX_LIST && x->n > 0 && tp_is_sym(x->v[0], s); }
static bool tp_is_var(const Sx *x) { return x && x->k == SX_SYM && x->s[0] == '$' && x->s[1] != '\0'; }
static bool tp_is_wild(const Sx *x) { return x && x->k == SX_SYM && x->s[0] == '$' && x->s[1] == '_' && x->s[2] != '\0'; }

static bool tp_is_bar(const Sx *x) {
    if (!x || x->k != SX_SYM || x->n < 3) return false;
    char ch = x->s[0];
    if (ch != '-' && ch != '=') return false;
    for (int i = 1; i < x->n; i++) if (x->s[i] != ch) return false;
    return true;
}

static bool tp_sx_eq(const Sx *a, const Sx *b) {
    if (a == b) return true;
    if (!a || !b || a->k != b->k || a->n != b->n) return false;
    if (a->k == SX_SYM || a->k == SX_STR) return !strcmp(a->s, b->s);
    for (int i = 0; i < a->n; i++) if (!tp_sx_eq(a->v[i], b->v[i])) return false;
    return true;
}

static void tp_print_sx(FILE *o, const Sx *x) {
    if (x->k == SX_SYM) {
        fputs(x->s, o);
    } else if (x->k == SX_STR) {
        fputc('"', o);
        for (const char *p = x->s; *p; p++) {
            if (*p == '"' || *p == '\\') { fputc('\\', o); fputc(*p, o); }
            else if (*p == '\n') fputs("\\n", o);
            else if (*p == '\t') fputs("\\t", o);
            else fputc(*p, o);
        }
        fputc('"', o);
    } else {
        fputc('(', o);
        for (int i = 0; i < x->n; i++) {
            if (i > 0) fputc(' ', o);
            tp_print_sx(o, x->v[i]);
        }
        fputc(')', o);
    }
}

/* ---- AST for paper-readable module ---- */

typedef struct {
    char *sort;
    bool is_bind;
} TPField;

typedef struct {
    char *name;
    int arity;
    char *sort;
    TPField fields[16];
    int nfields;
    bool abstractable;
} TPCtor;

typedef struct {
    char *name;
    Sx *lhs;
    Sx *rhs;
    Sx *when_pred; /* optional (Pred args...) */
} TPRewrite;

typedef struct {
    char *name;
    Sx *lhs;
    Sx *rhs;
} TPEq;

typedef struct {
    char *pred;
    int in_arity;
    int out_arity;
    char *via_strat;
    const char **match_via; /* optional normalization judgment for each output */
    bool exported;
    bool uses_fresh;
    int memo_size;
    bool memo_epoch;
} TPMode;

typedef struct {
    char *name;
    bool epoch_on_take;
} TPMap;

typedef struct {
    char *name;
    int arity;
} TPHostRel;

typedef struct {
    char *pred;
    int arity;
    bool exported;
} TPCollect;

typedef struct {
    char *rule;
    char *edge_pred;
    char *dst_rel;
} TPClosure;

typedef struct {
    char *ctor;
    int field_idx;
} TPFocus;

typedef struct {
    char *name;
    bool is_lazy_cmp;
    char *sort;
    char *base_strat;
    char *values[32]; int nvalues;
    char *stuck[16];  int nstuck;
    TPFocus focus[16]; int nfocus;
    char *reduces[16]; int nreduces;
    char *unfold_rw;
    char *plains[32]; int nplains;
    char *etas[16];   int netas;
    bool unfold_earlier;
} TPStrat;

typedef struct {
    char *name;
    char **params;
    int nparams;
    Sx *rhs;
} TPNotation;

typedef struct {
    char *name;
    int arity;
} TPStoreSet;

typedef struct {
    char *rule_name;
    Sx **pats;
    int npats;
} TPAdmitStep;

typedef struct {
    char *name;
    bool is_admit;
    Sx **prems; int nprems;
    Sx **concls; int nconcls;
} TPRule;

typedef struct {
    char *binder;
    char *store_mode;
    char *prefix;
    char *state_tok_pred;
    int state_tok_arity;
    char *ignore_makes[16]; int nignore_makes;

    TPCtor *ctors; int nctors, ccap;
    Map ctor_map;

    TPNotation *nots; int nnots, notcap;

    TPRewrite *rws; int nrws, rwcap;
    Map rw_map;

    TPEq *eqs; int neqs, eqcap;
    Map eq_map;

    TPMode *modes; int nmodes, mcap;
    Map mode_map;

    TPMap *maps; int nmaps, mapcap;
    Map smap_map;

    TPStoreSet *ssets; int nssets, ssetcap;
    Map sset_map;

    TPAdmitStep *asteps; int nasteps, astepcap;

    char **rels; int nrels, relcap;
    TPHostRel *hrels; int nhrels, hrelcap;
    Map hrel_map;

    TPCollect *cols; int ncols, colcap;
    TPClosure *closures; int nclosures, clcap;

    TPStrat *strats; int nstrats, scap;
    Map strat_map;

    TPRule *rules; int nrules, rcap;
    Sx **raw_rules; int nraw, rawcap;

    bool needs_abs;
    int emitted_flat_rules;
    int gen_id;
} TPProg;

static const TPCtor *tp_get_ctor(const TPProg *P, const char *name) {
    int i = map_get((Map *)&P->ctor_map, name);
    return i >= 0 ? &P->ctors[i] : NULL;
}

static TPMode *tp_get_mode(TPProg *P, const char *pred) {
    int i = map_get(&P->mode_map, pred);
    return i >= 0 ? &P->modes[i] : NULL;
}

static bool tp_is_store_map(const TPProg *P, const char *pred) {
    return map_get((Map *)&P->smap_map, pred) >= 0;
}

static bool tp_is_host_rel(const TPProg *P, const char *pred) {
    return map_get((Map *)&P->hrel_map, pred) >= 0;
}

/* ---- variable sets & substitutions ---- */

typedef struct {
    char **v;
    int n, cap;
} VarSet;

static bool vs_has(const VarSet *vs, const char *s) {
    for (int i = 0; i < vs->n; i++) if (!strcmp(vs->v[i], s)) return true;
    return false;
}

static void vs_add(VarSet *vs, const char *s) {
    if (!vs_has(vs, s)) VEC_PUSH(vs->v, vs->n, vs->cap, xstrdup(s));
}

static void vs_free(VarSet *vs) {
    for (int i = 0; i < vs->n; i++) free(vs->v[i]);
    free(vs->v);
    memset(vs, 0, sizeof *vs);
}

static void vs_collect_nonwild(const Sx *x, VarSet *vs) {
    if (!x) return;
    if (tp_is_var(x) && !tp_is_wild(x)) { vs_add(vs, x->s); return; }
    if (x->k == SX_LIST)
        for (int i = 1; i < x->n; i++) vs_collect_nonwild(x->v[i], vs);
}

static bool vs_all_in(const Sx *x, const VarSet *vs) {
    if (!x) return true;
    if (tp_is_var(x)) return tp_is_wild(x) || vs_has(vs, x->s);
    if (x->k == SX_LIST)
        for (int i = 1; i < x->n; i++) if (!vs_all_in(x->v[i], vs)) return false;
    return true;
}

static Sx *tp_subst_var(const Sx *x, const char *vname, const Sx *rep) {
    if (!x) return NULL;
    if (tp_is_sym(x, vname)) return tp_clone(rep);
    if (x->k == SX_LIST) {
        Sx *r = tp_list_new(x->n);
        r->v[0] = tp_clone(x->v[0]);
        for (int i = 1; i < x->n; i++) r->v[i] = tp_subst_var(x->v[i], vname, rep);
        return r;
    }
    return tp_clone(x);
}

/* Replace (lam (@apply $pvar ^0)) with (lam (@text $absvar)). */
static Sx *tp_subst_lam_abs(const Sx *x, const char *binder, const char *pvar, const char *absvar) {
    if (!x) return NULL;
    if (tp_head(x, binder) && x->n == 2 && tp_head(x->v[1], "@apply") && x->v[1]->n == 3 &&
        tp_is_sym(x->v[1]->v[1], pvar) && tp_is_sym(x->v[1]->v[2], "^0")) {
        return tp_list2(tp_sym(binder), tp_list2(tp_sym("@text"), tp_sym(absvar)));
    }
    if (x->k == SX_LIST) {
        Sx *r = tp_list_new(x->n);
        r->v[0] = tp_clone(x->v[0]);
        for (int i = 1; i < x->n; i++) r->v[i] = tp_subst_lam_abs(x->v[i], binder, pvar, absvar);
        return r;
    }
    return tp_clone(x);
}

static bool tp_is_binder_head(const Sx *x) {
    if (!x || x->k != SX_SYM || x->n < 2) return false;
    if (!isalpha((unsigned char)x->s[0]) || x->s[x->n - 1] != '.') return false;
    for (int i = 1; i < x->n - 1; i++)
        if (!isalnum((unsigned char)x->s[i]) && x->s[i] != '_') return false;
    return true;
}

/* Pure, reversible syntactic notation desugaring:
 *   (x. body)  -->  (lam body[x := ^0])   (with outer bound names shifted)
 *   ($f arg)   -->  (@apply $f arg)       (variable in application head position)
 * Raw (lam ...), ^k, and (@apply ...) pass through unchanged. */
static Sx *tp_desugar_binders(const Sx *x, const char *binder, const char **bnames, int nb) {
    if (!x) return NULL;
    if (x->k == SX_SYM) {
        for (int i = nb - 1; i >= 0; i--) {
            if (!strcmp(x->s, bnames[i])) {
                char buf[32];
                snprintf(buf, sizeof buf, "^%d", nb - 1 - i);
                return tp_sym(buf);
            }
        }
        return tp_clone(x);
    }
    if (x->k != SX_LIST || x->n == 0) return tp_clone(x);
    if (x->n == 2 && tp_is_binder_head(x->v[0])) {
        if (nb >= 32) die("tcalc-paper: binder nesting depth > 32");
        char nm[64];
        int len = x->v[0]->n - 1;
        if (len <= 0 || len >= (int)sizeof(nm)) die("tcalc-paper: binder name too long");
        memcpy(nm, x->v[0]->s, (size_t)len);
        nm[len] = '\0';
        const char *next[32];
        for (int i = 0; i < nb; i++) next[i] = bnames[i];
        next[nb] = nm;
        return tp_list2(tp_sym(binder), tp_desugar_binders(x->v[1], binder, next, nb + 1));
    }
    if (x->n >= 2 && tp_is_var(x->v[0])) {
        Sx *r = tp_list_new(x->n + 1);
        r->v[0] = tp_sym("@apply");
        for (int i = 0; i < x->n; i++)
            r->v[i + 1] = tp_desugar_binders(x->v[i], binder, bnames, nb);
        return r;
    }
    if (tp_is_sym(x->v[0], binder) && x->n == 2) {
        /* Raw nameless lam shifts any enclosing named binders by 1. */
        if (nb >= 32) die("tcalc-paper: binder nesting depth > 32");
        const char *next[32];
        for (int i = 0; i < nb; i++) next[i] = bnames[i];
        next[nb] = "";
        return tp_list2(tp_sym(binder), tp_desugar_binders(x->v[1], binder, next, nb + 1));
    }
    Sx *r = tp_list_new(x->n);
    r->v[0] = tp_clone(x->v[0]);
    for (int i = 1; i < x->n; i++)
        r->v[i] = tp_desugar_binders(x->v[i], binder, bnames, nb);
    return r;
}

/* ---- reversible, acyclic reader notations ---- */

static const TPNotation *tp_find_notation(const TPProg *P, const char *name, int arity) {
    for (int i = 0; i < P->nnots; i++)
        if (P->nots[i].nparams == arity && !strcmp(P->nots[i].name, name))
            return &P->nots[i];
    return NULL;
}

static bool tp_is_reserved_notation(const TPProg *P, const char *name, int arity) {
    static const char *const always[] = {
        "store", "native-binder", "prefix", "signature", "ctor", "notation",
        "store-map", "store-set", "rel-set", "host-rel", "state-token",
        "ignore-make", "collect-pred", "closure", "rewrite", "equation",
        "infer", "admit", "admit-step", "rule", "strategy", "mode",
        "take", "read", "make", "check", "absent", "fresh",
        "fv", "lv", "@apply", "@text", "step-out", NULL
    };
    if (!name || !name[0] || name[0] == '$' || name[0] == '^') return true;
    Sx tmp = {.k = SX_SYM, .s = (char *)name, .n = (int)strlen(name)};
    if (tp_is_binder_head(&tmp) || tp_is_bar(&tmp)) return true;
    if (P->binder && !strcmp(name, P->binder)) return true;
    for (int i = 0; always[i]; i++)
        if (!strcmp(name, always[i])) return true;
    if (arity == 0 && (!strcmp(name, "=") || !strcmp(name, "~>"))) return true;
    if (arity == 2 && (!strcmp(name, "=") || !strcmp(name, "/=") || !strcmp(name, "<") ||
                       !strcmp(name, "<=") || !strcmp(name, ">") || !strcmp(name, ">=")))
        return true;
    const TPCtor *c = tp_get_ctor(P, name);
    if (c && c->arity == arity) return true;
    return false;
}

static bool tp_sx_mentions_notation(const Sx *x, const char *name, int arity,
                                    const char **bnames, int nb) {
    if (!x) return false;
    if (x->k == SX_SYM) {
        if (arity != 0) return false;
        for (int i = nb - 1; i >= 0; i--)
            if (!strcmp(x->s, bnames[i])) return false;
        return !strcmp(x->s, name);
    }
    if (x->k != SX_LIST || x->n == 0) return false;
    if (x->n == 2 && tp_is_binder_head(x->v[0])) {
        if (nb >= 32) die("tcalc-paper: binder nesting depth > 32");
        char nm[64];
        int len = x->v[0]->n - 1;
        if (len <= 0 || len >= (int)sizeof(nm)) die("tcalc-paper: binder name too long");
        memcpy(nm, x->v[0]->s, (size_t)len);
        nm[len] = '\0';
        const char *next[32];
        for (int i = 0; i < nb; i++) next[i] = bnames[i];
        next[nb] = nm;
        return tp_sx_mentions_notation(x->v[1], name, arity, next, nb + 1);
    }
    if (arity >= 1 && x->n - 1 == arity && tp_is_sym(x->v[0], name)) return true;
    for (int i = 1; i < x->n; i++)
        if (tp_sx_mentions_notation(x->v[i], name, arity, bnames, nb)) return true;
    return false;
}

static void tp_check_notation_vars(const Sx *x, char *const *params, int nparams,
                                   bool *used, const char *nname) {
    if (!x) return;
    if (tp_is_var(x)) {
        if (tp_is_wild(x))
            die("tcalc-paper notation %s: wildcard '%s' not allowed in notation body", nname, x->s);
        for (int i = 0; i < nparams; i++) {
            if (!strcmp(x->s, params[i])) { used[i] = true; return; }
        }
        die("tcalc-paper notation %s: unbound variable '%s' in notation body", nname, x->s);
    }
    if (x->k == SX_LIST)
        for (int i = 0; i < x->n; i++)
            tp_check_notation_vars(x->v[i], params, nparams, used, nname);
}

static void tp_collect_plain_syms(const Sx *x, VarSet *out) {
    if (!x) return;
    if (x->k == SX_SYM && !tp_is_var(x)) { vs_add(out, x->s); return; }
    if (x->k == SX_LIST)
        for (int i = 1; i < x->n; i++) tp_collect_plain_syms(x->v[i], out);
}

static Sx *tp_rename_bound_sym(const Sx *x, const char *old_nm, const char *new_nm) {
    if (!x) return NULL;
    if (tp_is_sym(x, old_nm)) return tp_sym(new_nm);
    if (x->k != SX_LIST || x->n == 0) return tp_clone(x);
    if (x->n == 2 && tp_is_binder_head(x->v[0])) {
        int len = x->v[0]->n - 1;
        if ((int)strlen(old_nm) == len && !memcmp(x->v[0]->s, old_nm, (size_t)len))
            return tp_clone(x); /* shadowed */
        return tp_list2(tp_clone(x->v[0]), tp_rename_bound_sym(x->v[1], old_nm, new_nm));
    }
    Sx *r = tp_list_new(x->n);
    r->v[0] = tp_clone(x->v[0]);
    for (int i = 1; i < x->n; i++) r->v[i] = tp_rename_bound_sym(x->v[i], old_nm, new_nm);
    return r;
}

static Sx *tp_subst_notation(TPProg *P, const Sx *rhs, char *const *params,
                             Sx *const *args, int nparams, const VarSet *avoid) {
    if (!rhs) return NULL;
    if (tp_is_var(rhs)) {
        for (int i = 0; i < nparams; i++)
            if (!strcmp(rhs->s, params[i])) return tp_clone(args[i]);
        return tp_clone(rhs);
    }
    if (rhs->k != SX_LIST || rhs->n == 0) return tp_clone(rhs);
    if (rhs->n == 2 && tp_is_binder_head(rhs->v[0])) {
        char nm[64];
        int len = rhs->v[0]->n - 1;
        if (len <= 0 || len >= (int)sizeof(nm)) die("tcalc-paper: binder name too long");
        memcpy(nm, rhs->v[0]->s, (size_t)len);
        nm[len] = '\0';
        if (vs_has(avoid, nm)) {
            char fresh_nm[48], fresh_hd[50];
            snprintf(fresh_nm, sizeof fresh_nm, "nb_%d", P->gen_id++);
            snprintf(fresh_hd, sizeof fresh_hd, "%s.", fresh_nm);
            Sx *ren = tp_rename_bound_sym(rhs->v[1], nm, fresh_nm);
            return tp_list2(tp_sym(fresh_hd),
                            tp_subst_notation(P, ren, params, args, nparams, avoid));
        }
        return tp_list2(tp_clone(rhs->v[0]),
                        tp_subst_notation(P, rhs->v[1], params, args, nparams, avoid));
    }
    Sx *r = tp_list_new(rhs->n);
    r->v[0] = tp_is_var(rhs->v[0])
        ? tp_subst_notation(P, rhs->v[0], params, args, nparams, avoid)
        : tp_clone(rhs->v[0]);
    for (int i = 1; i < rhs->n; i++)
        r->v[i] = tp_subst_notation(P, rhs->v[i], params, args, nparams, avoid);
    return r;
}

static Sx *tp_expand_notations(TPProg *P, const Sx *x, const char **bnames, int nb) {
    if (!x) return NULL;
    if (P->nnots == 0) return tp_clone(x);
    if (x->k == SX_SYM) {
        for (int i = nb - 1; i >= 0; i--)
            if (!strcmp(x->s, bnames[i])) return tp_clone(x);
        const TPNotation *nt = tp_find_notation(P, x->s, 0);
        return nt ? tp_clone(nt->rhs) : tp_clone(x);
    }
    if (x->k != SX_LIST || x->n == 0) return tp_clone(x);
    if (x->n == 2 && tp_is_binder_head(x->v[0])) {
        if (nb >= 32) die("tcalc-paper: binder nesting depth > 32");
        char nm[64];
        int len = x->v[0]->n - 1;
        if (len <= 0 || len >= (int)sizeof(nm)) die("tcalc-paper: binder name too long");
        memcpy(nm, x->v[0]->s, (size_t)len);
        nm[len] = '\0';
        const char *next[32];
        for (int i = 0; i < nb; i++) next[i] = bnames[i];
        next[nb] = nm;
        return tp_list2(tp_clone(x->v[0]), tp_expand_notations(P, x->v[1], next, nb + 1));
    }
    if (tp_is_sym(x->v[0], P->binder) && x->n == 2) {
        if (nb >= 32) die("tcalc-paper: binder nesting depth > 32");
        const char *next[32];
        for (int i = 0; i < nb; i++) next[i] = bnames[i];
        next[nb] = "";
        return tp_list2(tp_clone(x->v[0]), tp_expand_notations(P, x->v[1], next, nb + 1));
    }
    if (tp_is_sym(x->v[0], "fresh") && x->n >= 3) {
        Sx *r = tp_list_new(x->n);
        r->v[0] = tp_clone(x->v[0]);
        r->v[1] = tp_clone(x->v[1]);
        for (int i = 2; i < x->n; i++)
            r->v[i] = tp_expand_notations(P, x->v[i], bnames, nb);
        return r;
    }
    int nargs = x->n - 1;
    Sx **eargs = nargs > 0 ? xmalloc((size_t)nargs * sizeof(Sx *)) : NULL;
    for (int i = 0; i < nargs; i++)
        eargs[i] = tp_expand_notations(P, x->v[1 + i], bnames, nb);
    if (x->v[0]->k == SX_SYM && nargs >= 1) {
        const TPNotation *nt = tp_find_notation(P, x->v[0]->s, nargs);
        if (nt) {
            VarSet avoid = {0};
            for (int i = 0; i < nb; i++) if (bnames[i][0]) vs_add(&avoid, bnames[i]);
            for (int i = 0; i < nargs; i++) tp_collect_plain_syms(eargs[i], &avoid);
            Sx *out = tp_subst_notation(P, nt->rhs, nt->params, eargs, nt->nparams, &avoid);
            vs_free(&avoid);
            free(eargs);
            return out;
        }
    }
    Sx *r = tp_list_new(x->n);
    r->v[0] = tp_clone(x->v[0]);
    for (int i = 0; i < nargs; i++) r->v[1 + i] = eargs[i];
    free(eargs);
    return r;
}

static Sx *tp_desugar_term(TPProg *P, const Sx *x) {
    if (P->nnots == 0) return tp_desugar_binders(x, P->binder, NULL, 0);
    return tp_desugar_binders(tp_expand_notations(P, x, NULL, 0), P->binder, NULL, 0);
}

static void parse_notation(TPProg *P, const Sx *x) {
    if (x->n != 3) die("tcalc-paper: notation expects (notation Name RHS) or (notation (Head $p...) RHS)");
    TPNotation nt = {0};
    if (x->v[1]->k == SX_SYM) {
        nt.name = xstrdup(x->v[1]->s);
        nt.nparams = 0;
    } else if (x->v[1]->k == SX_LIST && x->v[1]->n >= 2 && x->v[1]->v[0]->k == SX_SYM) {
        nt.name = xstrdup(x->v[1]->v[0]->s);
        nt.nparams = x->v[1]->n - 1;
        nt.params = xmalloc((size_t)nt.nparams * sizeof(char *));
        for (int i = 0; i < nt.nparams; i++) {
            const Sx *pv = x->v[1]->v[1 + i];
            if (!tp_is_var(pv) || tp_is_wild(pv))
                die("tcalc-paper notation %s: parameter %d must be a non-wildcard $var", nt.name, i + 1);
            for (int j = 0; j < i; j++)
                if (!strcmp(nt.params[j], pv->s))
                    die("tcalc-paper notation %s: duplicate parameter '%s'", nt.name, pv->s);
            nt.params[i] = xstrdup(pv->s);
        }
    } else {
        die("tcalc-paper: malformed notation head");
    }
    if (tp_is_reserved_notation(P, nt.name, nt.nparams))
        die("tcalc-paper: reserved or constructor-colliding notation '%s/%d'", nt.name, nt.nparams);
    if (tp_find_notation(P, nt.name, nt.nparams))
        die("tcalc-paper: duplicate notation '%s/%d'", nt.name, nt.nparams);
    if (tp_sx_mentions_notation(x->v[2], nt.name, nt.nparams, NULL, 0))
        die("tcalc-paper: self-referential notation '%s/%d'", nt.name, nt.nparams);
    bool *used = nt.nparams > 0 ? xcalloc((size_t)nt.nparams, sizeof(bool)) : NULL;
    tp_check_notation_vars(x->v[2], nt.params, nt.nparams, used, nt.name);
    for (int i = 0; i < nt.nparams; i++)
        if (!used[i])
            die("tcalc-paper notation %s: unused parameter '%s' (notations must be reversible)",
                nt.name, nt.params[i]);
    free(used);
    nt.rhs = tp_expand_notations(P, x->v[2], NULL, 0);
    VEC_PUSH(P->nots, P->nnots, P->notcap, nt);
}

/* ---- store-set & forward admit-step lowering ---- */

static Sx *tp_unary_nat(int k) {
    Sx *u = tp_sym("z");
    for (int i = 0; i < k; i++) u = tp_list2(tp_sym("s"), u);
    return u;
}

static Sx *tp_tuple_sx(Sx *const *elems, int n) {
    char tname[32];
    snprintf(tname, sizeof tname, "tuple-%d", n);
    Sx *t = tp_list_new(1 + n);
    t->v[0] = tp_sym(tname);
    for (int i = 0; i < n; i++) t->v[1 + i] = tp_clone(elems[i]);
    return t;
}

static Sx *tp_rewrite_store_set_atom(const TPProg *P, Sx *a, const char *ctx_name) {
    if (!a || a->k != SX_LIST || a->n < 1 || a->v[0]->k != SX_SYM) return a;
    int si = map_get((Map *)&P->sset_map, a->v[0]->s);
    if (si < 0) return a;
    int ar = P->ssets[si].arity;
    if (a->n - 1 != ar)
        die("tcalc-paper rule %s: store-set '%s' expects %d args, got %d",
            ctx_name, a->v[0]->s, ar, a->n - 1);
    Sx *key = (ar == 1) ? tp_clone(a->v[1]) : tp_tuple_sx(&a->v[1], ar);
    Sx *out = tp_list_new(3);
    out->v[0] = tp_clone(a->v[0]);
    out->v[1] = key;
    out->v[2] = tp_sym("ok");
    return out;
}

static Sx *tp_rewrite_store_set_prem(const TPProg *P, Sx *pr, const char *rname) {
    if (!pr || pr->k != SX_LIST || pr->n < 1 || pr->v[0]->k != SX_SYM) return pr;
    const char *kw = pr->v[0]->s;
    if (!strcmp(kw, "fresh")) {
        for (int i = 2; i < pr->n; i++)
            pr->v[i] = tp_rewrite_store_set_prem(P, pr->v[i], rname);
        return pr;
    }
    if (!strcmp(kw, "take") || !strcmp(kw, "read") || !strcmp(kw, "absent")) {
        for (int i = 1; i < pr->n; i++)
            pr->v[i] = tp_rewrite_store_set_atom(P, pr->v[i], rname);
        return pr;
    }
    if (!strcmp(kw, "check")) return pr;
    return tp_rewrite_store_set_atom(P, pr, rname);
}

static void rewrite_store_sets(TPProg *P) {
    if (P->nssets == 0) return;
    for (int i = 0; i < P->nssets; i++) {
        const char *nm = P->ssets[i].name;
        if (tp_get_mode(P, nm))
            die("tcalc-paper: store-set '%s' conflicts with mode declaration", nm);
        if (tp_is_host_rel(P, nm))
            die("tcalc-paper: store-set '%s' conflicts with host-rel declaration", nm);
    }
    for (int i = 0; i < P->nrules; i++) {
        TPRule *R = &P->rules[i];
        for (int j = 0; j < R->nprems; j++)
            R->prems[j] = tp_rewrite_store_set_prem(P, R->prems[j], R->name);
        for (int j = 0; j < R->nconcls; j++)
            R->concls[j] = tp_rewrite_store_set_atom(P, R->concls[j], R->name);
    }
    for (int i = 0; i < P->nraw; i++) {
        Sx *rr = P->raw_rules[i];
        if (!rr || rr->k != SX_LIST || rr->n < 2) continue;
        const char *rn = rr->v[1]->k == SX_SYM ? rr->v[1]->s : "<rule>";
        for (int j = 2; j < rr->n; j++) {
            Sx *cl = rr->v[j];
            if (tp_head(cl, "take") || tp_head(cl, "read") || tp_head(cl, "absent") || tp_head(cl, "make"))
                for (int k = 1; k < cl->n; k++)
                    cl->v[k] = tp_rewrite_store_set_atom(P, cl->v[k], rn);
        }
    }
}

static void apply_admit_steps(TPProg *P) {
    if (P->nasteps == 0) return;
    if (tp_is_store_map(P, "step-out"))
        die("tcalc-paper: store-map name 'step-out' is reserved when (admit-step ...) is used");
    TPMap sm = {xstrdup("step-out"), false};
    map_put(&P->smap_map, sm.name, P->nmaps);
    VEC_PUSH(P->maps, P->nmaps, P->mapcap, sm);

    bool *seen = xcalloc((size_t)(P->nrules > 0 ? P->nrules : 1), sizeof(bool));
    for (int i = 0; i < P->nasteps; i++) {
        const TPAdmitStep *as = &P->asteps[i];
        int ri = -1;
        for (int r = 0; r < P->nrules; r++) {
            if (!strcmp(P->rules[r].name, as->rule_name)) {
                if (ri >= 0) die("tcalc-paper: admit-step rule '%s' is defined more than once", as->rule_name);
                ri = r;
            }
        }
        if (ri < 0) die("tcalc-paper: admit-step references unknown rule '%s'", as->rule_name);
        if (seen[ri]) die("tcalc-paper: duplicate admit-step for rule '%s'", as->rule_name);
        seen[ri] = true;

        TPRule *R = &P->rules[ri];
        for (int j = 0; j < R->nprems; j++)
            if (tp_head(R->prems[j], "read"))
                die("tcalc-paper: admit-step rule '%s' already has an explicit (read ...) trigger", R->name);
        bool has_store_concl = false;
        int n_step_outs = 0;
        for (int j = 0; j < R->nconcls; j++) {
            Sx *c = R->concls[j];
            if (!c || c->k != SX_LIST || c->n < 1 || c->v[0]->k != SX_SYM)
                die("tcalc-paper: admit-step rule '%s' has malformed conclusion", R->name);
            const char *cp = c->v[0]->s;
            if (tp_get_mode(P, cp))
                die("tcalc-paper: admit-step rule '%s' conclusion '%s' also has a (mode ...)", R->name, cp);
            if (tp_is_store_map(P, cp)) {
                if (c->n != 3)
                    die("tcalc-paper: admit-step rule '%s' store-map conclusion '%s' must have 2 args", R->name, cp);
                has_store_concl = true;
                n_step_outs++;
            }
        }
        if (!has_store_concl)
            die("tcalc-paper: admit-step rule '%s' must emit at least one store-map or store-set conclusion", R->name);

        char cmd_nm[160];
        snprintf(cmd_nm, sizeof cmd_nm, "cmd-%s", R->name);
        Sx *cmd = tp_list_new(1 + as->npats);
        cmd->v[0] = tp_sym(cmd_nm);
        for (int k = 0; k < as->npats; k++) cmd->v[1 + k] = tp_clone(as->pats[k]);
        Sx **nprems = xmalloc((size_t)(R->nprems + 1) * sizeof(Sx *));
        nprems[0] = tp_list2(tp_sym("read"), cmd);
        for (int j = 0; j < R->nprems; j++) nprems[1 + j] = R->prems[j];
        free(R->prems);
        R->prems = nprems;
        R->nprems++;
        R->is_admit = true;

        Sx **nconcls = xmalloc((size_t)(R->nconcls + n_step_outs) * sizeof(Sx *));
        for (int j = 0; j < R->nconcls; j++) nconcls[j] = R->concls[j];
        int out_idx = 0;
        for (int j = 0; j < R->nconcls; j++) {
            Sx *c = R->concls[j];
            const char *cp = c->v[0]->s;
            if (!tp_is_store_map(P, cp)) continue;
            Sx *val = (map_get(&P->sset_map, cp) >= 0)
                ? tp_clone(c->v[1])
                : tp_tuple_sx(&c->v[1], 2);
            Sx *so = tp_list_new(3);
            so->v[0] = tp_sym("step-out");
            so->v[1] = tp_unary_nat(out_idx);
            so->v[2] = val;
            nconcls[R->nconcls + out_idx] = so;
            out_idx++;
        }
        free(R->concls);
        R->concls = nconcls;
        R->nconcls += n_step_outs;
    }
    free(seen);
}

static Sx *tp_depth_expr(int depth_inc) {
    Sx *d = tp_sym("$d_");
    for (int i = 0; i < depth_inc; i++) d = tp_list2(tp_sym("s"), d);
    return d;
}

static Sx *tp_fresh_fv(int depth_inc) {
    return tp_list2(tp_sym("fv"), tp_list2(tp_sym("lv"), tp_depth_expr(depth_inc)));
}

/* ---- flattened premise list for one infer/admit rule ---- */

enum {
    FP_CALL = 0,     /* mode judgment call (ask-P ... / ok-P ... / val-P ... out) */
    FP_STORE_READ,   /* store-map or host-rel or raw read atom */
    FP_CHECK,        /* (check ...) guard */
    FP_ABSENT,       /* (absent ...) guard */
    FP_ABS           /* generated (ask-abs x ^0 raw / val-abs x ^0 raw out) */
};

typedef struct {
    int kind;
    Sx *atom;        /* for STORE_READ / CHECK / ABSENT */
    const char *pred;/* for CALL */
    Sx *ask_atom;    /* for CALL / ABS */
    Sx *ans_atom;    /* for CALL / ABS */
    Sx *in_args;     /* list of input expressions for readiness check */
    int noutputs;    /* number of output patterns at the end of ans_atom */
} FlatPrem;

typedef struct {
    char *pvar;
    char *absvar;
} AbsSub;

typedef struct {
    FlatPrem *p; int n, cap;
    Sx **takes;  int ntakes, tcap;
    Sx **head_reads; int nhr, hrcap; /* explicit (read ...) atoms on admit rules */
    AbsSub *asubs; int nas, ascap;
} FlatRule;

static void tp_emit_ask_ans_names(const char *pred, char *ask, size_t asz, char *ans, size_t bsz, int out_ar) {
    snprintf(ask, asz, "ask-%s", pred);
    snprintf(ans, bsz, "%s-%s", out_ar == 0 ? "ok" : "val", pred);
}

/* Recursively unwrap (fresh $x P1 ... Pk) and populate FlatRule. */
static void flatten_prem(TPProg *P, FlatRule *fr, const Sx *pr, int depth_inc,
                         bool is_admit, const VarSet *head_vars, const char *rname) {
    if (pr->k != SX_LIST || pr->n < 1 || pr->v[0]->k != SX_SYM)
        die("tcalc-paper rule %s: malformed premise", rname);
    const char *kw = pr->v[0]->s;
    if (!strcmp(kw, "fresh")) {
        if (pr->n < 3 || !tp_is_var(pr->v[1]))
            die("tcalc-paper rule %s: (fresh $x P...) expects a variable and premise(s)", rname);
        const char *xv = pr->v[1]->s;
        Sx *fv = tp_fresh_fv(depth_inc);
        for (int i = 2; i < pr->n; i++) {
            Sx *sub = tp_subst_var(pr->v[i], xv, fv);
            flatten_prem(P, fr, sub, depth_inc + 1, is_admit, head_vars, rname);
        }
        return;
    }
    if (!strcmp(kw, "take")) {
        if (!is_admit) die("tcalc-paper rule %s: (take ...) is only allowed in (admit ...)", rname);
        for (int i = 1; i < pr->n; i++)
            VEC_PUSH(fr->takes, fr->ntakes, fr->tcap, tp_clone(pr->v[i]));
        return;
    }
    if (!strcmp(kw, "read")) {
        for (int i = 1; i < pr->n; i++) {
            if (is_admit)
                VEC_PUSH(fr->head_reads, fr->nhr, fr->hrcap, tp_clone(pr->v[i]));
            else {
                FlatPrem fp = {.kind = FP_STORE_READ, .atom = tp_clone(pr->v[i])};
                VEC_PUSH(fr->p, fr->n, fr->cap, fp);
            }
        }
        return;
    }
    if (!strcmp(kw, "check")) {
        for (int i = 1; i < pr->n; i++) {
            FlatPrem fp = {.kind = FP_CHECK, .atom = tp_clone(pr->v[i])};
            VEC_PUSH(fr->p, fr->n, fr->cap, fp);
        }
        return;
    }
    if (!strcmp(kw, "absent")) {
        for (int i = 1; i < pr->n; i++) {
            FlatPrem fp = {.kind = FP_ABSENT, .atom = tp_clone(pr->v[i])};
            VEC_PUSH(fr->p, fr->n, fr->cap, fp);
        }
        return;
    }
    if (tp_is_store_map(P, kw) || tp_is_host_rel(P, kw)) {
        FlatPrem fp = {.kind = FP_STORE_READ, .atom = tp_clone(pr)};
        VEC_PUSH(fr->p, fr->n, fr->cap, fp);
        return;
    }
    TPMode *M = tp_get_mode(P, kw);
    if (!M) die("tcalc-paper rule %s: unknown premise predicate '%s' (missing mode or store-map declaration)", rname, kw);
    if (pr->n - 1 != M->in_arity + M->out_arity)
        die("tcalc-paper rule %s: predicate '%s' expects %d args, got %d",
            rname, kw, M->in_arity + M->out_arity, pr->n - 1);

    /* Apply any earlier abstract substitutions to input args. */
    char ask_nm[128], ans_nm[128];
    tp_emit_ask_ans_names(kw, ask_nm, sizeof ask_nm, ans_nm, sizeof ans_nm, M->out_arity);

    int extra_d = M->uses_fresh ? 1 : 0;
    Sx *ask = tp_list_new(1 + extra_d + M->in_arity);
    Sx *ans = tp_list_new(1 + extra_d + M->in_arity + M->out_arity);
    Sx *ins = tp_list_new(1 + M->in_arity);
    ask->v[0] = tp_sym(ask_nm);
    ans->v[0] = tp_sym(ans_nm);
    ins->v[0] = tp_sym("_ins");
    int off = 1;
    if (M->uses_fresh) {
        Sx *d_arg = is_admit ? tp_sym("z") : tp_depth_expr(depth_inc);
        if (is_admit && depth_inc > 0) {
            d_arg = tp_sym("z");
            for (int k = 0; k < depth_inc; k++) d_arg = tp_list2(tp_sym("s"), d_arg);
        }
        ask->v[off] = tp_clone(d_arg);
        ans->v[off] = d_arg;
        off++;
    }
    for (int i = 0; i < M->in_arity; i++) {
        Sx *a = tp_clone(pr->v[1 + i]);
        for (int s = 0; s < fr->nas; s++)
            a = tp_subst_lam_abs(a, P->binder, fr->asubs[s].pvar, fr->asubs[s].absvar);
        ask->v[off + i] = tp_clone(a);
        ans->v[off + i] = tp_clone(a);
        ins->v[1 + i] = a;
    }

    FlatPrem fp = {
        .kind = FP_CALL,
        .pred = M->pred,
        .ask_atom = ask,
        .ans_atom = ans,
        .in_args = ins,
        .noutputs = M->out_arity
    };
    VEC_PUSH(fr->p, fr->n, fr->cap, fp);

    int first_abstraction = fr->nas;
    for (int i = 0; i < M->out_arity; i++) {
        const Sx *op = pr->v[1 + M->in_arity + i];
        const char *normalizer = M->match_via[i];
        Sx **out = &ans->v[off + M->in_arity + i];
        /* A fresh output abstraction keeps the witness in its original scope. */
        if (depth_inc > 0 && tp_head(op, "@apply") && op->n == 3 &&
            tp_is_var(op->v[1]) && !tp_is_wild(op->v[1]) && !vs_has(head_vars, op->v[1]->s) &&
            tp_head(op->v[2], "fv")) {
            int gid = P->gen_id++;
            char raw_v[64], abs_v[64];
            snprintf(raw_v, sizeof raw_v, "$raw_%d", gid);
            *out = tp_sym(raw_v);
            const char *abstracted = NULL;
            for (int j = first_abstraction; j < fr->nas; j++)
                if (!strcmp(fr->asubs[j].pvar, op->v[1]->s)) abstracted = fr->asubs[j].absvar;
            if (!abstracted) {
                snprintf(abs_v, sizeof abs_v, "$abs_%d", gid);
                AbsSub as = {xstrdup(op->v[1]->s), xstrdup(abs_v)};
                VEC_PUSH(fr->asubs, fr->nas, fr->ascap, as);
                abstracted = as.absvar;
            }
            P->needs_abs = true;
            Sx *a_ask = tp_list4(tp_sym("ask-abs"), tp_clone(op->v[2]), tp_sym("^0"), tp_sym(raw_v));
            Sx *a_ans = tp_list_new(5);
            a_ans->v[0] = tp_sym("val-abs");
            a_ans->v[1] = tp_clone(op->v[2]);
            a_ans->v[2] = tp_sym("^0");
            a_ans->v[3] = tp_sym(raw_v);
            a_ans->v[4] = tp_sym(abstracted);
            FlatPrem afp = {
                .kind = FP_ABS,
                .pred = "abs",
                .ask_atom = a_ask,
                .ans_atom = a_ans,
                .in_args = tp_list2(tp_sym("_ins"), tp_sym(raw_v)),
                .noutputs = 1
            };
            VEC_PUSH(fr->p, fr->n, fr->cap, afp);
        } else if (normalizer && !tp_is_var(op)) {
            TPMode *WM = tp_get_mode(P, normalizer);
            if (!WM || WM->in_arity != 1 || WM->out_arity != 1 || WM->uses_fresh)
                die("tcalc-paper mode %s: :match-via '%s' must be a unary 1-in 1-out mode", M->pred, normalizer);
            char mv_v[64], wask[128], wans[128];
            snprintf(mv_v, sizeof mv_v, "$mv_%d", P->gen_id++);
            tp_emit_ask_ans_names(WM->pred, wask, sizeof wask, wans, sizeof wans, 1);
            *out = tp_sym(mv_v);
            Sx *wn = tp_list_new(3);
            wn->v[0] = tp_sym(wans);
            wn->v[1] = tp_sym(mv_v);
            wn->v[2] = tp_clone(op);
            FlatPrem wfp = {
                .kind = FP_CALL,
                .pred = WM->pred,
                .ask_atom = tp_list2(tp_sym(wask), tp_sym(mv_v)),
                .ans_atom = wn,
                .in_args = tp_list2(tp_sym("_ins"), tp_sym(mv_v)),
                .noutputs = 1
            };
            VEC_PUSH(fr->p, fr->n, fr->cap, wfp);
        } else {
            *out = tp_clone(op);
        }
    }
}

/* ---- generic rule emitter helper ---- */

static void emit_flat_rule(TPProg *P, FILE *o, const char *name,
                           Sx *const *takes, int ntakes,
                           Sx *const *reads, int nreads,
                           Sx *const *checks, int nchecks,
                           Sx *const *absents, int nabsents,
                           Sx *const *makes, int nmakes) {
    fprintf(o, "(rule %s", name);
    if (ntakes > 0) {
        fputs(" (take", o);
        for (int i = 0; i < ntakes; i++) { fputc(' ', o); tp_print_sx(o, takes[i]); }
        fputc(')', o);
    }
    if (nreads > 0) {
        fputs(" (read", o);
        for (int i = 0; i < nreads; i++) { fputc(' ', o); tp_print_sx(o, reads[i]); }
        fputc(')', o);
    }
    for (int i = 0; i < nchecks; i++) {
        fputs(" (check ", o);
        tp_print_sx(o, checks[i]);
        fputc(')', o);
    }
    for (int i = 0; i < nabsents; i++) {
        fputs(" (absent ", o);
        tp_print_sx(o, absents[i]);
        fputc(')', o);
    }
    if (nmakes > 0) {
        fputs(" (make", o);
        for (int i = 0; i < nmakes; i++) { fputc(' ', o); tp_print_sx(o, makes[i]); }
        fputc(')', o);
    }
    fputs(")\n", o);
    P->emitted_flat_rules++;
}

/* ---- generic weak-head CEK + lazy-comparison strategy emitter ---- */

static void emit_ctor_pat(FILE *o, const TPCtor *c, const char *pfx, bool open_binders, const char *binder) {
    if (c->arity == 0) { fputs(c->name, o); return; }
    fprintf(o, "(%s", c->name);
    for (int i = 0; i < c->arity; i++) {
        if (open_binders && i < c->nfields && c->fields[i].is_bind)
            fprintf(o, " (%s (@apply $%s%d ^0))", binder, pfx, i);
        else
            fprintf(o, " $%s%d", pfx, i);
    }
    fputc(')', o);
}

static void emit_weak_head_strategy(TPProg *P, FILE *o, const TPStrat *S, const char *mode_pred) {
    fprintf(o, "\n; ---- Derived weak-head CEK machine (strategy %s) ----\n", S->name);
    /* 1. Oriented rewrites inside CekReduce */
    for (int i = 0; i < S->nreduces; i++) {
        int rwi = map_get(&P->rw_map, S->reduces[i]);
        if (rwi < 0) die("tcalc-paper strategy %s: unknown rewrite '%s'", S->name, S->reduces[i]);
        const TPRewrite *rw = &P->rws[rwi];
        fprintf(o, "(rule %s (read (at $r (CekReduce ", rw->name);
        tp_print_sx(o, rw->lhs);
        fputs(" $k))) (make (at $r (CekEval ", o);
        tp_print_sx(o, rw->rhs);
        fputs(" $k))))\n", o);
        P->emitted_flat_rules++;
    }
    /* 2. Values */
    for (int i = 0; i < S->nvalues; i++) {
        const TPCtor *c = tp_get_ctor(P, S->values[i]);
        if (!c) die("tcalc-paper strategy %s: unknown value ctor '%s'", S->name, S->values[i]);
        fprintf(o, "(rule %s/cekVal (read (at $r (CekEval ", c->name);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(" $k))) (make (at $r (CekApply ", o);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(" $k))))\n", o);
        P->emitted_flat_rules++;
    }
    /* 3. Focus & finish rules */
    for (int i = 0; i < S->nfocus; i++) {
        const TPCtor *c = tp_get_ctor(P, S->focus[i].ctor);
        if (!c || c->arity != 2 || S->focus[i].field_idx != 0)
            die("tcalc-paper strategy %s: focus currently expects binary ctor at field 0 (%s)",
                S->name, S->focus[i].ctor);
        fprintf(o, "(rule %s/cekFocus (read (at $r (CekEval (%s $f $x) $k))) "
                   "(make (at $r (CekEval $f (CekFrame_%s $x $k)))))\n",
                c->name, c->name, c->name);
        fprintf(o, "(rule %s/cekFinish (read (at $r (CekApply $v (CekFrame_%s $x $k)))) "
                   "(make (at $r (CekReduce (%s $v $x) $k))))\n",
                c->name, c->name, c->name);
        P->emitted_flat_rules += 2;
        /* Unmatched head at CekReduce -> stuck */
        fprintf(o, "(rule end/%s/unmatched (read (at $r (CekReduce (%s $h $x) $k)))", c->name, c->name);
        for (int j = 0; j < S->nreduces; j++) {
            const TPRewrite *rw = &P->rws[map_get(&P->rw_map, S->reduces[j])];
            if (rw->lhs->k == SX_LIST && rw->lhs->n == 3 && tp_is_sym(rw->lhs->v[0], c->name) &&
                rw->lhs->v[1]->k == SX_LIST && rw->lhs->v[1]->v[0]->k == SX_SYM) {
                const char *hd = rw->lhs->v[1]->v[0]->s;
                const TPCtor *hc = tp_get_ctor(P, hd);
                if (!hc) die("tcalc-paper: unknown head ctor '%s' in rewrite '%s'", hd, rw->name);
                fprintf(o, " (check (/= $h (%s", hd);
                for (int a = 0; a < hc->arity; a++) fprintf(o, " $_u%d_%d", j, a);
                fputs(")))", o);
            }
        }
        fprintf(o, " (make (ended $r (stuck $h (CekFrame_%s $x $k))) (entry $h none)))\n", c->name);
        P->emitted_flat_rules++;
    }
    /* 4. Halt & done */
    fputs("(rule cek/halt (read (at $r (CekApply $v CekHalt))) (make (at $r (CekDone $v))))\n", o);
    fputs("(rule cek/done (read (at $r (CekDone $v))) (make (ended $r (done $v))))\n", o);
    P->emitted_flat_rules += 2;
    /* 5. Stuck heads */
    const TPRewrite *uf = S->unfold_rw ? &P->rws[map_get(&P->rw_map, S->unfold_rw)] : NULL;
    const char *uf_head = (uf && uf->lhs->k == SX_LIST && uf->lhs->v[0]->k == SX_SYM) ? uf->lhs->v[0]->s : NULL;
    for (int i = 0; i < S->nstuck; i++) {
        const char *st = S->stuck[i];
        bool is_uf = (uf_head && !strcmp(st, uf_head));
        if (is_uf) {
            fprintf(o, "(rule end/%s (read (at $r (CekEval (%s $x) $k))) "
                       "(make (ended $r (stuck (%s $x) $k))))\n", st, st, st);
        } else {
            fprintf(o, "(rule end/%s (read (at $r (CekEval (%s $x) $k))) "
                       "(make (ended $r (stuck (%s $x) $k)) (entry (%s $x) none)))\n", st, st, st, st);
        }
        P->emitted_flat_rules++;
    }
    /* 6. Unfold forward publication rule (skipped when Unfold already reads entry directly) */
    if (uf && uf->when_pred && uf->when_pred->k == SX_LIST && uf->when_pred->n == 3 &&
        strcmp(uf->when_pred->v[0]->s, "entry") != 0) {
        const char *wp = uf->when_pred->v[0]->s;
        fprintf(o, "(rule %s (read (%s $rk ", uf->name, wp);
        tp_print_sx(o, uf->when_pred->v[1]);
        fputc(' ', o);
        tp_print_sx(o, uf->when_pred->v[2]);
        fputs(")) (make (entry ", o);
        tp_print_sx(o, uf->lhs);
        fputs(" (body $rk ", o);
        tp_print_sx(o, uf->rhs);
        fputs("))))\n", o);
        P->emitted_flat_rules++;
    }
    /* 7. Weak-head + delta unfolding judgment wrapper (if a mode binds via this strategy) */
    if (mode_pred) {
        fprintf(o, "(rule %s/start (read (ask-%s $m)) "
                   "(make (wh-watch $m (CekEval $m CekHalt)) (at (CekEval $m CekHalt) (CekEval $m CekHalt))))\n",
                mode_pred, mode_pred);
        fprintf(o, "(rule %s/done (read (wh-watch $m $k) (ended $k (done $v))) "
                   "(make (val-%s $m $v)))\n", mode_pred, mode_pred);
        fprintf(o, "(rule %s/unfold (read (wh-watch $m $k) (ended $k (stuck $h $sp)) (entry $h (body $rk $b))) "
                   "(make (wh-watch $m (CekEval $b $sp)) (at (CekEval $b $sp) (CekEval $b $sp))))\n",
                mode_pred);
        fprintf(o, "(rule %s/stuck (read (wh-watch $m $k) (ended $k (stuck $h $sp)) (entry $h none)) "
                   "(make (val-%s $m (stuck $h $sp))))\n", mode_pred, mode_pred);
        P->emitted_flat_rules += 4;
    }
}

static void emit_lazy_compare_strategy(TPProg *P, FILE *o, const TPStrat *L, const char *mode_pred) {
    int bi = map_get(&P->strat_map, L->base_strat);
    if (bi < 0) die("tcalc-paper strategy %s: unknown base strategy '%s'", L->name, L->base_strat);
    const TPStrat *W = &P->strats[bi];
    fprintf(o, "\n; ---- Derived lazy conversion comparison (strategy %s over %s) ----\n", L->name, W->name);

    /* Core drivers */
    fputs("(rule cmp/same (read (compare $a $a)) (make (compared $a $a yes)))\n", o);
    fputs("(rule cmp/ask (read (compare $a $b)) (check (/= $a $b)) "
          "(make (at (CekEval $a CekHalt) (CekEval $a CekHalt)) "
          "(at (CekEval $b CekHalt) (CekEval $b CekHalt)) "
          "(wait $a $b (CekEval $a CekHalt) (CekEval $b CekHalt))))\n", o);
    fputs("(rule cmp/meet (read (wait $a $b $x $y) (ended $x $v) (ended $y $w)) (make (meet $a $b $v $w)))\n", o);
    fputs("(rule cmp/meet-l (read (wait-left $a $b $x $w) (ended $x $v)) (make (meet $a $b $v $w)))\n", o);
    fputs("(rule cmp/meet-r (read (wait-right $a $b $v $y) (ended $y $w)) (make (meet $a $b $v $w)))\n", o);
    P->emitted_flat_rules += 5;

    /* Same-head value decomposition & non-reduction field mismatch */
    for (int i = 0; i < W->nvalues; i++) {
        const TPCtor *c = tp_get_ctor(P, W->values[i]);
        /* Mismatch on syntactic (non-L->sort) fields */
        for (int f = 0; f < c->arity; f++) {
            if (f < c->nfields && !strcmp(c->fields[f].sort, L->sort)) continue;
            fprintf(o, "(rule value/%s/differ/%d (read (meet $a $b (done ", c->name, f);
            emit_ctor_pat(o, c, "x", false, P->binder);
            fputs(") (done ", o);
            emit_ctor_pat(o, c, "y", false, P->binder);
            fprintf(o, "))) (check (/= $x%d $y%d)) (make (compared $a $b no)))\n", f, f);
            P->emitted_flat_rules++;
        }
        /* Equal non-reduction fields -> pairs of reduction-sort fields */
        fprintf(o, "(rule value/%s (read (meet $a $b (done (%s", c->name, c->name);
        for (int f = 0; f < c->arity; f++) {
            if (f < c->nfields && c->fields[f].is_bind)
                fprintf(o, " (%s (@apply $x%d ^0))", P->binder, f);
            else
                fprintf(o, " $x%d", f);
        }
        fprintf(o, ")) (done (%s", c->name);
        for (int f = 0; f < c->arity; f++) {
            if (f < c->nfields && c->fields[f].is_bind)
                fprintf(o, " (%s (@apply $y%d ^0))", P->binder, f);
            else if (f < c->nfields && !strcmp(c->fields[f].sort, L->sort))
                fprintf(o, " $y%d", f);
            else
                fprintf(o, " $x%d", f);
        }
        fputs(")))) (make (pairs $a $b ", o);
        int np = 0;
        for (int f = 0; f < c->arity; f++) {
            if (f >= c->nfields || strcmp(c->fields[f].sort, L->sort) != 0) continue;
            if (c->fields[f].is_bind) {
                fprintf(o, "(cell (pair (@apply $x%d (fv (new $x%d $y%d))) (@apply $y%d (fv (new $x%d $y%d)))) ",
                        f, f, f, f, f, f);
            } else {
                fprintf(o, "(cell (pair $x%d $y%d) ", f, f);
            }
            np++;
        }
        fputs("nil", o);
        for (int k = 0; k < np; k++) fputc(')', o);
        fputs(")))\n", o);
        P->emitted_flat_rules++;
    }

    /* Distinct-head value clash */
    for (int i = 0; i < W->nvalues; i++) {
        const TPCtor *ci = tp_get_ctor(P, W->values[i]);
        for (int j = 0; j < W->nvalues; j++) {
            if (i == j) continue;
            const TPCtor *cj = tp_get_ctor(P, W->values[j]);
            fprintf(o, "(rule clash/%s/%s (read (meet $a $b (done ", ci->name, cj->name);
            emit_ctor_pat(o, ci, "x", false, P->binder);
            fputs(") (done ", o);
            emit_ctor_pat(o, cj, "y", false, P->binder);
            fputs("))) (make (compared $a $b no)))\n", o);
            P->emitted_flat_rules++;
        }
    }

    /* Spine reconstruction (whole) for eta equations */
    if (L->netas > 0) {
        fputs("(rule whole/start (read (whole $h $sp)) (make (whole-go $h $sp $h $sp)))\n", o);
        fputs("(rule whole/done (read (whole-go $h0 $sp0 $acc CekHalt)) (make (wholeres $h0 $sp0 $acc)))\n", o);
        P->emitted_flat_rules += 2;
        for (int i = 0; i < W->nfocus; i++) {
            const char *fc = W->focus[i].ctor;
            fprintf(o, "(rule whole/%s (read (whole-go $h0 $sp0 $acc (CekFrame_%s $x $r))) "
                       "(make (whole-go $h0 $sp0 (%s $acc $x) $r)))\n", fc, fc, fc);
            P->emitted_flat_rules++;
        }
    }

    /* Eta equations: (equation Name (Val ... (lam (Focus $f ^0))) = $f) */
    for (int i = 0; i < L->netas; i++) {
        int ei = map_get(&P->eq_map, L->etas[i]);
        if (ei < 0) die("tcalc-paper strategy %s: unknown equation '%s'", L->name, L->etas[i]);
        const TPEq *eq = &P->eqs[ei];
        if (eq->lhs->k != SX_LIST || eq->lhs->n < 2 || eq->lhs->v[0]->k != SX_SYM || !tp_is_var(eq->rhs))
            die("tcalc-paper: eta equation '%s' must have form (Val ... (lam (Focus $f ^0))) = $f", eq->name);
        const char *vc_nm = eq->lhs->v[0]->s;
        const TPCtor *vc = tp_get_ctor(P, vc_nm);
        if (!vc) die("tcalc-paper: unknown value ctor '%s' in equation '%s'", vc_nm, eq->name);
        const Sx *lam_arg = eq->lhs->v[eq->lhs->n - 1];
        if (!tp_head(lam_arg, P->binder) || lam_arg->n != 2 || lam_arg->v[1]->k != SX_LIST ||
            lam_arg->v[1]->n != 3 || !tp_sx_eq(lam_arg->v[1]->v[1], eq->rhs) ||
            !tp_is_sym(lam_arg->v[1]->v[2], "^0"))
            die("tcalc-paper: eta equation '%s' body must be (%s (Focus %s ^0))", eq->name, P->binder, eq->rhs->s);
        const char *fc_nm = lam_arg->v[1]->v[0]->s;
        int bidx = vc->arity - 1;

        /* Ask whole */
        fprintf(o, "(rule %s/whole-r (read (meet $a $b (done ", eq->name);
        emit_ctor_pat(o, vc, "v", false, P->binder);
        fputs(") (stuck $h $sp))) (make (whole $h $sp)))\n", o);
        fprintf(o, "(rule %s/whole-l (read (meet $a $b (stuck $h $sp) (done ", eq->name);
        emit_ctor_pat(o, vc, "v", false, P->binder);
        fputs("))) (make (whole $h $sp)))\n", o);
        /* Expand right */
        fprintf(o, "(rule %s/right (read (meet $a $b (done ", eq->name);
        emit_ctor_pat(o, vc, "v", true, P->binder);
        fprintf(o, ") (stuck $h $sp)) (wholeres $h $sp $w)) "
                   "(make (pairs $a $b (cell (pair (@apply $v%d (fv (new $v%d $w))) (%s $w (fv (new $v%d $w)))) nil))))\n",
                bidx, bidx, fc_nm, bidx);
        /* Expand left */
        fprintf(o, "(rule %s/left (read (meet $a $b (stuck $h $sp) (done ", eq->name);
        emit_ctor_pat(o, vc, "v", true, P->binder);
        fprintf(o, ")) (wholeres $h $sp $w)) "
                   "(make (pairs $a $b (cell (pair (%s $w (fv (new $v%d $w))) (@apply $v%d (fv (new $v%d $w)))) nil))))\n",
                fc_nm, bidx, bidx, bidx);
        P->emitted_flat_rules += 4;
    }

    /* Plain values meeting stuck heads: unfold if defined, apart if none */
    for (int i = 0; i < L->nplains; i++) {
        const TPCtor *c = tp_get_ctor(P, L->plains[i]);
        if (!c) die("tcalc-paper strategy %s: unknown plain ctor '%s'", L->name, L->plains[i]);
        fprintf(o, "(rule unfold/%s/r (read (meet $a $b (done ", c->name);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(") (stuck $h $sp)) (entry $h (body $rk $bd))) "
              "(make (at (CekEval $bd $sp) (CekEval $bd $sp)) (wait-right $a $b (done ", o);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(") (CekEval $bd $sp))))\n", o);
        fprintf(o, "(rule unfold/%s/l (read (meet $a $b (stuck $h $sp) (done ", c->name);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(")) (entry $h (body $rk $bd))) "
              "(make (at (CekEval $bd $sp) (CekEval $bd $sp)) (wait-left $a $b (CekEval $bd $sp) (done ", o);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs("))))\n", o);
        fprintf(o, "(rule apart/%s/r (read (meet $a $b (done ", c->name);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(") (stuck $h $sp)) (entry $h none)) (make (compared $a $b no)))\n", o);
        fprintf(o, "(rule apart/%s/l (read (meet $a $b (stuck $h $sp) (done ", c->name);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(")) (entry $h none)) (make (compared $a $b no)))\n", o);
        P->emitted_flat_rules += 4;
    }

    /* Pairs walk */
    fputs("(rule pairs/end (read (pairs $a $b nil)) (make (compared $a $b yes)))\n", o);
    fputs("(rule pairs/ask (read (pairs $a $b (cell (pair $x $y) $r))) (make (compare $x $y)))\n", o);
    fputs("(rule pairs/yes (read (pairs $a $b (cell (pair $x $y) $r)) (compared $x $y yes)) (make (pairs $a $b $r)))\n", o);
    fputs("(rule pairs/no  (read (pairs $a $b (cell (pair $x $y) $r)) (compared $x $y no))  (make (compared $a $b no)))\n", o);
    P->emitted_flat_rules += 4;

    /* Same stuck head -> spine walk */
    fputs("(rule spine/head (read (meet $a $b (stuck $h $k) (stuck $h $l))) (make (spine $a $b $h $k $l $k $l)))\n", o);
    fputs("(rule spine/end  (read (spine $a $b $h $k $l CekHalt CekHalt)) (make (compared $a $b yes)))\n", o);
    P->emitted_flat_rules += 2;
    for (int i = 0; i < W->nfocus; i++) {
        const TPCtor *fc = tp_get_ctor(P, W->focus[i].ctor);
        bool arg_is_red = (fc->nfields >= 2 && !strcmp(fc->fields[1].sort, L->sort));
        if (arg_is_red) {
            fprintf(o, "(rule frame/%s (read (spine $a $b $h $k $l (CekFrame_%s $x $r1) (CekFrame_%s $y $r2))) "
                       "(make (along $a $b $h $k $l (cell (pair $x $y) nil) $r1 $r2)))\n",
                    fc->name, fc->name, fc->name);
            P->emitted_flat_rules++;
        } else {
            fprintf(o, "(rule frame/%s/eq (read (spine $a $b $h $k $l (CekFrame_%s $x $r1) (CekFrame_%s $x $r2))) "
                       "(make (along $a $b $h $k $l nil $r1 $r2)))\n",
                    fc->name, fc->name, fc->name);
            fprintf(o, "(rule frame/%s/neq (read (spine $a $b $h $k $l (CekFrame_%s $x $r1) (CekFrame_%s $y $r2))) "
                       "(check (/= $x $y)) (make (differ $a $b $h $k $l)))\n",
                    fc->name, fc->name, fc->name);
            P->emitted_flat_rules += 2;
        }
        /* Clash with CekHalt */
        fprintf(o, "(rule spine/clash/%s-halt (read (spine $a $b $h $k $l (CekFrame_%s $x $r) CekHalt)) "
                   "(make (differ $a $b $h $k $l)))\n", fc->name, fc->name);
        fprintf(o, "(rule spine/clash/halt-%s (read (spine $a $b $h $k $l CekHalt (CekFrame_%s $x $r))) "
                   "(make (differ $a $b $h $k $l)))\n", fc->name, fc->name);
        P->emitted_flat_rules += 2;
        for (int j = 0; j < W->nfocus; j++) {
            if (i == j) continue;
            const char *gj = W->focus[j].ctor;
            fprintf(o, "(rule spine/clash/%s-%s (read (spine $a $b $h $k $l (CekFrame_%s $x $r1) (CekFrame_%s $y $r2))) "
                       "(make (differ $a $b $h $k $l)))\n", fc->name, gj, fc->name, gj);
            P->emitted_flat_rules++;
        }
    }
    fputs("(rule along/end (read (along $a $b $h $k $l nil $m $n)) (make (spine $a $b $h $k $l $m $n)))\n", o);
    fputs("(rule along/ask (read (along $a $b $h $k $l (cell (pair $x $y) $r) $m $n)) (make (compare $x $y)))\n", o);
    fputs("(rule along/yes (read (along $a $b $h $k $l (cell (pair $x $y) $r) $m $n) (compared $x $y yes)) "
          "(make (along $a $b $h $k $l $r $m $n)))\n", o);
    fputs("(rule along/no  (read (along $a $b $h $k $l (cell (pair $x $y) $r) $m $n) (compared $x $y no)) "
          "(make (differ $a $b $h $k $l)))\n", o);
    fputs("(rule differ/no (read (differ $a $b $h $k $l) (entry $h none)) (make (compared $a $b no)))\n", o);
    fputs("(rule differ/unfold (read (differ $a $b $h $k $l) (entry $h (body $rk $bd))) "
          "(make (at (CekEval $bd $k) (CekEval $bd $k)) (at (CekEval $bd $l) (CekEval $bd $l)) "
          "(wait $a $b (CekEval $bd $k) (CekEval $bd $l))))\n", o);
    P->emitted_flat_rules += 6;

    /* Distinct stuck heads: unfold according to later/earlier rank order */
    if (!L->unfold_earlier) {
        fputs("(rule first/right (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
              "(entry $h (body $r1 $b1)) (entry $g (body $r2 $b2))) (check (/= $h $g)) (check (< $r1 $r2)) "
              "(make (at (CekEval $b2 $l) (CekEval $b2 $l)) (wait-right $a $b (stuck $h $k) (CekEval $b2 $l))))\n", o);
        fputs("(rule first/left  (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
              "(entry $h (body $r1 $b1)) (entry $g (body $r2 $b2))) (check (/= $h $g)) (check (< $r2 $r1)) "
              "(make (at (CekEval $b1 $k) (CekEval $b1 $k)) (wait-left  $a $b (CekEval $b1 $k) (stuck $g $l))))\n", o);
    } else {
        fputs("(rule first/left  (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
              "(entry $h (body $r1 $b1)) (entry $g (body $r2 $b2))) (check (/= $h $g)) (check (< $r1 $r2)) "
              "(make (at (CekEval $b1 $k) (CekEval $b1 $k)) (wait-left  $a $b (CekEval $b1 $k) (stuck $g $l))))\n", o);
        fputs("(rule first/right (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
              "(entry $h (body $r1 $b1)) (entry $g (body $r2 $b2))) (check (/= $h $g)) (check (< $r2 $r1)) "
              "(make (at (CekEval $b2 $l) (CekEval $b2 $l)) (wait-right $a $b (stuck $h $k) (CekEval $b2 $l))))\n", o);
    }
    fputs("(rule same-rank/left (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
          "(entry $h (body $rk $b1)) (entry $g (body $rk $b2))) (check (/= $h $g)) "
          "(make (at (CekEval $b1 $k) (CekEval $b1 $k)) (wait-left $a $b (CekEval $b1 $k) (stuck $g $l))))\n", o);
    fputs("(rule only/right (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
          "(entry $h none) (entry $g (body $rk $b2))) "
          "(make (at (CekEval $b2 $l) (CekEval $b2 $l)) (wait-right $a $b (stuck $h $k) (CekEval $b2 $l))))\n", o);
    fputs("(rule only/left  (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
          "(entry $h (body $rk $b1)) (entry $g none)) "
          "(make (at (CekEval $b1 $k) (CekEval $b1 $k)) (wait-left  $a $b (CekEval $b1 $k) (stuck $g $l))))\n", o);
    fputs("(rule apart/stuck (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
          "(entry $h none) (entry $g none)) (check (/= $h $g)) (make (compared $a $b no)))\n", o);
    P->emitted_flat_rules += 6;

    if (mode_pred) {
        fprintf(o, "(rule %s/ask (read (ask-%s $a $b)) (make (compare $a $b)))\n", mode_pred, mode_pred);
        fprintf(o, "(rule %s/yes (read (ask-%s $a $b) (compared $a $b yes)) (make (ok-%s $a $b)))\n",
                mode_pred, mode_pred, mode_pred);
        P->emitted_flat_rules += 2;
    }
}

/* ---- generic constructor-driven linear @text abstraction emitter ---- */

static bool sort_is_abstractable(const TPProg *P, const char *sort) {
    if (!sort) return false;
    for (int i = 0; i < P->nctors; i++)
        if (P->ctors[i].abstractable && P->ctors[i].sort && !strcmp(P->ctors[i].sort, sort))
            return true;
    return false;
}

static void emit_generic_abstract_rules(TPProg *P, FILE *o) {
    fputs("\n; ---- Generic signature-derived linear @text abstraction ----\n", o);
    fputs("(is-bvar ^0)\n", o);
    fprintf(o, "(rule lift/step (read (ask-lift $r)) (make (lifted-wrap $r (%s $r))))\n", P->binder);
    fprintf(o, "(rule lift/unwrap (read (lifted-wrap $r (%s (@text $r1)))) (make (val-lift $r $r1) (is-bvar $r1)))\n",
            P->binder);
    fputs("(rule abs/hit  (read (ask-abs $x $r $x)) (make (val-abs $x $r $x $r)))\n", o);
    fputs("(rule abs/miss (read (ask-abs $x $r (fv $y))) (check (/= $x (fv $y))) (make (val-abs $x $r (fv $y) (fv $y))))\n", o);
    fputs("(rule abs/bvar (read (ask-abs $x $r $b) (is-bvar $b)) (make (val-abs $x $r $b $b)))\n", o);
    P->emitted_flat_rules += 5;

    for (int i = 0; i < P->nctors; i++) {
        const TPCtor *c = &P->ctors[i];
        if (!c->abstractable) continue;
        if (c->arity == 0) {
            fprintf(o, "(rule abs/%s (read (ask-abs $x $r %s)) (make (val-abs $x $r %s %s)))\n",
                    c->name, c->name, c->name, c->name);
            P->emitted_flat_rules++;
            continue;
        }
        bool has_rec = false, has_bind = false;
        bool rec_f[16] = {0};
        for (int f = 0; f < c->arity; f++) {
            bool r = (f < c->nfields) && sort_is_abstractable(P, c->fields[f].sort);
            rec_f[f] = r;
            if (r) has_rec = true;
            if (r && c->fields[f].is_bind) has_bind = true;
        }
        if (!has_rec) {
            fprintf(o, "(rule abs/%s (read (ask-abs $x $r (%s", c->name, c->name);
            for (int f = 0; f < c->arity; f++) fprintf(o, " $v%d", f);
            fprintf(o, "))) (make (val-abs $x $r (%s", c->name);
            for (int f = 0; f < c->arity; f++) fprintf(o, " $v%d", f);
            fprintf(o, ") (%s", c->name);
            for (int f = 0; f < c->arity; f++) fprintf(o, " $v%d", f);
            fputs("))))\n", o);
            P->emitted_flat_rules++;
            continue;
        }
        /* Helper lambda-style pattern print */
        if (has_bind) {
            /* ask1: lift $r + any non-binder recursive fields */
            fprintf(o, "(rule abs/%s/ask1 (read (ask-abs $x $r (%s", c->name, c->name);
            for (int f = 0; f < c->arity; f++) {
                if (rec_f[f] && c->fields[f].is_bind) fprintf(o, " (%s (@text $v%d))", P->binder, f);
                else fprintf(o, " $v%d", f);
            }
            fputs("))) (make (ask-lift $r)", o);
            for (int f = 0; f < c->arity; f++)
                if (rec_f[f] && !c->fields[f].is_bind) fprintf(o, " (ask-abs $x $r $v%d)", f);
            fputs("))\n", o);
            /* ask2: binder fields with lifted $r1 */
            fprintf(o, "(rule abs/%s/ask2 (read (ask-abs $x $r (%s", c->name, c->name);
            for (int f = 0; f < c->arity; f++) {
                if (rec_f[f] && c->fields[f].is_bind) fprintf(o, " (%s (@text $v%d))", P->binder, f);
                else fprintf(o, " $v%d", f);
            }
            fputs(")) (val-lift $r $r1)) (make", o);
            for (int f = 0; f < c->arity; f++)
                if (rec_f[f] && c->fields[f].is_bind) fprintf(o, " (ask-abs $x $r1 $v%d)", f);
            fputs("))\n", o);
            /* ret */
            fprintf(o, "(rule abs/%s/ret (read (ask-abs $x $r (%s", c->name, c->name);
            for (int f = 0; f < c->arity; f++) {
                if (rec_f[f] && c->fields[f].is_bind) fprintf(o, " (%s (@text $v%d))", P->binder, f);
                else fprintf(o, " $v%d", f);
            }
            fputs(")) (val-lift $r $r1)", o);
            for (int f = 0; f < c->arity; f++) {
                if (!rec_f[f]) continue;
                fprintf(o, " (val-abs $x %s $v%d $w%d)", c->fields[f].is_bind ? "$r1" : "$r", f, f);
            }
            fprintf(o, ") (make (val-abs $x $r (%s", c->name);
            for (int f = 0; f < c->arity; f++) {
                if (rec_f[f] && c->fields[f].is_bind) fprintf(o, " (%s (@text $v%d))", P->binder, f);
                else fprintf(o, " $v%d", f);
            }
            fprintf(o, ") (%s", c->name);
            for (int f = 0; f < c->arity; f++) {
                if (!rec_f[f]) fprintf(o, " $v%d", f);
                else if (c->fields[f].is_bind) fprintf(o, " (%s (@text $w%d))", P->binder, f);
                else fprintf(o, " $w%d", f);
            }
            fputs("))))\n", o);
            P->emitted_flat_rules += 3;
        } else {
            fprintf(o, "(rule abs/%s/ask (read (ask-abs $x $r (%s", c->name, c->name);
            for (int f = 0; f < c->arity; f++) fprintf(o, " $v%d", f);
            fputs("))) (make", o);
            for (int f = 0; f < c->arity; f++)
                if (rec_f[f]) fprintf(o, " (ask-abs $x $r $v%d)", f);
            fputs("))\n", o);
            fprintf(o, "(rule abs/%s/ret (read (ask-abs $x $r (%s", c->name, c->name);
            for (int f = 0; f < c->arity; f++) fprintf(o, " $v%d", f);
            fputs("))", o);
            for (int f = 0; f < c->arity; f++)
                if (rec_f[f]) fprintf(o, " (val-abs $x $r $v%d $w%d)", f, f);
            fprintf(o, ") (make (val-abs $x $r (%s", c->name);
            for (int f = 0; f < c->arity; f++) fprintf(o, " $v%d", f);
            fprintf(o, ") (%s", c->name);
            for (int f = 0; f < c->arity; f++)
                fprintf(o, " $%c%d", rec_f[f] ? 'w' : 'v', f);
            fputs("))))\n", o);
            P->emitted_flat_rules += 2;
        }
    }
}

/* ---- staged demand lowering of (infer ...) and (admit ...) ---- */

static void lower_rule(TPProg *P, FILE *o, const TPRule *R) {
    FlatRule fr = {0};
    VarSet known = {0};
    Sx *head_ask = NULL;
    Sx *concl_ans = NULL;
    TPMode *HM = NULL;

    if (!R->is_admit) {
        if (R->nconcls != 1 || R->concls[0]->k != SX_LIST || R->concls[0]->n < 1 || R->concls[0]->v[0]->k != SX_SYM)
            die("tcalc-paper rule %s: (infer ...) requires exactly 1 conclusion atom", R->name);
        const Sx *C = R->concls[0];
        HM = tp_get_mode(P, C->v[0]->s);
        if (!HM) die("tcalc-paper rule %s: conclusion predicate '%s' has no (mode ...)", R->name, C->v[0]->s);
        if (C->n - 1 != HM->in_arity + HM->out_arity)
            die("tcalc-paper rule %s: conclusion '%s' expects %d args, got %d",
                R->name, HM->pred, HM->in_arity + HM->out_arity, C->n - 1);
        char ask_nm[128], ans_nm[128];
        tp_emit_ask_ans_names(HM->pred, ask_nm, sizeof ask_nm, ans_nm, sizeof ans_nm, HM->out_arity);
        int extra_d = HM->uses_fresh ? 1 : 0;
        head_ask = tp_list_new(1 + extra_d + HM->in_arity);
        concl_ans = tp_list_new(1 + extra_d + HM->in_arity + HM->out_arity);
        head_ask->v[0] = tp_sym(ask_nm);
        concl_ans->v[0] = tp_sym(ans_nm);
        int off = 1;
        if (HM->uses_fresh) {
            head_ask->v[off] = tp_sym("$d_");
            concl_ans->v[off] = tp_sym("$d_");
            vs_add(&known, "$d_");
            off++;
        }
        for (int i = 0; i < HM->in_arity; i++) {
            head_ask->v[off + i] = tp_clone(C->v[1 + i]);
            concl_ans->v[off + i] = tp_clone(C->v[1 + i]);
            vs_collect_nonwild(C->v[1 + i], &known);
        }
        for (int i = 0; i < HM->out_arity; i++)
            concl_ans->v[off + HM->in_arity + i] = tp_clone(C->v[1 + HM->in_arity + i]);
    }

    for (int i = 0; i < R->nprems; i++)
        flatten_prem(P, &fr, R->prems[i], 0, R->is_admit, &known, R->name);

    if (R->is_admit) {
        for (int i = 0; i < fr.ntakes; i++) vs_collect_nonwild(fr.takes[i], &known);
        for (int i = 0; i < fr.nhr; i++) vs_collect_nonwild(fr.head_reads[i], &known);
        for (int ci = 0; ci < R->nconcls; ci++)
            for (int s = 0; s < fr.nas; s++)
                R->concls[ci] = tp_subst_lam_abs(R->concls[ci], P->binder,
                                                 fr.asubs[s].pvar, fr.asubs[s].absvar);
    } else {
        for (int oi = concl_ans->n - HM->out_arity; oi < concl_ans->n; oi++)
            for (int s = 0; s < fr.nas; s++)
                concl_ans->v[oi] = tp_subst_lam_abs(concl_ans->v[oi], P->binder,
                                                   fr.asubs[s].pvar, fr.asubs[s].absvar);
    }

    /* Greedy topological staging into ask stages + final ret/ok rule. */
    bool done[64] = {0};
    if (fr.n > 64) die("tcalc-paper rule %s: too many flattened premises", R->name);

    Sx *cur_reads[64]; int ncr = 0;
    Sx *cur_checks[64]; int ncc = 0;
    Sx *cur_absents[32]; int nca = 0;
    if (!R->is_admit) {
        cur_reads[ncr++] = head_ask;
    } else {
        for (int i = 0; i < fr.ntakes; i++) cur_reads[ncr++] = fr.takes[i];
        for (int i = 0; i < fr.nhr; i++) cur_reads[ncr++] = fr.head_reads[i];
    }

    int stage = 0;
    for (;;) {
        /* Absorb all ready checks, absents, and store/host reads first. */
        bool absorbed;
        do {
            absorbed = false;
            for (int i = 0; i < fr.n; i++) {
                if (done[i]) continue;
                FlatPrem *fp = &fr.p[i];
                if (fp->kind == FP_CHECK && vs_all_in(fp->atom, &known)) {
                    cur_checks[ncc++] = fp->atom;
                    done[i] = true;
                    absorbed = true;
                } else if (fp->kind == FP_ABSENT && vs_all_in(fp->atom, &known)) {
                    cur_absents[nca++] = fp->atom;
                    done[i] = true;
                    absorbed = true;
                } else if (fp->kind == FP_STORE_READ) {
                    const char *sp = fp->atom->v[0]->s;
                    bool ready = tp_is_store_map(P, sp)
                        ? vs_all_in(fp->atom->v[1], &known)
                        : vs_all_in(fp->atom, &known);
                    if (ready) {
                        cur_reads[ncr++] = fp->atom;
                        vs_collect_nonwild(fp->atom, &known);
                        done[i] = true;
                        absorbed = true;
                    }
                }
            }
        } while (absorbed);

        /* Collect all ready CALL / ABS premises for this wave. */
        Sx *wave_asks[32]; int nwa = 0;
        int wave_idx[32];
        for (int i = 0; i < fr.n; i++) {
            if (done[i]) continue;
            FlatPrem *fp = &fr.p[i];
            if ((fp->kind == FP_CALL || fp->kind == FP_ABS) && vs_all_in(fp->in_args, &known)) {
                wave_asks[nwa] = fp->ask_atom;
                wave_idx[nwa] = i;
                nwa++;
            }
        }
        if (nwa == 0) break;
        stage++;
        char rlbl[160];
        snprintf(rlbl, sizeof rlbl, "%s/ask%d", R->name, stage);
        emit_flat_rule(P, o, rlbl, NULL, 0, cur_reads, ncr, cur_checks, ncc,
                       cur_absents, nca, wave_asks, nwa);
        for (int w = 0; w < nwa; w++) {
            FlatPrem *fp = &fr.p[wave_idx[w]];
            cur_reads[ncr++] = fp->ans_atom;
            for (int oi = fp->ans_atom->n - fp->noutputs; oi < fp->ans_atom->n; oi++)
                vs_collect_nonwild(fp->ans_atom->v[oi], &known);
            done[wave_idx[w]] = true;
        }
    }

    for (int i = 0; i < fr.n; i++)
        if (!done[i]) die("tcalc-paper rule %s: premise %d has unschedulable/unbound inputs", R->name, i);

    char rlbl[160];
    if (!R->is_admit) {
        if (stage == 0) snprintf(rlbl, sizeof rlbl, "%s", R->name);
        else snprintf(rlbl, sizeof rlbl, "%s/ret", R->name);
        Sx *mk[1] = {concl_ans};
        emit_flat_rule(P, o, rlbl, NULL, 0, cur_reads, ncr, cur_checks, ncc,
                       cur_absents, nca, mk, 1);
    } else {
        snprintf(rlbl, sizeof rlbl, "%s/ok", R->name);
        /* For final admit/ok rule, takes move from cur_reads[0..ntakes-1] into take clause. */
        Sx *ok_reads[64]; int nor = 0;
        for (int i = fr.ntakes; i < ncr; i++) ok_reads[nor++] = cur_reads[i];
        emit_flat_rule(P, o, rlbl, fr.takes, fr.ntakes, ok_reads, nor,
                       cur_checks, ncc, cur_absents, nca, R->concls, R->nconcls);
    }
    vs_free(&known);
}

/* ---- transitive fresh-depth propagation ---- */

static bool prem_mentions_fresh(const Sx *pr, const TPProg *P, bool *calls_pred_uses_fresh) {
    if (!pr || pr->k != SX_LIST || pr->n < 1 || pr->v[0]->k != SX_SYM) return false;
    const char *kw = pr->v[0]->s;
    if (!strcmp(kw, "fresh")) return true;
    if (!strcmp(kw, "take") || !strcmp(kw, "read") || !strcmp(kw, "check") || !strcmp(kw, "absent"))
        return false;
    int mi = map_get((Map *)&P->mode_map, kw);
    if (mi >= 0 && P->modes[mi].uses_fresh) { *calls_pred_uses_fresh = true; return true; }
    return false;
}

static void propagate_fresh(TPProg *P) {
    bool changed = true;
    while (changed) {
        changed = false;
        for (int i = 0; i < P->nrules; i++) {
            const TPRule *R = &P->rules[i];
            if (R->is_admit) continue;
            TPMode *HM = tp_get_mode(P, R->concls[0]->v[0]->s);
            if (!HM || HM->uses_fresh) continue;
            for (int j = 0; j < R->nprems; j++) {
                bool sub = false;
                if (prem_mentions_fresh(R->prems[j], P, &sub)) {
                    HM->uses_fresh = true;
                    changed = true;
                    break;
                }
            }
        }
    }
}

/* ---- top-level parser & entry point ---- */

static void parse_signature(TPProg *P, const Sx *sig) {
    for (int i = 1; i < sig->n; i++) {
        const Sx *e = sig->v[i];
        if (!tp_head(e, "ctor") || e->n < 3)
            die("tcalc-paper: signature entry must be (ctor Name Arity ...)");
        TPCtor c = {0};
        c.name = xstrdup(sx_atom(e->v[1], "ctor name"));
        c.arity = atoi(sx_atom(e->v[2], "ctor arity"));
        if (c.arity < 0 || c.arity > 16) die("tcalc-paper: ctor %s arity out of range", c.name);
        for (int k = 3; k < e->n; k++) {
            if (tp_is_sym(e->v[k], ":sort") && k + 1 < e->n) {
                c.sort = xstrdup(sx_atom(e->v[++k], "sort"));
            } else if (tp_is_sym(e->v[k], ":abs")) {
                c.abstractable = true;
            } else if (tp_is_sym(e->v[k], ":fields") && k + 1 < e->n && e->v[k + 1]->k == SX_LIST) {
                const Sx *fl = e->v[++k];
                if (fl->n != c.arity)
                    die("tcalc-paper: ctor %s :fields length %d != arity %d", c.name, fl->n, c.arity);
                for (int f = 0; f < fl->n; f++) {
                    if (tp_head(fl->v[f], "bind") && fl->v[f]->n == 2) {
                        c.fields[f].is_bind = true;
                        c.fields[f].sort = xstrdup(sx_atom(fl->v[f]->v[1], "field sort"));
                    } else {
                        c.fields[f].is_bind = false;
                        c.fields[f].sort = xstrdup(sx_atom(fl->v[f], "field sort"));
                    }
                }
                c.nfields = fl->n;
            } else {
                die("tcalc-paper: unknown attribute on ctor %s", c.name);
            }
        }
        if (tp_find_notation(P, c.name, c.arity))
            die("tcalc-paper: ctor '%s/%d' collides with an existing notation", c.name, c.arity);
        map_put(&P->ctor_map, c.name, P->nctors);
        VEC_PUSH(P->ctors, P->nctors, P->ccap, c);
    }
}

static void parse_strategy(TPProg *P, const Sx *x) {
    if (x->n < 3) die("tcalc-paper: malformed strategy");
    TPStrat s = {0};
    s.name = xstrdup(sx_atom(x->v[1], "strategy name"));
    for (int i = 2; i < x->n; i++) {
        const Sx *cl = x->v[i];
        if (cl->k != SX_LIST || cl->n < 2 || cl->v[0]->k != SX_SYM)
            die("tcalc-paper strategy %s: malformed clause", s.name);
        const char *kw = cl->v[0]->s;
        if (!strcmp(kw, "kind")) {
            const char *k = sx_atom(cl->v[1], "kind");
            if (!strcmp(k, "weak-head")) s.is_lazy_cmp = false;
            else if (!strcmp(k, "lazy-compare")) s.is_lazy_cmp = true;
            else die("tcalc-paper strategy %s: unknown kind '%s'", s.name, k);
        } else if (!strcmp(kw, "sort")) {
            s.sort = xstrdup(sx_atom(cl->v[1], "sort"));
        } else if (!strcmp(kw, "values")) {
            for (int j = 1; j < cl->n && s.nvalues < 32; j++)
                s.values[s.nvalues++] = xstrdup(sx_atom(cl->v[j], "value"));
        } else if (!strcmp(kw, "stuck")) {
            for (int j = 1; j < cl->n && s.nstuck < 16; j++)
                s.stuck[s.nstuck++] = xstrdup(sx_atom(cl->v[j], "stuck"));
        } else if (!strcmp(kw, "focus")) {
            for (int j = 1; j < cl->n && s.nfocus < 16; j++) {
                const Sx *fc = cl->v[j];
                if (fc->k != SX_LIST || fc->n != 2) die("tcalc-paper strategy %s: focus expects (Ctor idx)", s.name);
                s.focus[s.nfocus++] = (TPFocus){xstrdup(sx_atom(fc->v[0], "ctor")), atoi(sx_atom(fc->v[1], "idx"))};
            }
        } else if (!strcmp(kw, "reduce")) {
            if (s.is_lazy_cmp) {
                s.base_strat = xstrdup(sx_atom(cl->v[1], "base strategy"));
            } else {
                for (int j = 1; j < cl->n && s.nreduces < 16; j++)
                    s.reduces[s.nreduces++] = xstrdup(sx_atom(cl->v[j], "rewrite"));
            }
        } else if (!strcmp(kw, "unfold")) {
            const char *u = sx_atom(cl->v[1], "unfold");
            if (s.is_lazy_cmp) {
                if (!strcmp(u, "later")) s.unfold_earlier = false;
                else if (!strcmp(u, "earlier")) s.unfold_earlier = true;
                else die("tcalc-paper strategy %s: unfold expects later|earlier", s.name);
            } else {
                s.unfold_rw = xstrdup(u);
            }
        } else if (!strcmp(kw, "plain")) {
            for (int j = 1; j < cl->n && s.nplains < 32; j++)
                s.plains[s.nplains++] = xstrdup(sx_atom(cl->v[j], "plain"));
        } else if (!strcmp(kw, "eta")) {
            for (int j = 1; j < cl->n && s.netas < 16; j++)
                s.etas[s.netas++] = xstrdup(sx_atom(cl->v[j], "eta"));
        } else {
            die("tcalc-paper strategy %s: unknown clause '%s'", s.name, kw);
        }
    }
    map_put(&P->strat_map, s.name, P->nstrats);
    VEC_PUSH(P->strats, P->nstrats, P->scap, s);
}

static void parse_mode(TPProg *P, const Sx *x) {
    if (x->n < 3) die("tcalc-paper: malformed mode");
    TPMode m = {0};
    m.pred = xstrdup(sx_atom(x->v[1], "mode pred"));
    bool saw_out = false;
    for (int i = 2; i < x->n; i++) {
        const Sx *cl = x->v[i];
        if (tp_is_sym(cl, "export")) { m.exported = true; continue; }
        if (tp_head(cl, "in")) { m.in_arity = cl->n - 1; continue; }
        if (tp_head(cl, "out")) {
            if (saw_out) die("tcalc-paper mode %s: duplicate output declaration", m.pred);
            saw_out = true;
            m.match_via = xcalloc((size_t)cl->n, sizeof *m.match_via);
            for (int j = 1; j < cl->n; j++) {
                if (tp_is_sym(cl->v[j], ":match-via")) {
                    if (m.out_arity == 0 || j + 1 >= cl->n || m.match_via[m.out_arity - 1])
                        die("tcalc-paper mode %s: :match-via qualifies one preceding output", m.pred);
                    m.match_via[m.out_arity - 1] = sx_atom(cl->v[++j], "match-via mode");
                } else {
                    m.out_arity++;
                }
            }
            if (m.out_arity > UINT8_MAX) die("tcalc-paper mode %s: too many outputs", m.pred);
            continue;
        }
        if (tp_head(cl, "via") && cl->n == 2) { m.via_strat = xstrdup(sx_atom(cl->v[1], "strategy")); continue; }
        if (tp_head(cl, "memo") && cl->n == 3) {
            m.memo_size = atoi(sx_atom(cl->v[1], "memo size"));
            const char *mk = sx_atom(cl->v[2], "memo kind");
            if (!strcmp(mk, "epoch")) m.memo_epoch = true;
            else if (!strcmp(mk, "pure")) m.memo_epoch = false;
            else die("tcalc-paper mode %s: memo kind must be pure|epoch", m.pred);
            continue;
        }
        die("tcalc-paper mode %s: unknown option", m.pred);
    }
    if (m.via_strat && m.out_arity > 1)
        die("tcalc-paper mode %s: strategy adapter requires zero or one output", m.pred);
    map_put(&P->mode_map, m.pred, P->nmodes);
    VEC_PUSH(P->modes, P->nmodes, P->mcap, m);
}

static void write_string_file(const char *path, const char *buf, size_t len) {
    FILE *f = fopen(path, "w");
    if (!f) die("tcalc-paper: cannot write %s", path);
    if (len > 0 && fwrite(buf, 1, len, f) != len) { fclose(f); die("tcalc-paper: write failed on %s", path); }
    if (fclose(f) != 0) die("tcalc-paper: close failed on %s", path);
}

void compile_tcalc_paper(const char *input_path, const char *emit_flat_tcalc,
                         const char *emit_bindings, const char *emit_c_path,
                         const char *emit_h_path, const char *binder_rt_inc) {
    TPProg P = {0};
    P.binder = xstrdup("lam");
    P.store_mode = xstrdup("set");
    P.prefix = xstrdup("tbp_");

    char *src = tp_read_file(input_path);
    const char *p = src;
    int n_infer = 0, n_admit = 0;
    for (;;) {
        Sx *x = tp_sx_read(&p);
        if (!x) break;
        if (tp_head(x, "store") && x->n == 2) {
            P.store_mode = xstrdup(sx_atom(x->v[1], "store"));
        } else if (tp_head(x, "native-binder") && x->n == 2) {
            P.binder = xstrdup(sx_atom(x->v[1], "binder"));
        } else if (tp_head(x, "prefix") && x->n == 2) {
            P.prefix = xstrdup(sx_atom(x->v[1], "prefix"));
        } else if (tp_head(x, "signature")) {
            parse_signature(&P, x);
        } else if (tp_head(x, "notation")) {
            parse_notation(&P, x);
        } else if (tp_head(x, "store-map") && (x->n == 2 || x->n == 3)) {
            const char *mnm = sx_atom(x->v[1], "map");
            if (tp_is_store_map(&P, mnm)) die("tcalc-paper: duplicate store-map/store-set '%s'", mnm);
            TPMap m = {xstrdup(mnm), x->n == 3 && tp_is_sym(x->v[2], "epoch-on-take")};
            map_put(&P.smap_map, m.name, P.nmaps);
            VEC_PUSH(P.maps, P.nmaps, P.mapcap, m);
        } else if (tp_head(x, "store-set") && x->n == 3) {
            const char *snm = sx_atom(x->v[1], "store-set");
            const char *as = sx_atom(x->v[2], "store-set arity");
            for (const char *q = as; *q; q++)
                if (!isdigit((unsigned char)*q)) die("tcalc-paper: store-set '%s' arity must be an integer", snm);
            int ar = atoi(as);
            if (ar < 1 || ar > 16) die("tcalc-paper: store-set '%s' arity %d out of range 1..16", snm, ar);
            if (tp_is_store_map(&P, snm)) die("tcalc-paper: duplicate store-map/store-set '%s'", snm);
            TPStoreSet ss = {xstrdup(snm), ar};
            map_put(&P.sset_map, ss.name, P.nssets);
            VEC_PUSH(P.ssets, P.nssets, P.ssetcap, ss);
            TPMap m = {xstrdup(snm), false};
            map_put(&P.smap_map, m.name, P.nmaps);
            VEC_PUSH(P.maps, P.nmaps, P.mapcap, m);
        } else if (tp_head(x, "admit-step") && x->n >= 2) {
            int np = x->n - 2;
            if (np > 32) die("tcalc-paper: admit-step too many trigger patterns");
            TPAdmitStep as = {xstrdup(sx_atom(x->v[1], "admit-step rule")), NULL, np};
            if (np > 0) {
                as.pats = xmalloc((size_t)np * sizeof(Sx *));
                for (int i = 0; i < np; i++) as.pats[i] = tp_desugar_term(&P, x->v[2 + i]);
            }
            VEC_PUSH(P.asteps, P.nasteps, P.astepcap, as);
        } else if (tp_head(x, "rel-set") && x->n == 2) {
            char *nm = xstrdup(sx_atom(x->v[1], "rel-set"));
            VEC_PUSH(P.rels, P.nrels, P.relcap, nm);
        } else if (tp_head(x, "host-rel") && x->n == 3) {
            TPHostRel h = {xstrdup(sx_atom(x->v[1], "host-rel")), atoi(sx_atom(x->v[2], "arity"))};
            map_put(&P.hrel_map, h.name, P.nhrels);
            VEC_PUSH(P.hrels, P.nhrels, P.hrelcap, h);
        } else if (tp_head(x, "state-token") && x->n == 3) {
            P.state_tok_pred = xstrdup(sx_atom(x->v[1], "state-token"));
            P.state_tok_arity = atoi(sx_atom(x->v[2], "arity"));
        } else if (tp_head(x, "ignore-make") && x->n == 2 && P.nignore_makes < 16) {
            P.ignore_makes[P.nignore_makes++] = xstrdup(sx_atom(x->v[1], "ignore-make"));
        } else if (tp_head(x, "collect-pred") && (x->n == 3 || x->n == 4)) {
            TPCollect col = {xstrdup(sx_atom(x->v[1], "pred")), atoi(sx_atom(x->v[2], "arity")),
                             x->n == 4 && tp_is_sym(x->v[3], "export")};
            VEC_PUSH(P.cols, P.ncols, P.colcap, col);
        } else if (tp_head(x, "closure") && x->n == 4) {
            TPClosure cl = {xstrdup(sx_atom(x->v[1], "rule")), xstrdup(sx_atom(x->v[2], "edge")),
                            xstrdup(sx_atom(x->v[3], "dst"))};
            VEC_PUSH(P.closures, P.nclosures, P.clcap, cl);
        } else if (tp_head(x, "rewrite") && (x->n == 5 || x->n == 7) && tp_is_sym(x->v[3], "~>")) {
            TPRewrite rw = {xstrdup(sx_atom(x->v[1], "rewrite")),
                            tp_desugar_term(&P, x->v[2]),
                            tp_desugar_term(&P, x->v[4]), NULL};
            if (x->n == 7) {
                if (!tp_is_sym(x->v[5], ":when")) die("tcalc-paper rewrite %s: expected :when", rw.name);
                rw.when_pred = tp_desugar_term(&P, x->v[6]);
            }
            map_put(&P.rw_map, rw.name, P.nrws);
            VEC_PUSH(P.rws, P.nrws, P.rwcap, rw);
        } else if (tp_head(x, "equation") && x->n == 5 && tp_is_sym(x->v[3], "=")) {
            TPEq eq = {xstrdup(sx_atom(x->v[1], "equation")),
                       tp_desugar_term(&P, x->v[2]),
                       tp_desugar_term(&P, x->v[4])};
            map_put(&P.eq_map, eq.name, P.neqs);
            VEC_PUSH(P.eqs, P.neqs, P.eqcap, eq);
        } else if (tp_head(x, "infer") || tp_head(x, "admit")) {
            if (x->n < 4) die("tcalc-paper: malformed infer/admit rule");
            TPRule r = {0};
            r.name = xstrdup(sx_atom(x->v[1], "rule name"));
            r.is_admit = tp_head(x, "admit");
            int bar = -1;
            for (int i = 2; i < x->n; i++) if (tp_is_bar(x->v[i])) { bar = i; break; }
            if (bar < 0 || bar + 1 >= x->n)
                die("tcalc-paper rule %s: missing horizontal bar (---) separating premises and conclusion", r.name);
            r.nprems = bar - 2;
            if (r.nprems > 0) {
                r.prems = xmalloc((size_t)r.nprems * sizeof(Sx *));
                for (int i = 0; i < r.nprems; i++) r.prems[i] = tp_desugar_term(&P, x->v[2 + i]);
            }
            r.nconcls = x->n - (bar + 1);
            r.concls = xmalloc((size_t)r.nconcls * sizeof(Sx *));
            for (int i = 0; i < r.nconcls; i++) r.concls[i] = tp_desugar_term(&P, x->v[bar + 1 + i]);
            if (r.is_admit) n_admit++; else n_infer++;
            VEC_PUSH(P.rules, P.nrules, P.rcap, r);
        } else if (tp_head(x, "rule")) {
            Sx *rr = tp_list_new(x->n);
            for (int i = 0; i < x->n; i++)
                rr->v[i] = (i < 2) ? tp_clone(x->v[i]) : tp_desugar_term(&P, x->v[i]);
            VEC_PUSH(P.raw_rules, P.nraw, P.rawcap, rr);
        } else if (tp_head(x, "strategy")) {
            parse_strategy(&P, x);
        } else if (tp_head(x, "mode")) {
            parse_mode(&P, x);
        } else {
            die("tcalc-paper: unrecognized top-level form");
        }
    }
    free(src);

    rewrite_store_sets(&P);
    apply_admit_steps(&P);
    propagate_fresh(&P);

    /* Emit flat .tcalc into memory first (atomic output on refusal). */
    char *fbuf = NULL; size_t flen = 0;
    FILE *fo = open_memstream(&fbuf, &flen);
    if (!fo) die("tcalc-paper: open_memstream failed");
    const char *bn = strrchr(input_path, '/');
    fprintf(fo, "; Flat Transform rules lowered generically by rulec --tcalc-paper from %s\n",
            bn ? bn + 1 : input_path);
    fprintf(fo, "(store %s)\n(native-binder %s)\n", P.store_mode, P.binder);

    /* Find strategies and matching via modes. */
    bool has_wh = false, has_lc = false, has_eta = false;
    const char *uf_pred = NULL;
    for (int i = 0; i < P.nstrats; i++) {
        const TPStrat *S = &P.strats[i];
        const char *mp = NULL;
        for (int m = 0; m < P.nmodes; m++)
            if (P.modes[m].via_strat && !strcmp(P.modes[m].via_strat, S->name)) mp = P.modes[m].pred;
        if (!S->is_lazy_cmp) {
            emit_weak_head_strategy(&P, fo, S, mp);
            has_wh = true;
            if (S->unfold_rw) {
                int rwi = map_get(&P.rw_map, S->unfold_rw);
                if (rwi >= 0 && P.rws[rwi].when_pred &&
                    strcmp(P.rws[rwi].when_pred->v[0]->s, "entry") != 0)
                    uf_pred = P.rws[rwi].when_pred->v[0]->s;
            }
        } else {
            emit_lazy_compare_strategy(&P, fo, S, mp);
            has_lc = true;
            if (S->netas > 0) has_eta = true;
        }
    }

    /* Emit lowered infer & admit rules into a separate buffer first so P.needs_abs is known. */
    char *rbuf = NULL; size_t rlen = 0;
    FILE *ro = open_memstream(&rbuf, &rlen);
    if (!ro) die("tcalc-paper: open_memstream failed");
    fputs("\n; ---- Lowered inference & admission rules ----\n", ro);
    for (int i = 0; i < P.nrules; i++) lower_rule(&P, ro, &P.rules[i]);
    if (P.nraw > 0) {
        fputs("\n; ---- Authored flat rules (collectors / closures) ----\n", ro);
        for (int i = 0; i < P.nraw; i++) {
            tp_print_sx(ro, P.raw_rules[i]);
            fputc('\n', ro);
            P.emitted_flat_rules++;
        }
    }
    fclose(ro);

    if (P.needs_abs) emit_generic_abstract_rules(&P, fo);
    fwrite(rbuf, 1, rlen, fo);
    free(rbuf);
    fclose(fo);

    /* Emit matching .bindings file into memory. */
    char *bbuf = NULL; size_t blen = 0;
    FILE *bo = open_memstream(&bbuf, &blen);
    if (!bo) die("tcalc-paper: open_memstream failed");
    fprintf(bo, "; Bindings generated generically by rulec --tcalc-paper from %s\n", bn ? bn + 1 : input_path);
    fprintf(bo, "(prefix \"%s\")\n(unary \"z\" \"s\")\n", P.prefix);
    if (P.needs_abs) fputs("(bvar-pred \"is-bvar\")\n", bo);
    for (int i = 0; i < P.nmaps; i++)
        fprintf(bo, "(store-map \"%s\"%s)\n", P.maps[i].name, P.maps[i].epoch_on_take ? " epoch-on-take" : "");
    for (int i = 0; i < P.nrels; i++)
        fprintf(bo, "(rel-set \"%s\")\n", P.rels[i]);
    for (int i = 0; i < P.nhrels; i++)
        fprintf(bo, "(host-rel \"%s\" %d)\n", P.hrels[i].name, P.hrels[i].arity);
    if (uf_pred) fprintf(bo, "(forward \"%s\" 3)\n", uf_pred);
    for (int i = 0; i < P.ncols; i++)
        fprintf(bo, "(collect \"%s\" %d%s)\n", P.cols[i].pred, P.cols[i].arity, P.cols[i].exported ? " export" : "");
    for (int i = 0; i < P.nclosures; i++)
        fprintf(bo, "(closure \"%s\" \"%s\" \"%s\")\n", P.closures[i].rule, P.closures[i].edge_pred, P.closures[i].dst_rel);
    if (P.state_tok_pred)
        fprintf(bo, "(state-token \"%s\" %d)\n", P.state_tok_pred, P.state_tok_arity);
    for (int i = 0; i < P.nignore_makes; i++)
        fprintf(bo, "(ignore-make \"%s\")\n", P.ignore_makes[i]);
    /* Admission actions inferred from first (read (cmd ...)) of each admit rule. */
    for (int i = 0; i < P.nrules; i++) {
        const TPRule *R = &P.rules[i];
        if (!R->is_admit) continue;
        for (int j = 0; j < R->nprems; j++) {
            if (tp_head(R->prems[j], "read") && R->prems[j]->n >= 2 && R->prems[j]->v[1]->k == SX_LIST) {
                const Sx *cmd = R->prems[j]->v[1];
                fprintf(bo, "(action \"%s\" %d)\n", cmd->v[0]->s, cmd->n - 1);
                break;
            }
        }
    }
    if (has_wh) {
        fputs("(func \"at\" \"ended\" 2 1 dup-init)\n", bo);
        for (int m = 0; m < P.nmodes; m++) {
            if (P.modes[m].via_strat) {
                int si = map_get(&P.strat_map, P.modes[m].via_strat);
                if (si >= 0 && !P.strats[si].is_lazy_cmp) {
                    fprintf(bo, "(state \"wh-watch\" 2 \"val-%s\")\n", P.modes[m].pred);
                }
            }
        }
    }
    if (has_lc) {
        if (has_eta) {
            fputs("(func \"whole\" \"wholeres\" 2 1)\n", bo);
            fputs("(state \"whole-go\" 4 \"wholeres\")\n", bo);
        }
        fputs("(func \"compare\" \"compared\" 2 1 export)\n", bo);
        fputs("(state \"wait\" 4 \"compared\")\n", bo);
        fputs("(state \"wait-left\" 4 \"compared\")\n", bo);
        fputs("(state \"wait-right\" 4 \"compared\")\n", bo);
        fputs("(state \"meet\" 4 \"compared\")\n", bo);
        fputs("(state \"pairs\" 3 \"compared\")\n", bo);
        fputs("(state \"spine\" 7 \"compared\")\n", bo);
        fputs("(state \"along\" 8 \"compared\")\n", bo);
        fputs("(state \"differ\" 5 \"compared\")\n", bo);
    }
    if (P.needs_abs) {
        fputs("(func \"ask-lift\" \"val-lift\" 1 1)\n", bo);
        fputs("(state \"lifted-wrap\" 2 \"val-lift\")\n", bo);
        fputs("(func \"ask-abs\" \"val-abs\" 3 1)\n", bo);
    }
    for (int m = 0; m < P.nmodes; m++) {
        const TPMode *M = &P.modes[m];
        char ask_nm[128], ans_nm[128];
        tp_emit_ask_ans_names(M->pred, ask_nm, sizeof ask_nm, ans_nm, sizeof ans_nm, M->out_arity);
        int ia = M->in_arity + (M->uses_fresh ? 1 : 0);
        fprintf(bo, "(func \"%s\" \"%s\" %d %d%s)\n", ask_nm, ans_nm, ia, M->out_arity, M->exported ? " export" : "");
    }
    for (int m = 0; m < P.nmodes; m++) {
        const TPMode *M = &P.modes[m];
        if (M->memo_size <= 0) continue;
        char ask_nm[128], ans_nm[128];
        tp_emit_ask_ans_names(M->pred, ask_nm, sizeof ask_nm, ans_nm, sizeof ans_nm, M->out_arity);
        if (M->via_strat) {
            int si = map_get(&P.strat_map, M->via_strat);
            if (si >= 0 && P.strats[si].is_lazy_cmp) {
                fprintf(bo, "(memo \"compare\" %d %s)\n", M->memo_size, M->memo_epoch ? "epoch" : "pure");
                continue;
            }
        }
        fprintf(bo, "(memo \"%s\" %d %s)\n", ask_nm, M->memo_size, M->memo_epoch ? "epoch" : "pure");
    }
    fclose(bo);

    int n_authored = P.nrws + P.neqs + n_infer + n_admit + P.nraw;
    fprintf(stderr, "rulec --tcalc-paper: %d authored rules (%d rewrites, %d equations, %d infer, %d admit, %d flat) + %d strategies -> %d flat tcalc rules\n",
            n_authored, P.nrws, P.neqs, n_infer, n_admit, P.nraw, P.nstrats, P.emitted_flat_rules);

    char tmp_flat[256] = {0}, tmp_bind[256] = {0};
    const char *flat_path = emit_flat_tcalc;
    const char *bind_path = emit_bindings;
    if (emit_flat_tcalc) write_string_file(emit_flat_tcalc, fbuf, flen);
    if (emit_bindings) write_string_file(emit_bindings, bbuf, blen);

    if (emit_c_path) {
        if (!flat_path) {
            snprintf(tmp_flat, sizeof tmp_flat, "%s.flat.tcalc", emit_c_path);
            write_string_file(tmp_flat, fbuf, flen);
            flat_path = tmp_flat;
        }
        if (!bind_path) {
            snprintf(tmp_bind, sizeof tmp_bind, "%s.bindings", emit_c_path);
            write_string_file(tmp_bind, bbuf, blen);
            bind_path = tmp_bind;
        }
        const char *in_arr[1] = {flat_path};
        compile_tcalc_binder(in_arr, 1, bind_path, emit_c_path, emit_h_path, binder_rt_inc);
        if (tmp_flat[0]) remove(tmp_flat);
        if (tmp_bind[0]) remove(tmp_bind);
    }

    free(fbuf);
    free(bbuf);
}
