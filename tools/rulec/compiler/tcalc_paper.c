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
 *   - Plain Transform rules (transform ...) for collectors and transitive Datalog closures.
 *   - SEPARATE strategy, store & step-trigger declarations (never baked into the rules):
 *       (strategy Name (kind weak-head) ...)
 *       (strategy Name (kind lazy-compare) ...)
 *       (mode Pred (in ...) [(out ...)] [(via Strat)] [export] [nondet] [(memo Size pure|epoch)])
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
            if (x->n > 0 && e->k == SX_SYM && strcmp(e->s, ",") == 0)
                die("tcalc-paper: `,` is the tuple marker, not a symbol");
            VEC_PUSH(x->v, x->n, cap, e);
        }
        /* `,` is the generic-tuple marker: (, X ...) whose X is a list or a string literal is the tuple
           that a list whose first item is a list or a string literal already is, (X ...), so the two
           read alike; with a token first, (, a ...), the marker stays. */
        if (x->n >= 2 && x->v[0]->k == SX_SYM && strcmp(x->v[0]->s, ",") == 0 &&
            (x->v[1]->k == SX_LIST || x->v[1]->k == SX_STR)) {
            free(x->v[0]->s);
            free(x->v[0]);
            memmove(x->v, x->v + 1, (size_t)(x->n - 1) * sizeof *x->v);
            x->n--;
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

enum { TP_FRESH = SX_SCOPED_NAME + 1 };

static Sx *tp_clone(const Sx *x) {
    if (!x) return NULL;
    Sx *c = xcalloc(1, sizeof *c);
    c->k = x->k;
    c->n = x->n;
    if (x->k == SX_SYM || x->k == SX_STR) {
        c->s = xstrdup(x->s);
    } else if (x->k == SX_LIST && x->n > 0) {
        c->v = xmalloc((size_t)x->n * sizeof(Sx *));
        for (int i = 0; i < x->n; i++) c->v[i] = tp_clone(x->v[i]);
    }
    return c;
}

static bool tp_is_sym(const Sx *x, const char *s) { return x && x->k == SX_SYM && !strcmp(x->s, s); }
static bool tp_head(const Sx *x, const char *s) { return x && x->k == SX_LIST && x->n > 0 && tp_is_sym(x->v[0], s); }
static bool tp_is_var(const Sx *x) { return x && x->k == SX_SYM && x->s[0] == '$' && x->s[1] != '\0'; }
static bool tp_is_wild(const Sx *x) { return x && x->k == SX_SYM && x->s[0] == '$' && x->s[1] == '_'; }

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
    if (a->k == TP_FRESH) return true;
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
    const char *binder_sort;
} TPField;

typedef struct {
    char *name;
    int arity;
    char *sort;
    TPField fields[16];
    int nfields;
    bool abstractable;
    bool function;
    bool collection;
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
    bool nondet;
} TPMode;

typedef struct {
    char *name;
    bool epoch_on_take;
} TPMap;

typedef struct {
    const char *name;
    const char *predicate;
} TPFamily;

typedef struct {
    char *name;
    int arity, outputs;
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
    const char *sort, *induct, *check, *variables, *hypotheses;
} TPInduction;

typedef struct { const char *mode, *sort; } TPCongruence;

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
    int ncollections;
    TcEachCarrier *carriers; int ncarriers, carrier_cap;
    Map each_read_modes;
    bool has_each;

    TPNotation *nots; int nnots, notcap;

    TPRewrite *rws; int nrws, rwcap;
    Map rw_map;

    TPEq *eqs; int neqs, eqcap;
    Map eq_map;

    TPMode *modes; int nmodes, mcap;
    Map mode_map;
    TPFamily *families; int nfamilies, family_cap;
    Map family_map;
    TPInduction *inductions; int ninductions, induction_cap;
    TPCongruence *congruences; int ncongruences, congruence_cap;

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
    bool trace_call_ports;
    bool owned_fresh;
    int emitted_flat_rules;
    int gen_id;
} TPProg;

static bool tp_mode_has_depth(const TPProg *P, const TPMode *mode) {
    return mode->uses_fresh && !P->owned_fresh;
}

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

static const TPHostRel *tp_host_rel(const TPProg *P, const char *pred) {
    int id = map_get(&P->hrel_map, pred);
    return id < 0 ? NULL : &P->hrels[id];
}

static bool tp_is_host_rel(const TPProg *P, const char *pred) {
    return tp_host_rel(P, pred) != NULL;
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

static bool vars_in(const Sx *x, const VarSet *vs, bool wildcard) {
    if (!x) return true;
    if (tp_is_var(x)) return (wildcard && tp_is_wild(x)) || vs_has(vs, x->s);
    if (x->k == SX_LIST)
        for (int i = 1; i < x->n; i++) if (!vars_in(x->v[i], vs, wildcard)) return false;
    return true;
}

static bool vs_all_in(const Sx *x, const VarSet *vs) {
    return vars_in(x, vs, true);
}

static Sx *tp_subst_var(const Sx *x, const char *vname, const Sx *rep) {
    if (!x) return NULL;
    if (tp_is_sym(x, vname)) return tp_clone(rep);
    if (x->k == SX_LIST && x->n) {
        Sx *r = tp_list_new(x->n);
        r->v[0] = tp_clone(x->v[0]);
        if (tp_head(x, "each") && x->n >= 4 && tp_is_sym(x->v[1], vname)) {
            r->v[1] = tp_clone(x->v[1]);
            r->v[2] = tp_subst_var(x->v[2], vname, rep);
            for (int i = 3; i < x->n; i++) r->v[i] = tp_clone(x->v[i]);
            return r;
        }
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
        "space", "native-binder", "fresh-names", "prefix", "signature", "ctor", "notation",
        "store-map", "store-set", "rel-set", "host-rel", "state-token",
        "ignore-make", "collect-pred", "closure", "rewrite", "equation",
        "infer", "admit", "admit-step", "transform", "strategy", "mode",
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
    if (c && (c->collection || c->arity == arity)) return true;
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

/* A bare wildcard has no identity shared with any other written wildcard. */
static void tp_number_wildcards(TPProg *P, Sx *term) {
    if (tp_is_sym(term, "$_")) {
        char name[48];
        snprintf(name, sizeof name, "$_anonymous_%d", P->gen_id++);
        free(term->s);
        term->s = xstrdup(name);
        term->n = (int)strlen(name);
    } else if (term->k == SX_LIST) {
        for (int i = 1; i < term->n; ++i) tp_number_wildcards(P, term->v[i]);
    }
}

static Sx *tp_desugar_term(TPProg *P, const Sx *x) {
    const Sx *expanded = P->nnots ? tp_expand_notations(P, x, NULL, 0) : x;
    Sx *desugared = tp_desugar_binders(expanded, P->binder, NULL, 0);
    tp_number_wildcards(P, desugared);
    return desugared;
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
    if (!strcmp(kw, "each") && pr->n >= 4) {
        pr->v[3] = tp_rewrite_store_set_prem(P, pr->v[3], rname);
        return pr;
    }
    if ((!strcmp(kw, "with") || !strcmp(kw, "reset")) && pr->n >= 3 && map_get(&P->mode_map, kw) < 0) {
        for (int i = 2; i < pr->n; ++i)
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

static int identifier_uses(const Sx *form, const char *name) {
    if (form->k != SX_LIST) return form->s && !strcmp(form->s, name);
    int uses = 0;
    for (int i = 0; i < form->n; ++i)
        uses += identifier_uses(form->v[i], name);
    return uses;
}

static int admission_uses(const TPRule *rule, const TPAdmitStep *step, const char *name) {
    int uses = 0;
    for (int i = 0; i < step->npats; ++i) uses += identifier_uses(step->pats[i], name);
    for (int i = 0; i < rule->nprems; ++i) uses += identifier_uses(rule->prems[i], name);
    for (int i = 0; i < rule->nconcls; ++i) uses += identifier_uses(rule->concls[i], name);
    return uses;
}

static bool prem_mentions_fresh(const Sx *pr, const TPProg *P, bool *calls_pred_uses_fresh);

/* A command supplies the fields of a constructor pattern. The branch and all
 * its premises remain the same; only its incoming product is absent in C. */
typedef struct {
    const char *name;
    const char *head;
    Sx *fields[32];
    int nfields;
} TPCommandArm;

static bool command_fields(const TPProg *P, Sx *term, TPCommandArm *arm) {
    if (tp_is_var(term) && !tp_is_wild(term)) {
        if (arm->nfields == 32) return false;
        arm->fields[arm->nfields++] = term;
        return true;
    }
    if (term->k != SX_LIST || term->n < 2 || term->v[0]->k != SX_SYM) return false;
    const TPCtor *c = tp_get_ctor(P, term->v[0]->s);
    if (!c || c->arity != term->n - 1 || c->collection || c->function || !strcmp(c->name, P->binder))
        return false;
    for (int i = 1; i < term->n; ++i)
        if (!command_fields(P, term->v[i], arm)) return false;
    return true;
}

static void split_command_inputs(TPProg *P, const char *predicate) {
    const TPMode *mode = tp_get_mode(P, predicate);
    if (!mode || mode->in_arity != 1 || mode->out_arity != 1 || mode->nondet || mode->memo_size ||
        mode->via_strat || mode->uses_fresh || (mode->match_via && mode->match_via[0]) ||
        P->nraw || P->nstrats || P->nfamilies || P->ninductions || P->ncongruences || P->ncarriers)
        die("tcalc-paper: %s needs a closed deterministic constructor dispatch", predicate);
    const int original_rules = P->nrules, original_admissions = P->nasteps;
    TPCommandArm *arms = xcalloc((size_t)original_rules + 1, sizeof *arms);
    int narms = 0;
    for (int i = 0; i < original_rules; ++i) {
        TPRule rule = P->rules[i];
        if (rule.is_admit || rule.nconcls != 1 || !tp_head(rule.concls[0], predicate)) continue;
        Sx *conclusion = rule.concls[0];
        TPCommandArm *arm = &arms[narms++];
        if (conclusion->n != 3 || conclusion->v[1]->k != SX_LIST ||
            !command_fields(P, conclusion->v[1], arm))
            die("tcalc-paper: %s has a branch without a constructor product", predicate);
        arm->head = conclusion->v[1]->v[0]->s;
        for (int j = 0; j + 1 < narms; ++j)
            if (!strcmp(arms[j].head, arm->head))
                die("tcalc-paper: %s has overlapping constructor dispatch", predicate);
        char name[96];
        if (snprintf(name, sizeof name, "%s-fields-%s", predicate, arm->head) >= (int)sizeof name ||
            tp_get_mode(P, name)) die("tcalc-paper: cannot name split branch for %s", rule.name);
        arm->name = xstrdup(name);
        TPMode branch = {.pred = xstrdup(name), .in_arity = arm->nfields, .out_arity = 1,
                         .match_via = xcalloc(1, sizeof(const char *))};
        map_put(&P->mode_map, branch.pred, P->nmodes);
        VEC_PUSH(P->modes, P->nmodes, P->mcap, branch);
        Sx *fields_conclusion = tp_list_new(arm->nfields + 2);
        fields_conclusion->v[0] = tp_sym(name);
        for (int j = 0; j < arm->nfields; ++j) fields_conclusion->v[j + 1] = arm->fields[j];
        fields_conclusion->v[arm->nfields + 1] = conclusion->v[2];
        rule.name = xstrdup(name);
        rule.concls = xmalloc(sizeof *rule.concls);
        rule.concls[0] = fields_conclusion;
        VEC_PUSH(P->rules, P->nrules, P->rcap, rule);
    }
    if (!narms) die("tcalc-paper: %s has no constructor branches", predicate);

    int generated = 0;
    for (int i = 0; i < original_admissions; ++i) {
        const TPAdmitStep step = P->asteps[i];
        for (int j = 0; j < original_rules; ++j) {
            const TPRule rule = P->rules[j];
            if (strcmp(rule.name, step.rule_name)) continue;
            bool fresh_names = false, calls_fresh = false;
            for (int p = 0; p < rule.nprems; ++p)
                fresh_names |= prem_mentions_fresh(rule.prems[p], P, &calls_fresh);
            if (fresh_names) continue;
            for (int p = 0; p < rule.nprems; ++p) {
                const Sx *call = rule.prems[p];
                if (!tp_head(call, predicate) || call->n != 3 || !tp_is_var(call->v[1]) ||
                    tp_is_wild(call->v[1])) continue;
                const char *parameter = call->v[1]->s;
                int arg = -1;
                for (int a = 0; a < step.npats; ++a)
                    if (tp_is_sym(step.pats[a], parameter)) arg = a;
                if (arg < 0 || admission_uses(&rule, &step, parameter) != 2) continue;
                for (int a = 0; a < narms; ++a) {
                    const TPCommandArm *arm = &arms[a];
                    TPRule specialized = rule;
                    char name[140];
                    if (snprintf(name, sizeof name, "%s-%s", rule.name, arm->head) >= (int)sizeof name)
                        die("tcalc-paper: cannot name split command for %s", rule.name);
                    specialized.name = xstrdup(name);
                    specialized.prems = xmalloc((size_t)rule.nprems * sizeof *rule.prems);
                    memcpy(specialized.prems, rule.prems, (size_t)rule.nprems * sizeof *rule.prems);
                    Sx *direct = tp_list_new(arm->nfields + 2);
                    direct->v[0] = tp_sym(arm->name);
                    direct->v[arm->nfields + 1] = call->v[2];
                    specialized.prems[p] = direct;
                    TPAdmitStep entry = {.rule_name = specialized.name, .npats = step.npats - 1 + arm->nfields};
                    if (entry.npats > 32) die("tcalc-paper: too many split command fields");
                    entry.pats = xmalloc((size_t)entry.npats * sizeof *entry.pats);
                    int at = 0;
                    for (int k = 0; k < step.npats; ++k) {
                        if (k != arg) entry.pats[at++] = step.pats[k];
                        else for (int f = 0; f < arm->nfields; ++f) {
                            char fresh[40];
                            do snprintf(fresh, sizeof fresh, "$rc_field_%d", P->gen_id++);
                            while (admission_uses(&rule, &step, fresh));
                            direct->v[f + 1] = entry.pats[at++] = tp_sym(fresh);
                        }
                    }
                    /* apply_admit_steps owns and may replace the conclusion array. */
                    specialized.concls = xmalloc((size_t)rule.nconcls * sizeof *rule.concls);
                    memcpy(specialized.concls, rule.concls, (size_t)rule.nconcls * sizeof *rule.concls);
                    VEC_PUSH(P->rules, P->nrules, P->rcap, specialized);
                    VEC_PUSH(P->asteps, P->nasteps, P->astepcap, entry);
                    ++generated;
                }
            }
        }
    }
    free(arms);
    if (!generated) die("tcalc-paper: %s has no single-use command inputs", predicate);
}

static void apply_admit_steps(TPProg *P, bool discard_step_outputs) {
    if (P->nasteps == 0) return;
    if (tp_is_store_map(P, "step-out"))
        die("tcalc-paper: store-map name 'step-out' is reserved when (admit-step ...) is used");
    if (!discard_step_outputs) {
        TPMap sm = {xstrdup("step-out"), false};
        map_put(&P->smap_map, sm.name, P->nmaps);
        VEC_PUSH(P->maps, P->nmaps, P->mapcap, sm);
    }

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
        for (int j = 0; j < R->nprems; j++) {
            const Sx *premise = R->prems[j];
            if (!tp_head(premise, "read")) continue;
            for (int k = 1; k < premise->n; ++k) {
                const Sx *atom = premise->v[k];
                if (atom->k != SX_LIST || atom->n < 1 || atom->v[0]->k != SX_SYM ||
                    !tp_is_store_map(P, atom->v[0]->s))
                    die("tcalc-paper: admit-step rule '%s' already has an explicit (read ...) trigger", R->name);
            }
        }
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

        if (discard_step_outputs) continue;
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

static Sx *tp_depth_expr(int depth_inc, bool admission) {
    Sx *d = tp_sym(admission ? "z" : "$d_");
    for (int i = 0; i < depth_inc; i++) d = tp_list2(tp_sym("s"), d);
    return d;
}

static Sx *tp_fresh_fv(int depth_inc, bool admission) {
    return tp_list2(tp_sym("fv"), tp_list2(tp_sym("lv"), tp_depth_expr(depth_inc, admission)));
}

/* ---- flattened premise list for one infer/admit rule ---- */

enum {
    FP_CALL = 0,     /* mode judgment call (ask-P ... / ok-P ... / val-P ... out) */
    FP_STORE_READ,   /* store-map or host-rel or raw read atom */
    FP_CHECK,        /* (check ...) guard */
    FP_ABSENT,       /* (absent ...) guard */
    FP_ABS,          /* close a value returned from a fresh scope */
    FP_EMPTY
};

typedef struct {
    int kind;
    int level;
    int written_position;
    int leaf;
    const TcFreshPath *fresh;
    Sx *atom;        /* for STORE_READ / CHECK / ABSENT */
    TcPremiseCall call;
} TPPremise;

typedef struct {
    char *pvar;
    char *absvar;
} AbsSub;

typedef struct {
    bool reference;
    bool trace;
    int fresh;
    int leaves;
    const TcFreshPath *fresh_path;
    TcFreshPath **fresh_paths; int npaths, path_cap;
    TPPremise *p; int n, cap;
    Sx **takes;  int ntakes, tcap;
    Sx **head_reads; int nhr, hrcap; /* explicit (read ...) atoms on admit rules */
    AbsSub *asubs; int nas, ascap;
    VarSet authored;
    TcContextChange *scope; int nscope, scope_cap;
} TPPremises;

static void push_premise(TPPremises *fr, TPPremise premise, bool auxiliary) {
    if (fr->trace) {
        premise.fresh = fr->fresh_path;
        premise.leaf = auxiliary ? fr->leaves - 1 : fr->leaves++;
    }
    VEC_PUSH(fr->p, fr->n, fr->cap, premise);
}

static void tp_emit_ask_ans_names(const char *pred, char *ask, size_t asz, char *ans, size_t bsz, int out_ar) {
    snprintf(ask, asz, "ask-%s", pred);
    snprintf(ans, bsz, "%s-%s", out_ar == 0 ? "ok" : "val", pred);
}

static TcPremiseCall make_call(const char *predicate, int ninputs, int noutputs) {
    return (TcPremiseCall){
        .predicate = predicate,
        .inputs = ninputs ? xmalloc((size_t)ninputs * sizeof(Sx *)) : NULL,
        .ninputs = ninputs,
        .outputs = noutputs ? xmalloc((size_t)noutputs * sizeof(Sx *)) : NULL,
        .noutputs = noutputs,
    };
}

static int family_id(const TPProg *P, const Sx *atom, const char *rule) {
    const char *name = sx_atom(atom, "context family");
    int id = map_get(&P->family_map, name);
    if (id < 0) die("tcalc-paper rule %s: unknown context family %s", rule, name);
    return id;
}

static Sx *paper_apply(const char *head, int count, Sx *const *items) {
    Sx *form = tp_list_new(count + 1);
    form->v[0] = tp_sym(head);
    for (int i = 0; i < count; ++i) form->v[i + 1] = items[i];
    return form;
}

/* A persistent store lookup can answer a member call. Generate one
 * read-only entry per store relation on the same private call interface. */
static void lower_each_reads(TPProg *P, Sx *premise) {
    if (tp_head(premise, "fresh")) {
        for (int i = 2; i < premise->n; i++) lower_each_reads(P, premise->v[i]);
        return;
    }
    if ((tp_head(premise, "with") || tp_head(premise, "reset")) && premise->n >= 3 &&
        !tp_get_mode(P, premise->v[0]->s)) {
        for (int i = 2; i < premise->n; ++i) lower_each_reads(P, premise->v[i]);
        return;
    }
    if (!tp_head(premise, "each") || (premise->n != 4 && premise->n != 6)) return;
    if (tp_get_mode(P, "each") || tp_is_store_map(P, "each") || tp_is_host_rel(P, "each")) return;
    P->has_each = true;
    Sx *child = premise->v[3];
    while ((tp_head(child, "with") || tp_head(child, "reset")) && child->n == 3)
        child = child->v[2];
    if (child->k != SX_LIST || child->n != 3 || child->v[0]->k != SX_SYM ||
        !tp_is_store_map(P, child->v[0]->s)) return;
    const char *pred = child->v[0]->s;
    int index = map_get(&P->each_read_modes, pred);
    if (index < 0) {
        char name[48];
        do {
            snprintf(name, sizeof name, "@each_read_%d", P->gen_id++);
        } while (tp_get_mode(P, name) || tp_is_store_map(P, name) || tp_is_host_rel(P, name));
        TPMode mode = {.pred = xstrdup(name), .in_arity = 2};
        index = P->nmodes;
        map_put(&P->mode_map, mode.pred, index);
        map_put(&P->each_read_modes, pred, index);
        VEC_PUSH(P->modes, P->nmodes, P->mcap, mode);
        Sx *ports[] = {tp_sym("$key"), tp_sym("$entry")};
        TPRule rule = {.name = mode.pred, .nprems = 1, .nconcls = 1};
        rule.prems = xmalloc(sizeof *rule.prems);
        rule.concls = xmalloc(sizeof *rule.concls);
        rule.prems[0] = paper_apply(pred, 2, ports);
        rule.concls[0] = paper_apply(mode.pred, 2, ports);
        VEC_PUSH(P->rules, P->nrules, P->rcap, rule);
    }
    child->v[0] = tp_sym(P->modes[index].pred);
}

/* An authored collection denotes one variadic term on the reference step.
 * The native carrier uses a constructor over a cons spine so its arity does
 * not grow with the number of members. The provider owns set canonicalization. */
static const char collection_cell[] = "@collection-cell";
static const char collection_end[] = "@collection-end";

static Sx *pack_collection_term(TPProg *P, const Sx *term) {
    const Sx *head = term->k == SX_LIST && term->n ? term->v[0] : term;
    if (head->k == SX_SYM) {
        if (tp_is_sym(head, collection_cell) || tp_is_sym(head, collection_end))
            die("tcalc-paper: %s belongs to the collection carrier", head->s);
        const TPCtor *ctor = tp_get_ctor(P, head->s);
        if (ctor && ctor->collection) {
            Sx *members = tp_sym(collection_end);
            for (int i = term->k == SX_LIST ? term->n - 1 : 0; i > 0; i--)
                members = paper_apply(collection_cell, 2,
                    (Sx *[]){pack_collection_term(P, term->v[i]), members});
            return paper_apply(ctor->name, 1, &members);
        }
    }
    if (term->k != SX_LIST) return tp_clone(term);
    Sx *out = tp_list_new(term->n);
    for (int i = 0; i < term->n; i++)
        out->v[i] = i == 0 && head->k == SX_SYM ? tp_clone(head) : pack_collection_term(P, term->v[i]);
    return out;
}

static Sx **pack_collection_fields(TPProg *P, Sx *const *fields, int count, bool atoms) {
    if (!count) return NULL;
    Sx **out = xmalloc((size_t)count * sizeof *out);
    for (int i = 0; i < count; i++) {
        const Sx *src = fields[i];
        if (!atoms || src->k != SX_LIST) {
            out[i] = atoms ? tp_clone(src) : pack_collection_term(P, src);
            continue;
        }
        out[i] = tp_list_new(src->n);
        for (int j = 0; j < src->n; j++)
            out[i]->v[j] = j == 0 ? tp_clone(src->v[j]) : pack_collection_term(P, src->v[j]);
    }
    return out;
}

static TcPremiseCall pack_collection_call(TPProg *P, TcPremiseCall call) {
    call.inputs = pack_collection_fields(P, call.inputs, call.ninputs, false);
    call.outputs = pack_collection_fields(P, call.outputs, call.noutputs, false);
    if (call.kind == TC_PREMISE_EACH) call.collection = pack_collection_term(P, call.collection);
    if (call.nscopes) {
        TcContextChange *scopes = xmalloc((size_t)call.nscopes * sizeof *scopes);
        for (int i = 0; i < call.nscopes; i++) {
            scopes[i] = call.scopes[i];
            scopes[i].inputs = pack_collection_fields(P, scopes[i].inputs, scopes[i].ninputs, false);
            scopes[i].outputs = pack_collection_fields(P, scopes[i].outputs, scopes[i].noutputs, false);
        }
        call.scopes = scopes;
    }
    return call;
}

static TcPremisedRule *pack_collection_plans(TPProg *P, TcPremisedRule *plans) {
    if (!P->ncollections || !P->nrules) return plans;
    TcPremisedRule *out = xmalloc((size_t)P->nrules * sizeof *out);
    for (int i = 0; i < P->nrules; i++) {
        TcPremisedRule rule = plans[i];
        rule.conclusion = pack_collection_call(P, rule.conclusion);
        if (rule.ncalls) {
            rule.calls = xmalloc((size_t)rule.ncalls * sizeof *rule.calls);
            for (int j = 0; j < rule.ncalls; j++)
                rule.calls[j] = pack_collection_call(P, plans[i].calls[j]);
        }
        rule.takes = pack_collection_fields(P, rule.takes, rule.ntakes, true);
        rule.reads = pack_collection_fields(P, rule.reads, rule.nreads, true);
        rule.checks = pack_collection_fields(P, rule.checks, rule.nchecks, true);
        rule.absents = pack_collection_fields(P, rule.absents, rule.nabsents, true);
        rule.makes = pack_collection_fields(P, rule.makes, rule.nmakes, true);
        out[i] = rule;
    }
    return out;
}

static char *pack_collection_helpers(TPProg *P, char *source) {
    if (!P->ncollections) return source;
    char *result = NULL;
    size_t size = 0;
    FILE *stream = open_memstream(&result, &size);
    if (!stream) die("tcalc-paper: open_memstream failed");
    const char *cursor = source;
    Sx *form;
    while ((form = tp_sx_read(&cursor))) {
        if (tp_head(form, "transform")) {
            for (int i = 2; i < form->n; i++) {
                Sx *part = form->v[i];
                if (part->k != SX_LIST || part->n < 2) continue;
                Sx **atoms = pack_collection_fields(P, part->v + 1, part->n - 1, true);
                for (int j = 1; j < part->n; j++) part->v[j] = atoms[j - 1];
                free(atoms);
            }
        }
        tp_print_sx(stream, form);
        fputc('\n', stream);
    }
    if (fclose(stream)) die("tcalc-paper: could not write native collection helper rules");
    return result;
}

static void check_derived_mode(TPProg *P, const char *feature, const char *name, int inputs, int outputs) {
    const TPMode *mode = tp_get_mode(P, name);
    if (!mode || mode->in_arity != inputs || mode->out_arity != outputs)
        die("tcalc-paper: %s needs %s with %d inputs and %d outputs", feature, name, inputs, outputs);
}

/* Constructor induction on an ordinary sorted signature. A case receives
 * the motive at that constructor and the recursive fields it can cite.
 * The matching hypothesis for each such field is bound around that case. */
static void expand_inductions(TPProg *P) {
    for (int i = 0; i < P->ninductions; ++i) {
        const TPInduction *decl = &P->inductions[i];
        check_derived_mode(P, "induction", decl->induct, 2, 1);
        check_derived_mode(P, "induction", decl->check, 2, 1);
        const char *variables = P->families[family_id(P, tp_sym(decl->variables), decl->sort)].predicate;
        const char *hypotheses = P->families[family_id(P, tp_sym(decl->hypotheses), decl->sort)].predicate;
        check_derived_mode(P, "induction", variables, 1, 1);
        check_derived_mode(P, "induction", hypotheses, 1, 1);
        char name[192];
        snprintf(name, sizeof name, "%s/%s", decl->induct, decl->sort);
        TPRule rule = {.name = xstrdup(name)};
        Sx *cases = tp_sym("end");
        int capacity = 0;
        for (int j = P->nctors; j > 0; --j) {
            const TPCtor *ctor = &P->ctors[j - 1];
            if (ctor->function || !ctor->sort || strcmp(ctor->sort, decl->sort)) continue;
            if (ctor->nfields != ctor->arity)
                die("tcalc-paper: induction constructor %s needs the sorts of its fields", ctor->name);
            Sx *fields[16];
            Sx *recursive = tp_sym("nil");
            for (int k = ctor->arity; k > 0; --k) {
                if (ctor->fields[k - 1].is_bind)
                    die("tcalc-paper: induction constructor %s needs an induction principle for its open field", ctor->name);
                char field[48];
                snprintf(field, sizeof field, "$induction_field_%d_%d", j, k - 1);
                fields[k - 1] = tp_sym(field);
                if (!strcmp(ctor->fields[k - 1].sort, decl->sort))
                    recursive = paper_apply("cell", 2, (Sx *[]){fields[k - 1], recursive});
            }
            Sx *term = ctor->arity ? paper_apply(ctor->name, ctor->arity, fields) : tp_sym(ctor->name);
            Sx *goal = paper_apply("@apply", 2, (Sx *[]){tp_sym("$induction_motive"), term});
            char certificate[48];
            snprintf(certificate, sizeof certificate, "$induction_case_%d", j);
            Sx *result = tp_sym(certificate);
            Sx *premise = paper_apply(decl->check, 3, (Sx *[]){goal, recursive, result});
            for (int k = ctor->arity; k > 0; --k) {
                const TPField *field = &ctor->fields[k - 1];
                Sx *x = fields[k - 1];
                if (!strcmp(field->sort, decl->sort)) {
                    Sx *hypothesis = paper_apply("@apply", 2, (Sx *[]){tp_sym("$induction_motive"), x});
                    Sx *assumption = paper_apply(decl->hypotheses, 2, (Sx *[]){x, hypothesis});
                    premise = paper_apply("with", 2, (Sx *[]){assumption, premise});
                }
                Sx *variable = paper_apply(decl->variables, 2, (Sx *[]){x, tp_sym(field->sort)});
                premise = paper_apply("with", 2, (Sx *[]){variable, premise});
            }
            for (int k = ctor->arity; k > 0; --k)
                premise = paper_apply("fresh", 2, (Sx *[]){fields[k - 1], premise});
            cases = paper_apply("case", 3, (Sx *[]){tp_sym(ctor->name), result, cases});
            VEC_PUSH(rule.prems, rule.nprems, capacity, premise);
        }
        if (!rule.nprems) die("tcalc-paper: induction over %s needs constructors", decl->sort);
        for (int j = 0; j < rule.nprems / 2; ++j) {
            Sx *premise = rule.prems[j];
            rule.prems[j] = rule.prems[rule.nprems - 1 - j];
            rule.prems[rule.nprems - 1 - j] = premise;
        }
        Sx *motive = tp_list2(tp_sym(P->binder),
            paper_apply("@apply", 2, (Sx *[]){tp_sym("$induction_motive"), tp_sym("^0")}));
        Sx *proof = paper_apply("induction", 1, (Sx *[]){cases});
        rule.concls = xmalloc(sizeof *rule.concls);
        rule.concls[0] = paper_apply(decl->induct, 3, (Sx *[]){tp_sym(decl->sort), motive, proof});
        rule.nconcls = 1;
        VEC_PUSH(P->rules, P->nrules, P->rcap, rule);
    }
}

static Sx *focus_binder(TPProg *P, const char *variable) {
    return tp_list2(tp_sym(P->binder), paper_apply("@apply", 2, (Sx *[]){tp_sym(variable), tp_sym("^0")}));
}

/* A generated rule changes one field of a constructor. Its premise
 * carries the original citation and its return records that field. */
static void expand_congruences(TPProg *P) {
    for (int i = 0; i < P->ncongruences; ++i) {
        const TPCongruence *decl = &P->congruences[i];
        check_derived_mode(P, "congruence", decl->mode, 3, 1);
        bool declared = false;
        for (int j = 0; j < P->nctors; ++j) {
            const TPCtor *ctor = &P->ctors[j];
            if (!ctor->sort || strcmp(ctor->sort, decl->sort)) continue;
            declared = true;
            if (ctor->nfields != ctor->arity)
                die("tcalc-paper: congruence constructor %s needs declared fields", ctor->name);
            for (int port = 0; port < ctor->arity; ++port) {
                char label[256], index[32];
                snprintf(label, sizeof label, "%s/%s/%d", decl->mode, ctor->name, port);
                snprintf(index, sizeof index, "%d", port);
                Sx *left[16], *right[16];
                for (int k = 0; k < ctor->arity; ++k) {
                    char name[40];
                    snprintf(name, sizeof name, "$focus_sibling_%d", k);
                    left[k] = right[k] = tp_sym(name);
                }
                bool bind = ctor->fields[port].is_bind;
                Sx *a = tp_sym("$focus_before"), *b = tp_sym("$focus_after"), *proof = tp_sym("$focus_proof");
                Sx *key = tp_sym("$focus_citation"), *x = tp_sym("$focus_name");
                left[port] = bind ? focus_binder(P, a->s) : a;
                right[port] = bind ? focus_binder(P, b->s) : b;
                Sx *premise;
                Sx *witness = proof;
                if (bind) {
                    Sx *aa = paper_apply("@apply", 2, (Sx *[]){a, x});
                    Sx *bb = paper_apply("@apply", 2, (Sx *[]){b, x});
                    Sx *pp = paper_apply("@apply", 2, (Sx *[]){proof, x});
                    premise = paper_apply(decl->mode, 4, (Sx *[]){key, aa, bb, pp});
                    premise = paper_apply("fresh", 2, (Sx *[]){x, premise});
                    witness = focus_binder(P, proof->s);
                } else premise = paper_apply(decl->mode, 4, (Sx *[]){key, a, b, proof});
                Sx *result = paper_apply("congruence", 3, (Sx *[]){tp_sym(ctor->name), tp_sym(index), witness});
                Sx *lhs = paper_apply(ctor->name, ctor->arity, left);
                Sx *rhs = paper_apply(ctor->name, ctor->arity, right);
                TPRule rule = {.name = xstrdup(label), .nprems = 1, .nconcls = 1};
                rule.prems = xmalloc(sizeof *rule.prems);
                rule.prems[0] = premise;
                rule.concls = xmalloc(sizeof *rule.concls);
                rule.concls[0] = paper_apply(decl->mode, 4, (Sx *[]){key, lhs, rhs, result});
                VEC_PUSH(P->rules, P->nrules, P->rcap, rule);
            }
        }
        if (!declared) die("tcalc-paper: congruence for undeclared sort %s", decl->sort);
    }
}

static int *family_list(const TPProg *P, const Sx *list, const char *rule) {
    if (list->k != SX_LIST) die("tcalc-paper rule %s: expected a list of context families", rule);
    int *families = list->n ? xmalloc((size_t)list->n * sizeof *families) : NULL;
    for (int i = 0; i < list->n; ++i) families[i] = family_id(P, list->v[i], rule);
    return families;
}

static void copy_premise_scope(TcPremiseCall *call, const TPPremises *fr) {
    if (!fr->nscope) return;
    call->nscopes = fr->nscope;
    size_t bytes = (size_t)call->nscopes * sizeof *call->scopes;
    call->scopes = xmalloc(bytes);
    memcpy(call->scopes, fr->scope, bytes);
}

/* An assumption is a ground instance of the judgment named by its family.
 * Its output fields are inputs to the scope change, not bindings. */
static TcContextChange scope_assumption(TPProg *P, const TPPremises *fr,
                                        const Sx *atom, const char *rule) {
    if (atom->k != SX_LIST || atom->n < 1)
        die("tcalc-paper rule %s: expected (Family inputs ... outputs ...)", rule);
    int family = family_id(P, atom->v[0], rule);
    const TPMode *mode = tp_get_mode(P, P->families[family].predicate);
    if (atom->n != 1 + mode->in_arity + mode->out_arity)
        die("tcalc-paper rule %s: family %s expects %d inputs and %d outputs",
            rule, P->families[family].name, mode->in_arity, mode->out_arity);
    TcContextChange change = {.predicate = mode->pred, .family = family, .level = fr->fresh,
        .ninputs = mode->in_arity, .noutputs = mode->out_arity};
    TcPremiseCall terms = make_call(mode->pred, mode->in_arity, mode->out_arity);
    change.inputs = terms.inputs;
    change.outputs = terms.outputs;
    for (int i = 1; i < atom->n; ++i) {
        Sx *value = tp_clone(atom->v[i]);
        for (int j = 0; j < fr->nas; ++j)
            value = tp_subst_lam_abs(value, P->binder, fr->asubs[j].pvar, fr->asubs[j].absvar);
        if (i <= change.ninputs) change.inputs[i - 1] = value;
        else change.outputs[i - change.ninputs - 1] = value;
    }
    return change;
}

static TcEachCarrier each_carrier(const TPProg *P, const Sx *premise, const char *rule) {
    if (premise->n == 4 && P->ncarriers == 1) return P->carriers[0];
    if (premise->n == 6 && tp_is_sym(premise->v[4], ":carrier")) {
        const char *name = sx_atom(premise->v[5], "each carrier");
        for (int i = 0; i < P->ncarriers; i++)
            if (!strcmp(P->carriers[i].head, name)) return P->carriers[i];
        die("tcalc-paper rule %s: unknown each carrier %s", rule, name);
    }
    die("tcalc-paper rule %s: each needs one signature carrier or :carrier HEAD", rule);
    abort();
}

static int owned_fresh_slot(const Sx *term) {
    if (!tp_head(term, "fv") || term->n != 2) return -1;
    const Sx *level = term->v[1];
    if (!tp_head(level, "lv") || level->n != 2 || level->v[1]->k != SX_SCOPED_NAME) return -1;
    return level->v[1]->n;
}

/* A reply first supplies an open value. Closing its named parameters in
 * reverse order gives the same binding vector as a lexical pattern. */
static TcPremiseCall close_reply_spine(const TPProg *P, const Sx *pattern, Sx *raw, const char *rule) {
    int arity = pattern->n - 2;
    TcPremiseCall close = make_call("abs", arity + 1, 1);
    close.kind = TC_PREMISE_CLOSE;
    Sx *body = tp_list_new(pattern->n);
    body->v[0] = tp_clone(pattern->v[0]);
    body->v[1] = tp_clone(pattern->v[1]);
    for (int i = 0; i < arity; ++i) {
        const Sx *name = pattern->v[i + 2];
        int slot = owned_fresh_slot(name);
        if (slot < 0)
            die("tcalc-paper rule %s: a reply abstraction requires a fresh name at each position", rule);
        for (int j = 0; j < i; ++j)
            if (owned_fresh_slot(close.inputs[j]) == slot)
                die("tcalc-paper rule %s: a reply abstraction repeats a fresh name", rule);
        close.inputs[i] = tp_clone(name);
        char index[32];
        snprintf(index, sizeof index, "^%d", arity - i - 1);
        body->v[i + 2] = tp_sym(index);
    }
    close.inputs[arity] = raw;
    for (int i = 0; i < arity; ++i) body = tp_list2(tp_sym(P->binder), body);
    close.outputs[0] = body;
    return close;
}

/* Prepare the terms at a premise's input and return positions. */
static void prepare_premise(TPProg *P, TPPremises *fr, const Sx *pr, int depth_inc,
                            bool is_admit, const VarSet *head_vars, const char *rname) {
    if (pr->k != SX_LIST || pr->n < 1 || pr->v[0]->k != SX_SYM)
        die("tcalc-paper rule %s: malformed premise", rname);
    const char *kw = pr->v[0]->s;
    if (!strcmp(kw, "fresh")) {
        if (pr->n < 3 || !tp_is_var(pr->v[1]))
            die("tcalc-paper rule %s: (fresh $x P...) expects a variable and premise(s)", rname);
        const char *xv = pr->v[1]->s;
        Sx *fv;
        const TcFreshPath *outer = fr->fresh_path;
        if (fr->reference) {
            fv = xcalloc(1, sizeof *fv);
            fv->k = TP_FRESH;
            fv->n = fr->fresh++;
        } else if (P->nfamilies || P->owned_fresh) {
            Sx *name = xcalloc(1, sizeof *name);
            name->k = SX_SCOPED_NAME;
            name->n = fr->fresh++;
            if (fr->trace) {
                TcFreshPath *path = xmalloc(sizeof *path);
                *path = (TcFreshPath){.outer = outer, .slot = name->n};
                VEC_PUSH(fr->fresh_paths, fr->npaths, fr->path_cap, path);
                fr->fresh_path = path;
            }
            fv = tp_list2(tp_sym("fv"), tp_list2(tp_sym("lv"), name));
        } else {
            fv = tp_fresh_fv(depth_inc, is_admit);
        }
        for (int i = 2; i < pr->n; i++) {
            Sx *sub = tp_subst_var(pr->v[i], xv, fv);
            prepare_premise(P, fr, sub, depth_inc + 1, is_admit, head_vars, rname);
        }
        fr->fresh_path = outer;
        return;
    }
    bool declared = tp_get_mode(P, kw) || tp_is_store_map(P, kw) || tp_is_host_rel(P, kw);
    if (!declared && !strcmp(kw, "each")) {
        if ((pr->n != 4 && pr->n != 6) || !tp_is_var(pr->v[1]) || tp_is_wild(pr->v[1]))
            die("tcalc-paper rule %s: (each $member collection premise [:carrier HEAD])", rname);
        TcEachCarrier carrier = each_carrier(P, pr, rname);
        const Sx *leaf = pr->v[3];
        while ((tp_head(leaf, "with") || tp_head(leaf, "reset")) && leaf->n == 3)
            leaf = leaf->v[2];
        if (leaf->k != SX_LIST || !leaf->n || leaf->v[0]->k != SX_SYM ||
            !tp_get_mode(P, leaf->v[0]->s))
            die("tcalc-paper rule %s: each member must call a judgment", rname);

        char name[48];
        do {
            snprintf(name, sizeof name, "$each_member_%d", P->gen_id++);
        } while (vs_has(&fr->authored, name));
        Sx *member = tp_sym(name);
        Sx *child = tp_subst_var(pr->v[3], pr->v[1]->s, member);
        int first = fr->n;
        prepare_premise(P, fr, child, depth_inc, is_admit, head_vars, rname);
        if (fr->n != first + 1 || fr->p[first].kind != FP_CALL)
            die("tcalc-paper rule %s: each member needs one direct call with fixed return patterns", rname);
        TcPremiseCall *call = &fr->p[first].call;
        call->kind = TC_PREMISE_EACH;
        call->carrier = carrier;
        call->member = member;
        call->collection = tp_clone(pr->v[2]);
        for (int i = 0; i < fr->nas; i++)
            call->collection = tp_subst_lam_abs(call->collection, P->binder, fr->asubs[i].pvar, fr->asubs[i].absvar);
        return;
    }
    if (!declared && (!strcmp(kw, "with") || !strcmp(kw, "reset"))) {
        if (pr->n < 3) die("tcalc-paper rule %s: %s expects a scope and one or more premises", rname, kw);
        TcContextChange change = {0};
        if (!strcmp(kw, "with")) change = scope_assumption(P, fr, pr->v[1], rname);
        else {
            change.families = family_list(P, pr->v[1], rname);
            change.nfamilies = pr->v[1]->n;
        }
        bool changes_context = change.predicate || change.nfamilies;
        if (changes_context) VEC_PUSH(fr->scope, fr->nscope, fr->scope_cap, change);
        for (int i = 2; i < pr->n; ++i)
            prepare_premise(P, fr, pr->v[i], depth_inc, is_admit, head_vars, rname);
        if (changes_context) --fr->nscope;
        return;
    }
    if (!declared && !strcmp(kw, "empty")) {
        if (pr->n != 2) die("tcalc-paper rule %s: expected (empty (Family ...))", rname);
        TcPremiseCall test = {.kind = TC_PREMISE_EMPTY,
            .families = family_list(P, pr->v[1], rname), .nfamilies = pr->v[1]->n};
        if (!test.nfamilies && !fr->nscope) {
            if (fr->trace) ++fr->leaves;
            return;
        }
        copy_premise_scope(&test, fr);
        TPPremise fp = {.kind = FP_EMPTY, .call = test};
        push_premise(fr, fp, false);
        return;
    }
    if (fr->nscope && strcmp(kw, "check") && !tp_get_mode(P, kw))
        die("tcalc-paper rule %s: this scoped premise needs a judgment or a builtin guard", rname);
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
                TPPremise fp = {.kind = FP_STORE_READ, .level = fr->fresh, .atom = tp_clone(pr->v[i])};
                push_premise(fr, fp, false);
            }
        }
        return;
    }
    if (!strcmp(kw, "check")) {
        for (int i = 1; i < pr->n; i++) {
            const Sx *condition = pr->v[i];
            bool builtin = tp_head(condition, "=") || tp_head(condition, "/=") ||
                tp_head(condition, "<") || tp_head(condition, "<=");
            const TPHostRel *host = !builtin && condition->k == SX_LIST && condition->n && condition->v[0]->k == SX_SYM
                ? tp_host_rel(P, condition->v[0]->s) : NULL;
            if (host && (host->outputs || condition->n != host->arity + 1))
                die("tcalc-paper rule %s: check %s requires %d inputs and no returns", rname, host->name, host->arity);
            Sx *guard = tp_clone(condition);
            for (int s = 0; s < fr->nas; s++)
                guard = tp_subst_lam_abs(guard, P->binder, fr->asubs[s].pvar, fr->asubs[s].absvar);
            TPPremise fp = {.kind = host ? FP_STORE_READ : FP_CHECK,
                .level = fr->fresh, .atom = guard};
            if (fr->nscope) {
                if (!builtin) die("tcalc-paper rule %s: expected a builtin check in this scope", rname);
                fp.call = (TcPremiseCall){.kind = TC_PREMISE_CHECK, .guard = fp.atom};
                copy_premise_scope(&fp.call, fr);
            }
            push_premise(fr, fp, false);
        }
        return;
    }
    if (!strcmp(kw, "absent")) {
        for (int i = 1; i < pr->n; i++) {
            TPPremise fp = {.kind = FP_ABSENT, .level = fr->fresh, .atom = tp_clone(pr->v[i])};
            push_premise(fr, fp, false);
        }
        return;
    }
    if (tp_is_store_map(P, kw) || tp_is_host_rel(P, kw)) {
        TPPremise fp = {.kind = FP_STORE_READ, .level = fr->fresh, .atom = tp_clone(pr)};
        push_premise(fr, fp, false);
        return;
    }
    TPMode *M = tp_get_mode(P, kw);
    if (!M) die("tcalc-paper rule %s: unknown premise predicate '%s' (missing mode or store-map declaration)", rname, kw);
    if (pr->n - 1 != M->in_arity + M->out_arity)
        die("tcalc-paper rule %s: predicate '%s' expects %d args, got %d",
            rname, kw, M->in_arity + M->out_arity, pr->n - 1);

    /* Apply any earlier abstract substitutions to input args. */
    int extra_d = tp_mode_has_depth(P, M) && !fr->reference ? 1 : 0;
    TcPremiseCall call = make_call(M->pred, extra_d + M->in_arity, M->out_arity);
    copy_premise_scope(&call, fr);
    if (extra_d) call.inputs[0] = tp_depth_expr(depth_inc, is_admit);
    for (int i = 0; i < M->in_arity; i++) {
        Sx *a = tp_clone(pr->v[1 + i]);
        for (int s = 0; s < fr->nas; s++)
            a = tp_subst_lam_abs(a, P->binder, fr->asubs[s].pvar, fr->asubs[s].absvar);
        call.inputs[extra_d + i] = a;
    }

    TPPremise fp = {.kind = FP_CALL, .level = fr->fresh, .call = call};
    push_premise(fr, fp, false);

    int first_abstraction = fr->nas;
    for (int i = 0; i < M->out_arity; i++) {
        const Sx *op = pr->v[1 + M->in_arity + i];
        const char *normalizer = M->match_via[i];
        Sx **out = &call.outputs[i];
        if (fr->reference && tp_head(op, "@apply") && op->n >= 3 && op->v[2]->k == TP_FRESH) {
            *out = tp_clone(op);
            continue;
        }
        if (!fr->reference && depth_inc > 0 && tp_head(op, "@apply") && op->n > 3 &&
            tp_is_var(op->v[1]) && !tp_is_wild(op->v[1])) {
            char raw[64];
            snprintf(raw, sizeof raw, "$raw_%d", P->gen_id++);
            *out = tp_sym(raw);
            TcPremiseCall close = close_reply_spine(P, op, *out, rname);
            TPPremise afp = {.kind = FP_ABS, .call = close};
            push_premise(fr, afp, true);
            continue;
        }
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
            TcPremiseCall close = make_call("abs", 2, 1);
            close.kind = TC_PREMISE_CLOSE;
            close.inputs[0] = tp_clone(op->v[2]);
            close.inputs[1] = *out;
            close.outputs[0] = tp_sym(abstracted);
            TPPremise afp = {.kind = FP_ABS, .call = close};
            push_premise(fr, afp, true);
        } else if (normalizer && !tp_is_var(op)) {
            TPMode *WM = tp_get_mode(P, normalizer);
            if (!WM || WM->in_arity != 1 || WM->out_arity != 1 || WM->uses_fresh)
                die("tcalc-paper mode %s: :match-via '%s' must be a unary 1-in 1-out mode", M->pred, normalizer);
            char mv_v[64];
            snprintf(mv_v, sizeof mv_v, "$mv_%d", P->gen_id++);
            *out = tp_sym(mv_v);
            TcPremiseCall match = make_call(WM->pred, 1, 1);
            match.inputs[0] = *out;
            match.outputs[0] = tp_clone(op);
            TPPremise wfp = {.kind = FP_CALL, .level = fr->fresh, .call = match};
            push_premise(fr, wfp, true);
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
    fprintf(o, "(transform %s", name);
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
    if (c->collection)
        die("tcalc-paper: a strategy constructor pattern needs fixed arity (%s)", c->name);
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

/* A stopped head's folded answer is a property of the strategy. Only
 * the declared unfold head consults the live definition map. */
static void emit_strategy_entry(TPProg *P, FILE *o, const TPCtor *unfold) {
    fputs("(transform strategy-entry/folded (read (ask-strategy-entry $h))", o);
    if (unfold) {
        fputs(" (check (/= $h ", o);
        emit_ctor_pat(o, unfold, "_folded", false, P->binder);
        fputs("))", o);
    }
    fputs(" (make (strategy-entry $h none)))\n", o);
    P->emitted_flat_rules++;
    if (unfold) {
        fputs("(transform strategy-entry/lookup (read (ask-strategy-entry ", o);
        emit_ctor_pat(o, unfold, "decl", false, P->binder);
        fputs(") (entry ", o);
        emit_ctor_pat(o, unfold, "decl", false, P->binder);
        fputs(" $answer)) (make (strategy-entry ", o);
        emit_ctor_pat(o, unfold, "decl", false, P->binder);
        fputs(" $answer)))\n", o);
        P->emitted_flat_rules++;
    }
}

static void emit_weak_head_strategy(TPProg *P, FILE *o, const TPStrat *S, const char *mode_pred) {
    fprintf(o, "\n; ---- Derived weak-head CEK machine (strategy %s) ----\n", S->name);
    /* 1. Oriented rewrites inside CekReduce */
    for (int i = 0; i < S->nreduces; i++) {
        int rwi = map_get(&P->rw_map, S->reduces[i]);
        if (rwi < 0) die("tcalc-paper strategy %s: unknown rewrite '%s'", S->name, S->reduces[i]);
        const TPRewrite *rw = &P->rws[rwi];
        fprintf(o, "(transform %s (read (at $r (CekReduce ", rw->name);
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
        fprintf(o, "(transform %s/cekVal (read (at $r (CekEval ", c->name);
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
        fprintf(o, "(transform %s/cekFocus (read (at $r (CekEval (%s $f $x) $k))) "
                   "(make (at $r (CekEval $f (CekFrame_%s $x $k)))))\n",
                c->name, c->name, c->name);
        fprintf(o, "(transform %s/cekFinish (read (at $r (CekApply $v (CekFrame_%s $x $k)))) "
                   "(make (at $r (CekReduce (%s $v $x) $k))))\n",
                c->name, c->name, c->name);
        P->emitted_flat_rules += 2;
        /* Unmatched head at CekReduce -> stuck */
        fprintf(o, "(transform end/%s/unmatched (read (at $r (CekReduce (%s $h $x) $k)))", c->name, c->name);
        for (int j = 0; j < S->nreduces; j++) {
            const TPRewrite *rw = &P->rws[map_get(&P->rw_map, S->reduces[j])];
            if (rw->lhs->k == SX_LIST && rw->lhs->n == 3 && tp_is_sym(rw->lhs->v[0], c->name) &&
                rw->lhs->v[1]->k == SX_LIST && rw->lhs->v[1]->v[0]->k == SX_SYM) {
                const char *hd = rw->lhs->v[1]->v[0]->s;
                const TPCtor *hc = tp_get_ctor(P, hd);
                if (!hc) die("tcalc-paper: unknown head ctor '%s' in rewrite '%s'", hd, rw->name);
                if (hc->collection)
                    die("tcalc-paper: an unmatched-head strategy guard needs fixed arity (%s)", hd);
                fprintf(o, " (check (/= $h (%s", hd);
                for (int a = 0; a < hc->arity; a++) fprintf(o, " $_u%d_%d", j, a);
                fputs(")))", o);
            }
        }
        fprintf(o, " (make (ended $r (stuck $h (CekFrame_%s $x $k))) (ask-strategy-entry $h)))\n", c->name);
        P->emitted_flat_rules++;
    }
    /* 4. Halt & done */
    fputs("(transform cek/halt (read (at $r (CekApply $v CekHalt))) (make (at $r (CekDone $v))))\n", o);
    fputs("(transform cek/done (read (at $r (CekDone $v))) (make (ended $r (done $v))))\n", o);
    P->emitted_flat_rules += 2;
    /* 5. Stuck heads */
    const TPRewrite *uf = S->unfold_rw ? &P->rws[map_get(&P->rw_map, S->unfold_rw)] : NULL;
    const char *uf_head = !uf ? NULL : uf->lhs->k == SX_SYM ? uf->lhs->s :
        uf->lhs->k == SX_LIST && uf->lhs->n && uf->lhs->v[0]->k == SX_SYM ? uf->lhs->v[0]->s : NULL;
    emit_strategy_entry(P, o, uf_head ? tp_get_ctor(P, uf_head) : NULL);
    for (int i = 0; i < S->nstuck; i++) {
        const char *st = S->stuck[i];
        fprintf(o, "(transform end/%s (read (at $r (CekEval (%s $x) $k))) "
                   "(make (ended $r (stuck (%s $x) $k)) (ask-strategy-entry (%s $x))))\n", st, st, st, st);
        P->emitted_flat_rules++;
    }
    /* 6. Unfold forward publication rule (skipped when Unfold already reads entry directly) */
    if (uf && uf->when_pred && uf->when_pred->k == SX_LIST && uf->when_pred->n == 3 &&
        strcmp(uf->when_pred->v[0]->s, "entry") != 0) {
        const char *wp = uf->when_pred->v[0]->s;
        fprintf(o, "(transform %s (read (%s $rk ", uf->name, wp);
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
        fprintf(o, "(transform %s/start (read (ask-%s $m)) "
                   "(make (wh-watch $m (CekEval $m CekHalt)) (at (CekEval $m CekHalt) (CekEval $m CekHalt))))\n",
                mode_pred, mode_pred);
        fprintf(o, "(transform %s/done (read (wh-watch $m $k) (ended $k (done $v))) "
                   "(make (val-%s $m $v)))\n", mode_pred, mode_pred);
        fprintf(o, "(transform %s/unfold (read (wh-watch $m $k) (ended $k (stuck $h $sp)) (strategy-entry $h (body $rk $b))) "
                   "(make (wh-watch $m (CekEval $b $sp)) (at (CekEval $b $sp) (CekEval $b $sp))))\n",
                mode_pred);
        fprintf(o, "(transform %s/stuck (read (wh-watch $m $k) (ended $k (stuck $h $sp)) (strategy-entry $h none)) "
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
    fputs("(transform cmp/same (read (compare $a $a)) (make (compared $a $a yes)))\n", o);
    fputs("(transform cmp/ask (read (compare $a $b)) (check (/= $a $b)) "
          "(make (at (CekEval $a CekHalt) (CekEval $a CekHalt)) "
          "(at (CekEval $b CekHalt) (CekEval $b CekHalt)) "
          "(wait $a $b (CekEval $a CekHalt) (CekEval $b CekHalt))))\n", o);
    fputs("(transform cmp/meet (read (wait $a $b $x $y) (ended $x $v) (ended $y $w)) (make (meet $a $b $v $w)))\n", o);
    fputs("(transform cmp/meet-l (read (wait-left $a $b $x $w) (ended $x $v)) (make (meet $a $b $v $w)))\n", o);
    fputs("(transform cmp/meet-r (read (wait-right $a $b $v $y) (ended $y $w)) (make (meet $a $b $v $w)))\n", o);
    P->emitted_flat_rules += 5;

    /* Same-head value decomposition & non-reduction field mismatch */
    for (int i = 0; i < W->nvalues; i++) {
        const TPCtor *c = tp_get_ctor(P, W->values[i]);
        /* Mismatch on syntactic (non-L->sort) fields */
        for (int f = 0; f < c->arity; f++) {
            if (f < c->nfields && !strcmp(c->fields[f].sort, L->sort)) continue;
            fprintf(o, "(transform value/%s/differ/%d (read (meet $a $b (done ", c->name, f);
            emit_ctor_pat(o, c, "x", false, P->binder);
            fputs(") (done ", o);
            emit_ctor_pat(o, c, "y", false, P->binder);
            fprintf(o, "))) (check (/= $x%d $y%d)) (make (compared $a $b no)))\n", f, f);
            P->emitted_flat_rules++;
        }
        /* Equal non-reduction fields -> pairs of reduction-sort fields */
        fprintf(o, "(transform value/%s (read (meet $a $b (done (%s", c->name, c->name);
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
            fprintf(o, "(transform clash/%s/%s (read (meet $a $b (done ", ci->name, cj->name);
            emit_ctor_pat(o, ci, "x", false, P->binder);
            fputs(") (done ", o);
            emit_ctor_pat(o, cj, "y", false, P->binder);
            fputs("))) (make (compared $a $b no)))\n", o);
            P->emitted_flat_rules++;
        }
    }

    /* Spine reconstruction (whole) for eta equations */
    if (L->netas > 0) {
        fputs("(transform whole/start (read (whole $h $sp)) (make (whole-go $h $sp $h $sp)))\n", o);
        fputs("(transform whole/done (read (whole-go $h0 $sp0 $acc CekHalt)) (make (wholeres $h0 $sp0 $acc)))\n", o);
        P->emitted_flat_rules += 2;
        for (int i = 0; i < W->nfocus; i++) {
            const char *fc = W->focus[i].ctor;
            fprintf(o, "(transform whole/%s (read (whole-go $h0 $sp0 $acc (CekFrame_%s $x $r))) "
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
        fprintf(o, "(transform %s/whole-r (read (meet $a $b (done ", eq->name);
        emit_ctor_pat(o, vc, "v", false, P->binder);
        fputs(") (stuck $h $sp))) (make (whole $h $sp)))\n", o);
        fprintf(o, "(transform %s/whole-l (read (meet $a $b (stuck $h $sp) (done ", eq->name);
        emit_ctor_pat(o, vc, "v", false, P->binder);
        fputs("))) (make (whole $h $sp)))\n", o);
        /* Expand right */
        fprintf(o, "(transform %s/right (read (meet $a $b (done ", eq->name);
        emit_ctor_pat(o, vc, "v", true, P->binder);
        fprintf(o, ") (stuck $h $sp)) (wholeres $h $sp $w)) "
                   "(make (pairs $a $b (cell (pair (@apply $v%d (fv (new $v%d $w))) (%s $w (fv (new $v%d $w)))) nil))))\n",
                bidx, bidx, fc_nm, bidx);
        /* Expand left */
        fprintf(o, "(transform %s/left (read (meet $a $b (stuck $h $sp) (done ", eq->name);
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
        fprintf(o, "(transform unfold/%s/r (read (meet $a $b (done ", c->name);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(") (stuck $h $sp)) (strategy-entry $h (body $rk $bd))) "
              "(make (at (CekEval $bd $sp) (CekEval $bd $sp)) (wait-right $a $b (done ", o);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(") (CekEval $bd $sp))))\n", o);
        fprintf(o, "(transform unfold/%s/l (read (meet $a $b (stuck $h $sp) (done ", c->name);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(")) (strategy-entry $h (body $rk $bd))) "
              "(make (at (CekEval $bd $sp) (CekEval $bd $sp)) (wait-left $a $b (CekEval $bd $sp) (done ", o);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs("))))\n", o);
        fprintf(o, "(transform apart/%s/r (read (meet $a $b (done ", c->name);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(") (stuck $h $sp)) (strategy-entry $h none)) (make (compared $a $b no)))\n", o);
        fprintf(o, "(transform apart/%s/l (read (meet $a $b (stuck $h $sp) (done ", c->name);
        emit_ctor_pat(o, c, "v", false, P->binder);
        fputs(")) (strategy-entry $h none)) (make (compared $a $b no)))\n", o);
        P->emitted_flat_rules += 4;
    }

    /* Pairs walk */
    fputs("(transform pairs/end (read (pairs $a $b nil)) (make (compared $a $b yes)))\n", o);
    fputs("(transform pairs/ask (read (pairs $a $b (cell (pair $x $y) $r))) (make (compare $x $y)))\n", o);
    fputs("(transform pairs/yes (read (pairs $a $b (cell (pair $x $y) $r)) (compared $x $y yes)) (make (pairs $a $b $r)))\n", o);
    fputs("(transform pairs/no  (read (pairs $a $b (cell (pair $x $y) $r)) (compared $x $y no))  (make (compared $a $b no)))\n", o);
    P->emitted_flat_rules += 4;

    /* Same stuck head -> spine walk */
    fputs("(transform spine/head (read (meet $a $b (stuck $h $k) (stuck $h $l))) (make (spine $a $b $h $k $l $k $l)))\n", o);
    fputs("(transform spine/end  (read (spine $a $b $h $k $l CekHalt CekHalt)) (make (compared $a $b yes)))\n", o);
    P->emitted_flat_rules += 2;
    for (int i = 0; i < W->nfocus; i++) {
        const TPCtor *fc = tp_get_ctor(P, W->focus[i].ctor);
        bool arg_is_red = (fc->nfields >= 2 && !strcmp(fc->fields[1].sort, L->sort));
        if (arg_is_red) {
            fprintf(o, "(transform frame/%s (read (spine $a $b $h $k $l (CekFrame_%s $x $r1) (CekFrame_%s $y $r2))) "
                       "(make (along $a $b $h $k $l (cell (pair $x $y) nil) $r1 $r2)))\n",
                    fc->name, fc->name, fc->name);
            P->emitted_flat_rules++;
        } else {
            fprintf(o, "(transform frame/%s/eq (read (spine $a $b $h $k $l (CekFrame_%s $x $r1) (CekFrame_%s $x $r2))) "
                       "(make (along $a $b $h $k $l nil $r1 $r2)))\n",
                    fc->name, fc->name, fc->name);
            fprintf(o, "(transform frame/%s/neq (read (spine $a $b $h $k $l (CekFrame_%s $x $r1) (CekFrame_%s $y $r2))) "
                       "(check (/= $x $y)) (make (differ $a $b $h $k $l)))\n",
                    fc->name, fc->name, fc->name);
            P->emitted_flat_rules += 2;
        }
        /* Clash with CekHalt */
        fprintf(o, "(transform spine/clash/%s-halt (read (spine $a $b $h $k $l (CekFrame_%s $x $r) CekHalt)) "
                   "(make (differ $a $b $h $k $l)))\n", fc->name, fc->name);
        fprintf(o, "(transform spine/clash/halt-%s (read (spine $a $b $h $k $l CekHalt (CekFrame_%s $x $r))) "
                   "(make (differ $a $b $h $k $l)))\n", fc->name, fc->name);
        P->emitted_flat_rules += 2;
        for (int j = 0; j < W->nfocus; j++) {
            if (i == j) continue;
            const char *gj = W->focus[j].ctor;
            fprintf(o, "(transform spine/clash/%s-%s (read (spine $a $b $h $k $l (CekFrame_%s $x $r1) (CekFrame_%s $y $r2))) "
                       "(make (differ $a $b $h $k $l)))\n", fc->name, gj, fc->name, gj);
            P->emitted_flat_rules++;
        }
    }
    fputs("(transform along/end (read (along $a $b $h $k $l nil $m $n)) (make (spine $a $b $h $k $l $m $n)))\n", o);
    fputs("(transform along/ask (read (along $a $b $h $k $l (cell (pair $x $y) $r) $m $n)) (make (compare $x $y)))\n", o);
    fputs("(transform along/yes (read (along $a $b $h $k $l (cell (pair $x $y) $r) $m $n) (compared $x $y yes)) "
          "(make (along $a $b $h $k $l $r $m $n)))\n", o);
    fputs("(transform along/no  (read (along $a $b $h $k $l (cell (pair $x $y) $r) $m $n) (compared $x $y no)) "
          "(make (differ $a $b $h $k $l)))\n", o);
    fputs("(transform differ/no (read (differ $a $b $h $k $l) (strategy-entry $h none)) (make (compared $a $b no)))\n", o);
    fputs("(transform differ/unfold (read (differ $a $b $h $k $l) (strategy-entry $h (body $rk $bd))) "
          "(make (at (CekEval $bd $k) (CekEval $bd $k)) (at (CekEval $bd $l) (CekEval $bd $l)) "
          "(wait $a $b (CekEval $bd $k) (CekEval $bd $l))))\n", o);
    P->emitted_flat_rules += 6;

    /* Distinct stuck heads: unfold according to later/earlier rank order */
    if (!L->unfold_earlier) {
        fputs("(transform first/right (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
              "(strategy-entry $h (body $r1 $b1)) (strategy-entry $g (body $r2 $b2))) (check (/= $h $g)) (check (< $r1 $r2)) "
              "(make (at (CekEval $b2 $l) (CekEval $b2 $l)) (wait-right $a $b (stuck $h $k) (CekEval $b2 $l))))\n", o);
        fputs("(transform first/left  (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
              "(strategy-entry $h (body $r1 $b1)) (strategy-entry $g (body $r2 $b2))) (check (/= $h $g)) (check (< $r2 $r1)) "
              "(make (at (CekEval $b1 $k) (CekEval $b1 $k)) (wait-left  $a $b (CekEval $b1 $k) (stuck $g $l))))\n", o);
    } else {
        fputs("(transform first/left  (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
              "(strategy-entry $h (body $r1 $b1)) (strategy-entry $g (body $r2 $b2))) (check (/= $h $g)) (check (< $r1 $r2)) "
              "(make (at (CekEval $b1 $k) (CekEval $b1 $k)) (wait-left  $a $b (CekEval $b1 $k) (stuck $g $l))))\n", o);
        fputs("(transform first/right (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
              "(strategy-entry $h (body $r1 $b1)) (strategy-entry $g (body $r2 $b2))) (check (/= $h $g)) (check (< $r2 $r1)) "
              "(make (at (CekEval $b2 $l) (CekEval $b2 $l)) (wait-right $a $b (stuck $h $k) (CekEval $b2 $l))))\n", o);
    }
    fputs("(transform same-rank/left (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
          "(strategy-entry $h (body $rk $b1)) (strategy-entry $g (body $rk $b2))) (check (/= $h $g)) "
          "(make (at (CekEval $b1 $k) (CekEval $b1 $k)) (wait-left $a $b (CekEval $b1 $k) (stuck $g $l))))\n", o);
    fputs("(transform only/right (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
          "(strategy-entry $h none) (strategy-entry $g (body $rk $b2))) "
          "(make (at (CekEval $b2 $l) (CekEval $b2 $l)) (wait-right $a $b (stuck $h $k) (CekEval $b2 $l))))\n", o);
    fputs("(transform only/left  (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
          "(strategy-entry $h (body $rk $b1)) (strategy-entry $g none)) "
          "(make (at (CekEval $b1 $k) (CekEval $b1 $k)) (wait-left  $a $b (CekEval $b1 $k) (stuck $g $l))))\n", o);
    fputs("(transform apart/stuck (read (meet $a $b (stuck $h $k) (stuck $g $l)) "
          "(strategy-entry $h none) (strategy-entry $g none)) (check (/= $h $g)) (make (compared $a $b no)))\n", o);
    P->emitted_flat_rules += 6;

    if (mode_pred) {
        fprintf(o, "(transform %s/ask (read (ask-%s $a $b)) (make (compare $a $b)))\n", mode_pred, mode_pred);
        fprintf(o, "(transform %s/yes (read (ask-%s $a $b) (compared $a $b yes)) (make (ok-%s $a $b)))\n",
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
    fprintf(o, "(transform lift/step (read (ask-lift $r)) (make (lifted-wrap $r (%s $r))))\n", P->binder);
    fprintf(o, "(transform lift/unwrap (read (lifted-wrap $r (%s (@text $r1)))) (make (val-lift $r $r1) (is-bvar $r1)))\n",
            P->binder);
    fputs("(transform abs/hit  (read (ask-abs $x $r $x)) (make (val-abs $x $r $x $r)))\n", o);
    fputs("(transform abs/miss (read (ask-abs $x $r (fv $y))) (check (/= $x (fv $y))) (make (val-abs $x $r (fv $y) (fv $y))))\n", o);
    fputs("(transform abs/bvar (read (ask-abs $x $r $b) (is-bvar $b)) (make (val-abs $x $r $b $b)))\n", o);
    P->emitted_flat_rules += 5;

    for (int i = 0; i < P->nctors; i++) {
        const TPCtor *c = &P->ctors[i];
        if (!c->abstractable) continue;
        if (c->arity == 0) {
            fprintf(o, "(transform abs/%s (read (ask-abs $x $r %s)) (make (val-abs $x $r %s %s)))\n",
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
            fprintf(o, "(transform abs/%s (read (ask-abs $x $r (%s", c->name, c->name);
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
            fprintf(o, "(transform abs/%s/ask1 (read (ask-abs $x $r (%s", c->name, c->name);
            for (int f = 0; f < c->arity; f++) {
                if (rec_f[f] && c->fields[f].is_bind) fprintf(o, " (%s (@text $v%d))", P->binder, f);
                else fprintf(o, " $v%d", f);
            }
            fputs("))) (make (ask-lift $r)", o);
            for (int f = 0; f < c->arity; f++)
                if (rec_f[f] && !c->fields[f].is_bind) fprintf(o, " (ask-abs $x $r $v%d)", f);
            fputs("))\n", o);
            /* ask2: binder fields with lifted $r1 */
            fprintf(o, "(transform abs/%s/ask2 (read (ask-abs $x $r (%s", c->name, c->name);
            for (int f = 0; f < c->arity; f++) {
                if (rec_f[f] && c->fields[f].is_bind) fprintf(o, " (%s (@text $v%d))", P->binder, f);
                else fprintf(o, " $v%d", f);
            }
            fputs(")) (val-lift $r $r1)) (make", o);
            for (int f = 0; f < c->arity; f++)
                if (rec_f[f] && c->fields[f].is_bind) fprintf(o, " (ask-abs $x $r1 $v%d)", f);
            fputs("))\n", o);
            /* ret */
            fprintf(o, "(transform abs/%s/ret (read (ask-abs $x $r (%s", c->name, c->name);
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
            fprintf(o, "(transform abs/%s/ask (read (ask-abs $x $r (%s", c->name, c->name);
            for (int f = 0; f < c->arity; f++) fprintf(o, " $v%d", f);
            fputs("))) (make", o);
            for (int f = 0; f < c->arity; f++)
                if (rec_f[f]) fprintf(o, " (ask-abs $x $r $v%d)", f);
            fputs("))\n", o);
            fprintf(o, "(transform abs/%s/ret (read (ask-abs $x $r (%s", c->name, c->name);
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

static void check_each_modes(const TcPremisedRule *plan, const TPPremises *fr) {
    bool each = false;
    for (int i = 0; i < plan->ncalls; i++) each |= plan->calls[i].kind == TC_PREMISE_EACH;
    if (!each) return;

    VarSet known = {0};
    for (int i = 0; i < plan->conclusion.ninputs; i++)
        vs_collect_nonwild(plan->conclusion.inputs[i], &known);
    for (int i = 0; i < fr->nhr; i++) vs_collect_nonwild(fr->head_reads[i], &known);
    for (int i = 0; i < fr->ntakes; i++) vs_collect_nonwild(fr->takes[i], &known);
    for (int i = 0; i < fr->n; i++) {
        const TPPremise *p = &fr->p[i];
        const TcPremiseCall *call = &p->call;
        if (p->kind == FP_STORE_READ) vs_collect_nonwild(p->atom, &known);
        if (p->kind != FP_CALL && p->kind != FP_ABS) continue;
        if (call->kind != TC_PREMISE_EACH) {
            for (int j = 0; j < call->noutputs; j++) vs_collect_nonwild(call->outputs[j], &known);
            continue;
        }
        bool ready = vars_in(call->collection, &known, false);
        vs_add(&known, call->member->s);
        for (int j = 0; j < call->ninputs; j++) ready &= vars_in(call->inputs[j], &known, false);
        for (int j = 0; j < call->noutputs; j++) ready &= vars_in(call->outputs[j], &known, false);
        for (int j = 0; j < call->nscopes; j++) {
            const TcContextChange *scope = &call->scopes[j];
            for (int k = 0; k < scope->ninputs; k++) ready &= vars_in(scope->inputs[k], &known, false);
            for (int k = 0; k < scope->noutputs; k++) ready &= vars_in(scope->outputs[k], &known, false);
        }
        free(known.v[--known.n]);
        if (!ready) die("tcalc-paper rule %s: each needs bound inputs, assumptions and expected replies", plan->label);
    }
    vs_free(&known);
}

static TPPremises prepare_rule(TPProg *P, const TPRule *R, TcPremisedRule *plan, bool reference) {
    TPPremises fr = {.reference = reference, .trace = P->trace_call_ports && !reference};
    VarSet head_vars = {0};
    plan->label = R->name;
    if (!R->is_admit) {
        if (R->nconcls != 1 || R->concls[0]->k != SX_LIST || R->concls[0]->n < 1 || R->concls[0]->v[0]->k != SX_SYM)
            die("tcalc-paper rule %s: (infer ...) requires exactly 1 conclusion atom", R->name);
        const Sx *C = R->concls[0];
        const TPMode *mode = tp_get_mode(P, C->v[0]->s);
        if (!mode) die("tcalc-paper rule %s: conclusion predicate '%s' has no (mode ...)", R->name, C->v[0]->s);
        if (C->n - 1 != mode->in_arity + mode->out_arity)
            die("tcalc-paper rule %s: conclusion '%s' expects %d args, got %d",
                R->name, mode->pred, mode->in_arity + mode->out_arity, C->n - 1);
        int depth_slot = tp_mode_has_depth(P, mode) && !reference ? 1 : 0;
        plan->conclusion = make_call(mode->pred, depth_slot + mode->in_arity, mode->out_arity);
        if (depth_slot) {
            plan->conclusion.inputs[0] = tp_sym("$d_");
            vs_add(&head_vars, "$d_");
        }
        for (int i = 0; i < mode->in_arity; i++) {
            plan->conclusion.inputs[depth_slot + i] = C->v[1 + i];
            vs_collect_nonwild(C->v[1 + i], &head_vars);
        }
        for (int i = 0; i < mode->out_arity; i++)
            plan->conclusion.outputs[i] = C->v[1 + mode->in_arity + i];
    }

    if (P->ncarriers) {
        for (int i = 0; i < R->nprems; i++) vs_collect_nonwild(R->prems[i], &fr.authored);
        for (int i = 0; i < R->nconcls; i++) vs_collect_nonwild(R->concls[i], &fr.authored);
    }
    for (int i = 0; i < R->nprems; i++) {
        int first = fr.n;
        prepare_premise(P, &fr, R->prems[i], 0, R->is_admit, &head_vars, R->name);
        if (P->trace_call_ports && !reference)
            for (int j = first; j < fr.n; ++j) fr.p[j].written_position = i;
    }
    vs_free(&head_vars);
    vs_free(&fr.authored);

    if (R->is_admit) {
        plan->nmakes = R->nconcls;
        plan->makes = xmalloc((size_t)plan->nmakes * sizeof(Sx *));
        for (int i = 0; i < plan->nmakes; i++) plan->makes[i] = R->concls[i];
    }
    Sx **out = R->is_admit ? plan->makes : plan->conclusion.outputs;
    int count = R->is_admit ? plan->nmakes : plan->conclusion.noutputs;
    for (int i = 0; i < count; i++)
        for (int s = 0; s < fr.nas; s++)
            out[i] = tp_subst_lam_abs(out[i], P->binder, fr.asubs[s].pvar, fr.asubs[s].absvar);
    plan->takes = fr.takes;
    plan->ntakes = fr.ntakes;
    plan->reads = fr.head_reads;
    plan->nreads = fr.nhr;
    plan->fresh_names = reference ? 0 : fr.fresh;
    if (P->trace_call_ports && !reference) {
        /* Admission command reads have no premise position in a proof. */
        TcPremisePosition *positions =
            xcalloc((size_t)fr.nhr + 4u * (size_t)fr.n + 1u, sizeof(*positions));
        plan->read_positions = positions;
        plan->call_positions = positions + fr.nhr + fr.n;
        plan->check_positions = plan->call_positions + fr.n;
        plan->absent_positions = plan->check_positions + fr.n;
        for (int j = 0; j < fr.nhr; ++j) plan->read_positions[j].written = -1;
    }
    int read_cap = fr.hrcap, check_cap = 0, absent_cap = 0, call_cap = 0;
    for (int i = 0; i < fr.n; i++) {
        const TPPremise *p = &fr.p[i];
        TcPremisePosition position = {.written = p->written_position, .prepared = i,
            .leaf = p->leaf, .fresh = p->fresh};
        switch (p->kind) {
        case FP_STORE_READ:
            if (plan->read_positions) plan->read_positions[plan->nreads] = position;
            VEC_PUSH(plan->reads, plan->nreads, read_cap, p->atom);
            break;
        case FP_CHECK:
            if (p->call.nscopes) {
                if (plan->call_positions) plan->call_positions[plan->ncalls] = position;
                VEC_PUSH(plan->calls, plan->ncalls, call_cap, p->call);
                break;
            }
            if (plan->check_positions) plan->check_positions[plan->nchecks] = position;
            VEC_PUSH(plan->checks, plan->nchecks, check_cap, p->atom);
            break;
        case FP_ABSENT:
            if (plan->absent_positions) plan->absent_positions[plan->nabsents] = position;
            VEC_PUSH(plan->absents, plan->nabsents, absent_cap, p->atom);
            break;
        case FP_CALL:
        case FP_ABS:
        case FP_EMPTY:
            if (plan->call_positions) plan->call_positions[plan->ncalls] = position;
            VEC_PUSH(plan->calls, plan->ncalls, call_cap, p->call);
            break;
        }
    }
    check_each_modes(plan, &fr);
    /* The comparison printer still needs the original prefix of command reads. */
    fr.head_reads = plan->reads;
    free(fr.scope);
    return fr;
}

static Sx *demand_atom(const TcPremiseCall *call, bool returning) {
    char ask[128], answer[128];
    tp_emit_ask_ans_names(call->predicate, ask, sizeof ask, answer, sizeof answer, call->noutputs);
    int count = returning ? call->noutputs : 0;
    int ni = call->ninputs + (call->kind == TC_PREMISE_CLOSE);
    Sx *atom = tp_list_new(1 + ni + count);
    atom->v[0] = tp_sym(returning ? answer : ask);
    if (call->kind == TC_PREMISE_CLOSE) {
        atom->v[1] = call->inputs[0];
        atom->v[2] = tp_sym("^0");
        atom->v[3] = call->inputs[1];
    } else {
        for (int i = 0; i < call->ninputs; i++) atom->v[1 + i] = call->inputs[i];
    }
    for (int i = 0; i < count; i++) atom->v[1 + ni + i] = call->outputs[i];
    return atom;
}

static bool call_inputs_known(const TPPremise *premise, const VarSet *known) {
    for (int i = 0; i < premise->call.ninputs; i++)
        if (!vs_all_in(premise->call.inputs[i], known)) return false;
    return true;
}

/* The demand presentation is available as an explicit comparison output. */
static void print_demand_rule(TPProg *P, FILE *o, const TcPremisedRule *plan, TPPremises fr) {
    for (int i = 0; i < plan->ncalls; i++) {
        const TcPremiseCall *call = &plan->calls[i];
        if (call->kind == TC_PREMISE_EACH)
            die("tcalc-paper rule %s: each uses the direct paper call plan", plan->label);
        if (call->kind == TC_PREMISE_CLOSE && call->ninputs > 2)
            die("tcalc-paper rule %s: a multi-name closure uses the direct paper call plan", plan->label);
        if (call->kind == TC_PREMISE_CHECK || (call->kind == TC_PREMISE_EMPTY && call->nscopes))
            die("tcalc-paper rule %s: a scoped test uses the direct paper call plan", plan->label);
    }
    VarSet known = {0};
    bool admission = plan->conclusion.predicate == NULL;
    if (admission) {
        for (int i = 0; i < fr.ntakes; i++) vs_collect_nonwild(fr.takes[i], &known);
        for (int i = 0; i < fr.nhr; i++) vs_collect_nonwild(fr.head_reads[i], &known);
    } else {
        for (int i = 0; i < plan->conclusion.ninputs; i++)
            vs_collect_nonwild(plan->conclusion.inputs[i], &known);
    }

    /* Greedy topological staging into ask stages + final ret/ok rule. */
    size_t count = (size_t)fr.n + 1;
    bool *done = xcalloc(count, sizeof *done);
    Sx **cur_reads = xcalloc(count + (size_t)fr.ntakes + (size_t)fr.nhr, sizeof *cur_reads);
    Sx **cur_checks = xcalloc(count, sizeof *cur_checks);
    Sx **cur_absents = xcalloc(count, sizeof *cur_absents);
    Sx **wave_asks = xcalloc(count, sizeof *wave_asks);
    int *wave_idx = xcalloc(count, sizeof *wave_idx);
    int ncr = 0, ncc = 0, nca = 0;
    if (!admission) {
        cur_reads[ncr++] = demand_atom(&plan->conclusion, false);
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
                const TPPremise *fp = &fr.p[i];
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
                    const TPHostRel *host = tp_host_rel(P, sp);
                    bool ready = tp_is_store_map(P, sp)
                        ? vs_all_in(fp->atom->v[1], &known)
                        : vs_all_in(fp->atom, &known);
                    if (host && host->outputs) {
                        if (fp->atom->n != 1 + host->arity)
                            die("tcalc-paper rule %s: %s expects %d arguments", plan->label, sp, host->arity);
                        ready = true;
                        for (int j = 1; j <= host->arity - host->outputs && ready; ++j)
                            ready = vs_all_in(fp->atom->v[j], &known);
                    }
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
        int nwa = 0;
        for (int i = 0; i < fr.n; i++) {
            if (done[i]) continue;
            const TPPremise *fp = &fr.p[i];
            if ((fp->kind == FP_CALL || fp->kind == FP_ABS) && call_inputs_known(fp, &known)) {
                wave_asks[nwa] = demand_atom(&fp->call, false);
                wave_idx[nwa] = i;
                nwa++;
            }
        }
        if (nwa == 0) break;
        stage++;
        char rlbl[160];
        snprintf(rlbl, sizeof rlbl, "%s/ask%d", plan->label, stage);
        emit_flat_rule(P, o, rlbl, NULL, 0, cur_reads, ncr, cur_checks, ncc,
                       cur_absents, nca, wave_asks, nwa);
        for (int w = 0; w < nwa; w++) {
            const TPPremise *fp = &fr.p[wave_idx[w]];
            cur_reads[ncr++] = demand_atom(&fp->call, true);
            for (int oi = 0; oi < fp->call.noutputs; oi++)
                vs_collect_nonwild(fp->call.outputs[oi], &known);
            done[wave_idx[w]] = true;
        }
    }

    for (int i = 0; i < fr.n; i++)
        if (!done[i]) die("tcalc-paper rule %s: premise %d has unschedulable/unbound inputs", plan->label, i);

    char rlbl[160];
    if (!admission) {
        if (stage == 0) snprintf(rlbl, sizeof rlbl, "%s", plan->label);
        else snprintf(rlbl, sizeof rlbl, "%s/ret", plan->label);
        Sx *mk[1] = {demand_atom(&plan->conclusion, true)};
        emit_flat_rule(P, o, rlbl, NULL, 0, cur_reads, ncr, cur_checks, ncc,
                       cur_absents, nca, mk, 1);
    } else {
        snprintf(rlbl, sizeof rlbl, "%s/ok", plan->label);
        /* For final admit/ok rule, takes move from cur_reads[0..ntakes-1] into take clause. */
        emit_flat_rule(P, o, rlbl, fr.takes, fr.ntakes, cur_reads + fr.ntakes, ncr - fr.ntakes,
                       cur_checks, ncc, cur_absents, nca, plan->makes, plan->nmakes);
    }
    free(done);
    free(cur_reads);
    free(cur_checks);
    free(cur_absents);
    free(wave_asks);
    free(wave_idx);
    vs_free(&known);
}

/* ---- transitive fresh-depth propagation ---- */

static bool prem_mentions_fresh(const Sx *pr, const TPProg *P, bool *calls_pred_uses_fresh) {
    if (!pr || pr->k != SX_LIST || pr->n < 1 || pr->v[0]->k != SX_SYM) return false;
    const char *kw = pr->v[0]->s;
    if (!strcmp(kw, "fresh")) return true;
    if ((!strcmp(kw, "with") || !strcmp(kw, "reset")) && pr->n >= 3 &&
        map_get(&P->mode_map, kw) < 0) {
        for (int i = 2; i < pr->n; ++i)
            if (prem_mentions_fresh(pr->v[i], P, calls_pred_uses_fresh)) return true;
        return false;
    }
    if (!strcmp(kw, "each") && (pr->n == 4 || pr->n == 6) && map_get(&P->mode_map, kw) < 0)
        return prem_mentions_fresh(pr->v[3], P, calls_pred_uses_fresh);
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
        if (tp_head(e, "carrier")) {
            TcEachCarrier carrier = {0};
            if (e->n == 4 && tp_is_sym(e->v[1], "spine")) {
                carrier.kind = TC_EACH_SPINE;
                carrier.nil = sx_atom(e->v[3], "spine end");
            } else if (e->n == 3 && tp_is_sym(e->v[1], "args")) {
                carrier.kind = TC_EACH_ARGS;
            } else if (e->n == 3 && tp_is_sym(e->v[1], "set") && tp_is_sym(e->v[2], "set")) {
                carrier.kind = TC_EACH_SET;
            } else die("tcalc-paper: carrier expects (carrier spine CONS NIL), (carrier args HEAD) or (carrier set set)");
            carrier.head = sx_atom(e->v[2], "carrier head");
            for (int j = 0; j < P->ncarriers; j++)
                if (!strcmp(P->carriers[j].head, carrier.head))
                    die("tcalc-paper: duplicate carrier %s", carrier.head);
            VEC_PUSH(P->carriers, P->ncarriers, P->carrier_cap, carrier);
            continue;
        }
        TPCtor c = {0};
        c.collection = tp_head(e, "collection");
        c.function = tp_head(e, "function");
        int first = c.collection ? 2 : 3;
        if ((!c.collection && !tp_head(e, "ctor") && !c.function) || e->n < first)
            die("tcalc-paper: signature entry must declare a constructor, function or collection");
        c.name = xstrdup(sx_atom(e->v[1], "ctor name"));
        const TPCtor *prior = tp_get_ctor(P, c.name);
        if (prior && (prior->collection || c.collection))
            die("tcalc-paper: collection %s must have one signature entry", c.name);
        if (!c.collection) {
            c.arity = atoi(sx_atom(e->v[2], "ctor arity"));
            if (c.arity < 0 || c.arity > 16) die("tcalc-paper: ctor %s arity out of range", c.name);
        } else c.arity = -1;
        for (int k = first; k < e->n; k++) {
            if (tp_is_sym(e->v[k], ":sort") && k + 1 < e->n) {
                c.sort = xstrdup(sx_atom(e->v[++k], "sort"));
            } else if (!c.collection && tp_is_sym(e->v[k], ":abs")) {
                c.abstractable = true;
            } else if (!c.collection && tp_is_sym(e->v[k], ":fields") && k + 1 < e->n && e->v[k + 1]->k == SX_LIST) {
                const Sx *fl = e->v[++k];
                if (fl->n != c.arity)
                    die("tcalc-paper: ctor %s :fields length %d != arity %d", c.name, fl->n, c.arity);
                for (int f = 0; f < fl->n; f++) {
                    if (tp_head(fl->v[f], "bind") && (fl->v[f]->n == 2 || fl->v[f]->n == 3)) {
                        c.fields[f].is_bind = true;
                        c.fields[f].sort = xstrdup(sx_atom(fl->v[f]->v[1], "field sort"));
                        c.fields[f].binder_sort = fl->v[f]->n == 3 ?
                            sx_atom(fl->v[f]->v[2], "binder sort") : c.fields[f].sort;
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
        if (c.collection) {
            if (!strcmp(c.name, collection_cell) || !strcmp(c.name, collection_end))
                die("tcalc-paper: %s belongs to the collection carrier", c.name);
            for (int n = 0; n < P->nnots; n++)
                if (!strcmp(P->nots[n].name, c.name))
                    die("tcalc-paper: collection %s collides with existing notation", c.name);
            P->ncollections++;
        } else if (tp_find_notation(P, c.name, c.arity))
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
        if (tp_is_sym(cl, "nondet")) { m.nondet = true; continue; }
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
    if (m.nondet && (m.via_strat || m.memo_size))
        die("tcalc-paper mode %s: nondet already has a request table; use it for inference rules", m.pred);
    map_put(&P->mode_map, m.pred, P->nmodes);
    VEC_PUSH(P->modes, P->nmodes, P->mcap, m);
}

static void write_string_file(const char *path, const char *buf, size_t len) {
    FILE *f = fopen(path, "w");
    if (!f) die("tcalc-paper: cannot write %s", path);
    if (len > 0 && fwrite(buf, 1, len, f) != len) { fclose(f); die("tcalc-paper: write failed on %s", path); }
    if (fclose(f) != 0) die("tcalc-paper: close failed on %s", path);
}

static void allow_assumptions(TPProg *P) {
    for (int i = 0; i < P->nfamilies; ++i) {
        const TPFamily *family = &P->families[i];
        TPMode *mode = tp_get_mode(P, family->predicate);
        if (!mode) die("tcalc-paper: family %s names unknown judgment %s", family->name, family->predicate);
        if (mode->via_strat || mode->memo_size)
            die("tcalc-paper: family %s needs an inference judgment with a context-keyed answer table",
                family->name);
        mode->nondet = true;
    }
}

typedef struct {
    Map names;
    int *levels;
    int nlocals, cap;
    int *name_slots;
    int nname_slots, name_cap;
    bool native_fv;
    const char *binder, *label;
} RefLocals;

static int ref_local(const Sx *term, int level, RefLocals *locals) {
    bool wildcard = tp_is_wild(term);
    int index = wildcard ? -1 : map_get(&locals->names, term->s);
    if (index < 0) {
        index = locals->nlocals;
        VEC_PUSH(locals->levels, locals->nlocals, locals->cap, level);
        if (!wildcard) map_put(&locals->names, term->s, index);
    }
    return index;
}

static Sx *ref_term(const Sx *term, int level, RefLocals *locals) {
    if (term->k == TP_FRESH) {
        char slot[32];
        snprintf(slot, sizeof slot, "#%d", term->n);
        return tp_sym(slot);
    }
    if (tp_is_var(term)) {
        char slot[32];
        snprintf(slot, sizeof slot, "$%d", ref_local(term, level, locals));
        return tp_sym(slot);
    }
    if (term->k == SX_SYM && (term->s[0] == '@' || term->s[0] == '#') && isdigit((unsigned char)term->s[1]))
        die("tcalc-paper rule %s: a generative name must come from fresh", locals->label);
    if (term->k != SX_LIST) return tp_clone(term);
    if (!term->n) die("tcalc-paper rule %s: empty term", locals->label);
    /* The paper frontend reserves undeclared fv for the binding operation.
     * The reference arena represents this constructor as a generative name. */
    if (locals->native_fv && tp_head(term, "fv") && term->n == 2) {
        const Sx *name = term->v[1];
        Sx *slot = ref_term(name, level, locals);
        if (name->k == TP_FRESH) return slot;
        if (!tp_is_var(name)) die("tcalc-paper rule %s: fv expects a name variable", locals->label);
        int index = atoi(slot->s + 1);
        bool seen = false;
        for (int i = 0; i < locals->nname_slots; i++) seen |= locals->name_slots[i] == index;
        if (!seen) VEC_PUSH(locals->name_slots, locals->nname_slots, locals->name_cap, index);
        return slot;
    }
    Sx *out = tp_list_new(term->n);
    out->v[0] = tp_is_sym(term->v[0], locals->binder) ? tp_sym("lam") : tp_clone(term->v[0]);
    int head_level = level;
    if (tp_head(term, "@apply")) {
        /* A metavariable being closed lies outside the names it abstracts. */
        for (int i = 2; i < term->n; i++)
            if (term->v[i]->k == TP_FRESH && term->v[i]->n < head_level) head_level = term->v[i]->n;
    }
    for (int i = 1; i < term->n; i++) out->v[i] = ref_term(term->v[i], i == 1 ? head_level : level, locals);
    return out;
}

static void emit_ref_term(FILE *out, const Sx *term, int level, RefLocals *locals) {
    char *text = NULL;
    size_t count = 0;
    FILE *buffer = open_memstream(&text, &count);
    if (!buffer) die("tcalc-paper: open_memstream failed");
    tp_print_sx(buffer, ref_term(term, level, locals));
    fclose(buffer);
    fputs("tc_parse_sexpr(ctx, ", out);
    fput_cstring(out, text);
    fputc(')', out);
    free(text);
}

static void emit_ref_tuple(FILE *out, Sx *const *fields, int count, int level, RefLocals *locals) {
    Sx *tuple = tp_list_new(count + 1);
    tuple->v[0] = tp_sym("arguments");
    for (int i = 0; i < count; i++) tuple->v[i + 1] = fields[i];
    emit_ref_term(out, tuple, level, locals);
    free(tuple->v);
    free(tuple);
}

static void emit_ref_premise(FILE *out, TPProg *P, const TPPremise *p, RefLocals *locals) {
    if (p->kind == FP_CALL) {
        const TPMode *mode = tp_get_mode(P, p->call.predicate);
        if (!mode) die("tcalc-paper rule %s: unknown reference judgment %s", locals->label, p->call.predicate);
        const TcPremiseCall *call = &p->call;
        bool each = call->kind == TC_PREMISE_EACH;
        if (each) {
            const TcEachCarrier *carrier = &call->carrier;
            const char *kind = carrier->kind == TC_EACH_SPINE ? "TC_CARRIER_SPINE" :
                carrier->kind == TC_EACH_SET ? "TC_CARRIER_SET" : "TC_CARRIER_ARGS";
            fprintf(out, "{.kind = TC_CALL_EACH, .as.each = {.carrier = {.kind = %s, .head = ", kind);
            fput_cstring(out, carrier->head);
            if (carrier->nil) {
                fputs(", .nil = ", out);
                fput_cstring(out, carrier->nil);
            }
            fputs("}, .collection = ", out);
            emit_ref_term(out, call->collection, p->level, locals);
            fprintf(out, ", .member = %d, .judgment = %d, .input = ",
                    ref_local(call->member, p->level, locals), (int)(mode - P->modes));
        } else fprintf(out, "{.kind = TC_CALL_PREMISE, .as.call = {.judgment = %d, .input = ",
                       (int)(mode - P->modes));
        emit_ref_tuple(out, call->inputs, call->ninputs, p->level, locals);
        fputs(", .output = ", out);
        emit_ref_tuple(out, call->outputs, call->noutputs, p->level, locals);
        fputs("}}", out);
    } else if (p->kind == FP_CHECK && p->atom->n == 3 &&
               (tp_head(p->atom, "=") || tp_head(p->atom, "/="))) {
        fprintf(out, "{.kind = TC_CALL_GUARD, .as.test.guard = {.kind = %s, .a = ",
                tp_head(p->atom, "=") ? "TR_G_EQUAL" : "TR_G_DIFFERENT");
        emit_ref_term(out, p->atom->v[1], p->level, locals);
        fputs(", .b = ", out);
        emit_ref_term(out, p->atom->v[2], p->level, locals);
        fputs("}}", out);
    } else if (p->kind == FP_STORE_READ && !tp_is_host_rel(P, p->atom->v[0]->s)) {
        fputs("{.kind = TC_CALL_READ, .as.read = {TR_SPACE_DEFAULT, ", out);
        emit_ref_term(out, p->atom, p->level, locals);
        fputs("}}", out);
    } else if (p->kind == FP_STORE_READ) {
        const TPHostRel *host = tp_host_rel(P, p->atom->v[0]->s);
        if (p->atom->n != host->arity + 1)
            die("tcalc-paper rule %s: %s expects %d arguments", locals->label, host->name, host->arity);
        fputs("{.kind = TC_CALL_COMPUTE, .as.compute = {", out);
        fput_cstring(out, p->atom->v[0]->s);
        fputs(", ", out);
        int inputs = host->arity - host->outputs;
        emit_ref_tuple(out, &p->atom->v[1], inputs, p->level, locals);
        if (host->outputs) {
            fputs(", ", out);
            emit_ref_tuple(out, &p->atom->v[1 + inputs], host->outputs, p->level, locals);
            fputs("}}", out);
        } else fputs(", tr_const(ctx, \"arguments\")}}", out);
    } else if (p->kind == FP_ABSENT) {
        fputs("{.kind = TC_CALL_GUARD, .as.test.guard = {.kind = TR_G_NONE, .a = ", out);
        emit_ref_term(out, p->atom, p->level, locals);
        fputs("}}", out);
    } else {
        die("tcalc-paper rule %s: reference plan needs an implementation for this premise", locals->label);
    }
}

static void emit_ref_families(FILE *out, const int *families, int count, int goal, int scope) {
    if (!count) return;
    fprintf(out, "    static const uint32_t families_%d_%d[] = {", goal, scope);
    for (int i = 0; i < count; ++i) fprintf(out, "%s%d", i ? ", " : "", families[i]);
    fputs("};\n", out);
}

static void emit_ref_goal(FILE *out, TPProg *P, const TPPremise *p, RefLocals *locals, int ordinal) {
    if (p->call.nscopes && (p->kind == FP_CHECK || p->kind == FP_EMPTY))
        die("tcalc-paper rule %s: reference plan needs an implementation for scoped tests", locals->label);
    if (p->kind == FP_EMPTY) {
        emit_ref_families(out, p->call.families, p->call.nfamilies, ordinal, 0);
        fprintf(out, "    goals[%d] = (tc_call_goal){.kind = TC_CALL_EMPTY", ordinal);
        if (p->call.nfamilies)
            fprintf(out, ", .as.empty = {families_%d_0, %d}", ordinal, p->call.nfamilies);
        fputs("};\n", out);
        return;
    }
    fprintf(out, "    goals[%d] = (tc_call_goal)", ordinal);
    emit_ref_premise(out, P, p, locals);
    fputs(";\n", out);
    if (p->kind != FP_CALL || !p->call.nscopes) return;
    const char *field = p->call.kind == TC_PREMISE_EACH ? "each" : "call";
    fprintf(out, "    tc_scope *scope%d = calloc(%d, sizeof *scope%d);\n"
                 "    if (!scope%d) abort();\n"
                 "    goals[%d].as.%s.scope = scope%d;\n"
                 "    goals[%d].as.%s.nscope = %d;\n",
            ordinal, p->call.nscopes, ordinal, ordinal,
            ordinal, field, ordinal, ordinal, field, p->call.nscopes);
    for (int i = 0; i < p->call.nscopes; ++i) {
        const TcContextChange *scope = &p->call.scopes[i];
        if (scope->predicate) {
            const TPMode *mode = tp_get_mode(P, scope->predicate);
            fprintf(out, "    scope%d[%d] = (tc_scope){.kind = TC_SCOPE_WITH, .with = {%d, %d, ",
                    ordinal, i, scope->family, (int)(mode - P->modes));
            emit_ref_tuple(out, scope->inputs, scope->ninputs, scope->level, locals);
            fputs(", ", out);
            emit_ref_tuple(out, scope->outputs, scope->noutputs, scope->level, locals);
            fputs("}};\n", out);
        } else {
            emit_ref_families(out, scope->families, scope->nfamilies, ordinal, i);
            fprintf(out, "    scope%d[%d] = (tc_scope){.kind = TC_SCOPE_RESET", ordinal, i);
            if (scope->nfamilies)
                fprintf(out, ", .families = families_%d_%d, .nfamilies = %d", ordinal, i, scope->nfamilies);
            fputs("};\n", out);
        }
    }
}

static void emit_paper_reference(TPProg *P, const char *path) {
    char *text = NULL;
    size_t length = 0;
    FILE *out = open_memstream(&text, &length);
    if (!out) die("tcalc-paper: open_memstream failed");
    fputs("/* Generated by rulec --tcalc-paper --emit-reference. */\n"
          "#include \"tcalc_calls.h\"\n#include \"tcalc_engine.h\"\n"
          "#include <stdlib.h>\n#include <string.h>\n\n", out);
    fprintf(out, "tc_call_rule *%sreference(tr_ctx *ctx, size_t *count) {\n", P->prefix);
    fputs("  (void)ctx;\n", out);
    int total = P->nrules;
    for (int i = 0; i < P->nmodes; i++) if (P->modes[i].via_strat) total++;
    fprintf(out, "  *count = %d;\n  tc_call_rule *rules = calloc(*count + 1, sizeof *rules);\n"
                 "  if (!rules) abort();\n", total);
    Map commands = {0};
    const char **command_names = NULL;
    int ncommands = 0, command_cap = 0;
    for (int i = 0; i < P->nrules; i++) {
        const TPRule *rule = &P->rules[i];
        TcPremisedRule plan = {0};
        TPPremises premises = prepare_rule(P, rule, &plan, true);
        RefLocals locals = {.binder = P->binder, .label = rule->name, .native_fv = !tp_get_ctor(P, "fv")};
        fprintf(out, "  {\n    tc_call_rule *rule = &rules[%d];\n", i);
        int extra = 0;
        if (rule->is_admit) {
            if (!premises.nhr) die("tcalc-paper rule %s: admission requires a command read", locals.label);
            const Sx *command = premises.head_reads[0];
            const char *name = command->v[0]->s;
            int j = map_get(&commands, name);
            if (j < 0) {
                j = ncommands;
                map_put(&commands, name, j);
                VEC_PUSH(command_names, ncommands, command_cap, name);
            }
            fprintf(out, "    rule->admission = true;\n    rule->reads_from_entry = true;\n"
                         "    rule->ntakes = %d;\n", plan.ntakes);
            int keyed = 0;
            for (int j = 0; j < plan.nmakes; ++j) {
                const Sx *atom = plan.makes[j];
                if (!tp_is_store_map(P, atom->v[0]->s)) continue;
                fputs(keyed ? ", " : "    static const uint32_t map_makes[] = {", out);
                fprintf(out, "%du", (unsigned)j);
                ++keyed;
            }
            if (keyed)
                fprintf(out, "};\n    rule->map_makes = map_makes;\n    rule->nmap_makes = %du;\n",
                        (unsigned)keyed);
            fprintf(out, "    rule->judgment = %d;\n    rule->input = ", P->nmodes + j);
            emit_ref_tuple(out, &command->v[1], command->n - 1, 0, &locals);
            extra = premises.ntakes + premises.nhr - 1;
        } else {
            const TPMode *mode = tp_get_mode(P, plan.conclusion.predicate);
            fprintf(out, "    rule->judgment = %d;\n    rule->input = ", (int)(mode - P->modes));
            emit_ref_tuple(out, plan.conclusion.inputs, plan.conclusion.ninputs, 0, &locals);
        }
        fputs(";\n", out);
        if (extra || premises.n) {
            fprintf(out, "    rule->ngoals = %d;\n    tc_call_goal *goals = malloc(sizeof *goals * rule->ngoals);\n"
                         "    if (!goals) abort();\n    rule->goals = goals;\n", extra + premises.n);
            for (int j = 0; j < extra; j++) {
                Sx *atom = j < premises.ntakes ? premises.takes[j] : premises.head_reads[1 + j - premises.ntakes];
                TPPremise read = {.kind = FP_STORE_READ, .atom = atom};
                fprintf(out, "    goals[%d] = (tc_call_goal)", j);
                emit_ref_premise(out, P, &read, &locals);
                fputs(";\n", out);
            }
            for (int j = 0; j < premises.n; j++)
                emit_ref_goal(out, P, &premises.p[j], &locals, extra + j);
        }
        fputs("    rule->output = ", out);
        if (rule->is_admit) emit_ref_tuple(out, plan.makes, plan.nmakes, 0, &locals);
        else emit_ref_tuple(out, plan.conclusion.outputs, plan.conclusion.noutputs, 0, &locals);
        fprintf(out, ";\n    rule->locals = %d;\n    rule->fresh = %d;\n", locals.nlocals, premises.fresh);
        if (premises.fresh && locals.nlocals) {
            fputs("    static const uint32_t levels[] = {", out);
            for (int j = 0; j < locals.nlocals; j++) fprintf(out, "%s%d", j ? ", " : "", locals.levels[j]);
            fputs("};\n    rule->local_depths = levels;\n", out);
        }
        if (locals.nname_slots) {
            int prior = extra + premises.n;
            fprintf(out, "    rule->ngoals = %d;\n"
                         "    tc_call_goal *typed = realloc((void *)rule->goals, sizeof *typed * rule->ngoals);\n"
                         "    if (!typed) abort();\n    rule->goals = typed;\n", prior + locals.nname_slots);
            for (int j = 0; j < locals.nname_slots; j++)
                fprintf(out, "    typed[%d] = (tc_call_goal){.kind = TC_CALL_TERM_KIND, "
                             ".as.shape = {TR_NAME, tr_local(ctx, %du)}};\n", prior + j, locals.name_slots[j]);
        }
        fputs("  }\n", out);
        free(locals.levels);
        free(locals.name_slots);
        free(premises.p);
    }
    int next = P->nrules;
    for (int i = 0; i < P->nmodes; i++) {
        const TPMode *mode = &P->modes[i];
        if (!mode->via_strat) continue;
        fprintf(out, "  {\n    tc_call_rule *rule = &rules[%d];\n", next++);
        fprintf(out, "    rule->judgment = %d;\n    rule->locals = %d;\n"
                     "    rule->input = tr_app(ctx, tr_symbol(ctx, \"arguments\", %d), ",
                i, mode->in_arity + mode->out_arity, mode->in_arity);
        if (!mode->in_arity) fputs("NULL", out);
        else {
            fputs("(tr_term[]){", out);
            for (int j = 0; j < mode->in_arity; j++) fprintf(out, "%str_local(ctx, %d)", j ? ", " : "", j);
            fputc('}', out);
        }
        fprintf(out, ");\n    rule->output = tr_app(ctx, tr_symbol(ctx, \"arguments\", %d), ", mode->out_arity);
        if (!mode->out_arity) fputs("NULL", out);
        else {
            fputs("(tr_term[]){", out);
            for (int j = 0; j < mode->out_arity; j++)
                fprintf(out, "%str_local(ctx, %d)", j ? ", " : "", mode->in_arity + j);
            fputc('}', out);
        }
        fputs(");\n    rule->ngoals = 1;\n    tc_call_goal *goal = malloc(sizeof *goal);\n"
              "    if (!goal) abort();\n    rule->goals = goal;\n"
              "    *goal = (tc_call_goal){.kind = TC_CALL_COMPUTE, .as.compute = {", out);
        fput_cstring(out, mode->via_strat);
        fputs(", rule->input, rule->output}};\n  }\n", out);
    }
    fputs("  return rules;\n}\n\n", out);
    fprintf(out, "const char *%sreference_rule_label(size_t ordinal) {\n"
                 "  static const char *const labels[] = {\n", P->prefix);
    for (int i = 0; i < P->nrules; ++i) {
        fputs("    ", out);
        fput_cstring(out, P->rules[i].name);
        fputs(",\n", out);
    }
    for (int i = 0; i < P->nmodes; ++i) {
        if (!P->modes[i].via_strat) continue;
        fputs("    ", out);
        fput_cstring(out, P->modes[i].pred);
        fputs(",\n", out);
    }
    fputs("    NULL\n  };\n  return ordinal < sizeof labels / sizeof *labels - 1 ? labels[ordinal] : NULL;\n}\n\n", out);
    if (P->nfamilies) {
        fprintf(out, "void %sreference_free(tc_call_rule *rules, size_t count) {\n", P->prefix);
        fputs("  for (size_t i = 0; i < count; ++i) {\n"
              "    for (size_t j = 0; j < rules[i].ngoals; ++j)\n"
              "      if (rules[i].goals[j].kind == TC_CALL_PREMISE)\n"
              "        free((void *)rules[i].goals[j].as.call.scope);\n", out);
        if (P->ncarriers)
            fputs("      else if (rules[i].goals[j].kind == TC_CALL_EACH)\n"
                  "        free((void *)rules[i].goals[j].as.each.scope);\n", out);
        fputs("    free((void *)rules[i].goals);\n"
              "  }\n"
              "  free(rules);\n"
              "}\n\n", out);
    }
    fprintf(out, "int %sreference_judgment(const char *name) {\n", P->prefix);
    fputs("  (void)name;\n", out);
    for (int i = 0; i < P->nmodes; i++) {
        fputs("  if (!strcmp(name, ", out);
        fput_cstring(out, P->modes[i].pred);
        fprintf(out, ")) return %d;\n", i);
    }
    for (int i = 0; i < ncommands; i++) {
        fputs("  if (!strcmp(name, ", out);
        fput_cstring(out, command_names[i]);
        fprintf(out, ")) return %d;\n", P->nmodes + i);
    }
    free(command_names);
    fputs("  return -1;\n}\n", out);
    if (fclose(out) != 0) die("tcalc-paper: cannot finalize reference plan");
    write_string_file(path, text, length);
    free(text);
}

static void emit_paper_bindings(TPProg *P, FILE *bo, const char *source,
                                bool has_wh, bool has_lc, bool has_eta,
                                const char *uf_pred, bool legacy_close, bool pack_collections) {
    fprintf(bo, "; Bindings generated generically by rulec --tcalc-paper from %s\n", source);
    fprintf(bo, "(prefix \"%s\")\n(unary \"z\" \"s\")\n", P->prefix);
    if (legacy_close) fputs("(bvar-pred \"is-bvar\")\n", bo);
    if (pack_collections && P->ncollections) {
        fprintf(bo, "(data-head \"%s\" 2)\n(data-head \"%s\" 0)\n", collection_cell, collection_end);
        for (int i = 0; i < P->nctors; i++) {
            if (!P->ctors[i].collection) continue;
            fputs("(data-head ", bo);
            tp_print_sx(bo, &(Sx){.k = SX_STR, .s = P->ctors[i].name});
            fputs(" 1)\n", bo);
        }
    }
    for (int i = 0; i < P->nmaps; i++)
        fprintf(bo, "(store-map \"%s\"%s)\n", P->maps[i].name, P->maps[i].epoch_on_take ? " epoch-on-take" : "");
    for (int i = 0; i < P->nrels; i++)
        fprintf(bo, "(rel-set \"%s\")\n", P->rels[i]);
    for (int i = 0; i < P->nhrels; i++) {
        const TPHostRel *host = &P->hrels[i];
        if (host->outputs)
            fprintf(bo, "(host-rel \"%s\" %d %d)\n", host->name, host->arity - host->outputs, host->outputs);
        else fprintf(bo, "(host-rel \"%s\" %d)\n", host->name, host->arity);
    }
    if (uf_pred) fprintf(bo, "(forward \"%s\" 3)\n", uf_pred);
    for (int i = 0; i < P->ncols; i++)
        fprintf(bo, "(collect \"%s\" %d%s)\n", P->cols[i].pred, P->cols[i].arity, P->cols[i].exported ? " export" : "");
    for (int i = 0; i < P->nclosures; i++)
        fprintf(bo, "(closure \"%s\" \"%s\" \"%s\")\n", P->closures[i].rule, P->closures[i].edge_pred, P->closures[i].dst_rel);
    if (P->state_tok_pred)
        fprintf(bo, "(state-token \"%s\" %d)\n", P->state_tok_pred, P->state_tok_arity);
    for (int i = 0; i < P->nignore_makes; i++)
        fprintf(bo, "(ignore-make \"%s\")\n", P->ignore_makes[i]);
    /* Admission actions inferred from first (read (cmd ...)) of each admit rule. */
    for (int i = 0; i < P->nrules; i++) {
        const TPRule *R = &P->rules[i];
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
        for (int m = 0; m < P->nmodes; m++) {
            if (P->modes[m].via_strat) {
                int si = map_get(&P->strat_map, P->modes[m].via_strat);
                if (si >= 0 && !P->strats[si].is_lazy_cmp) {
                    fprintf(bo, "(state \"wh-watch\" 2 \"val-%s\")\n", P->modes[m].pred);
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
    if (legacy_close) {
        fputs("(func \"ask-lift\" \"val-lift\" 1 1)\n", bo);
        fputs("(state \"lifted-wrap\" 2 \"val-lift\")\n", bo);
        fputs("(func \"ask-abs\" \"val-abs\" 3 1)\n", bo);
    }
    for (int m = 0; m < P->nmodes; m++) {
        const TPMode *M = &P->modes[m];
        char ask_nm[128], ans_nm[128];
        tp_emit_ask_ans_names(M->pred, ask_nm, sizeof ask_nm, ans_nm, sizeof ans_nm, M->out_arity);
        int ia = M->in_arity + tp_mode_has_depth(P, M);
        fprintf(bo, "(func \"%s\" \"%s\" %d %d%s)\n", ask_nm, ans_nm, ia, M->out_arity, M->exported ? " export" : "");
        if (M->nondet) fprintf(bo, "(nondet \"%s\")\n", ask_nm);
        for (int i = 0; i < P->nfamilies; ++i) {
            if (strcmp(M->pred, P->families[i].predicate)) continue;
            fprintf(bo, "(assumed \"%s\" %d)\n", ask_nm, (int)tp_mode_has_depth(P, M));
            break;
        }
    }
    if (has_wh) fputs("(func \"ask-strategy-entry\" \"strategy-entry\" 1 1)\n", bo);
    for (int m = 0; m < P->nmodes; m++) {
        const TPMode *M = &P->modes[m];
        if (M->memo_size <= 0) continue;
        char ask_nm[128], ans_nm[128];
        tp_emit_ask_ans_names(M->pred, ask_nm, sizeof ask_nm, ans_nm, sizeof ans_nm, M->out_arity);
        if (M->via_strat) {
            int si = map_get(&P->strat_map, M->via_strat);
            if (si >= 0 && P->strats[si].is_lazy_cmp) {
                fprintf(bo, "(memo \"compare\" %d %s)\n", M->memo_size, M->memo_epoch ? "epoch" : "pure");
                continue;
            }
        }
        fprintf(bo, "(memo \"%s\" %d %s)\n", ask_nm, M->memo_size, M->memo_epoch ? "epoch" : "pure");
    }
}

static const TPCtor *strategy_constructor(TPProg *P, const Sx *pattern) {
    return pattern->k == SX_LIST && pattern->n && pattern->v[0]->k == SX_SYM ?
        tp_get_ctor(P, pattern->v[0]->s) : NULL;
}

static const char *strategy_binder(const TPField *field, const char *term_sort, const char *type_sort) {
    if (!field->is_bind) return "plain";
    if (!strcmp(field->binder_sort, term_sort)) return "term";
    if (type_sort && !strcmp(field->binder_sort, type_sort)) return "type";
    return NULL;
}

/* A native observation is licensed by the compiled strategy's constructor,
 * binder and rewrite shapes. It has no effect on a premise or firing. */
static const char *strategy_beta(TPProg *P, const TPStrat *head, const char *type_sort, const TPRewrite *rule) {
    const TPCtor *app = strategy_constructor(P, rule->lhs);
    if (!app || app->nfields != 2 || rule->lhs->n != 3 || rule->when_pred) return NULL;
    bool focus = false;
    for (int i = 0; i < head->nfocus; ++i)
        if (!strcmp(head->focus[i].ctor, app->name) && head->focus[i].field_idx == 0) focus = true;
    if (!focus) return NULL;
    const Sx *fn = rule->lhs->v[1];
    const TPCtor *lam = strategy_constructor(P, fn);
    if (!lam || !lam->nfields || fn->n != lam->nfields + 1) return NULL;
    const TPField *bound = &lam->fields[lam->nfields - 1];
    const char *kind = strategy_binder(bound, head->sort, type_sort);
    const Sx *body = fn->v[fn->n - 1];
    if (!kind || !tp_head(body, P->binder) || body->n != 2) return NULL;
    const Sx *opened = body->v[1], *rhs = rule->rhs;
    if (!tp_head(opened, "@apply") || opened->n != 3 || !tp_is_sym(opened->v[2], "^0") ||
        !tp_head(rhs, "@apply") || rhs->n != 3 || !tp_sx_eq(opened->v[1], rhs->v[1]) ||
        !tp_sx_eq(rule->lhs->v[2], rhs->v[2])) return NULL;
    if (!bound->binder_sort || strcmp(app->fields[1].sort, bound->binder_sort)) return NULL;
    if (!strcmp(kind, "term")) return "beta";
    if (!strcmp(kind, "type")) return "type-beta";
    return NULL;
}

static void emit_strategy_receipt_bindings(TPProg *P, FILE *out) {
    const TPStrat *lazy = NULL;
    for (int i = 0; i < P->nstrats; ++i)
        if (P->strats[i].is_lazy_cmp) {
            if (lazy) return;
            lazy = &P->strats[i];
        }
    if (!lazy) return;
    const TPStrat *head = &P->strats[map_get(&P->strat_map, lazy->base_strat)];
    if (!head->unfold_rw || !head->nfocus || strcmp(head->sort, lazy->sort)) return;
    const char *type_sort = NULL;
    for (int i = 0; i < head->nfocus; ++i) {
        const TPCtor *frame = tp_get_ctor(P, head->focus[i].ctor);
        if (frame->nfields != 2 || strcmp(frame->fields[0].sort, lazy->sort)) return;
        const char *sort = frame->fields[1].sort;
        if (!strcmp(sort, lazy->sort)) continue;
        if (type_sort && strcmp(type_sort, sort)) return;
        type_sort = sort;
    }
    const char *beta[16];
    for (int i = 0; i < head->nreduces; ++i) {
        beta[i] = strategy_beta(P, head, type_sort, &P->rws[map_get(&P->rw_map, head->reduces[i])]);
        if (!beta[i]) return;
    }
    for (int i = 0; i < head->nvalues; ++i) {
        const TPCtor *ctor = tp_get_ctor(P, head->values[i]);
        for (int f = 0; f < ctor->nfields; ++f)
            if (!strcmp(ctor->fields[f].sort, lazy->sort) &&
                !strategy_binder(&ctor->fields[f], lazy->sort, type_sort)) return;
    }
    const char *eta[16];
    for (int i = 0; i < lazy->netas; ++i) {
        const TPCtor *ctor = strategy_constructor(P, P->eqs[map_get(&P->eq_map, lazy->etas[i])].lhs);
        if (!ctor || !ctor->nfields) return;
        eta[i] = strategy_binder(&ctor->fields[ctor->nfields - 1], lazy->sort, type_sort);
        if (!eta[i] || !strcmp(eta[i], "plain")) return;
    }

    fputs("(strategy-receipts", out);
    for (int i = 0; i < head->nfocus; ++i) fprintf(out, " \"CekFrame_%s\"", head->focus[i].ctor);
    fputs(")\n", out);
    const char *head_mode = NULL;
    for (int m = 0; m < P->nmodes; ++m) {
        const TPMode *mode = &P->modes[m];
        if (!mode->via_strat) continue;
        if (!strcmp(mode->via_strat, head->name)) head_mode = mode->pred;
    }
    if (head_mode)
        fprintf(out, "(strategy-head-request \"ask-%s\")\n"
                     "(strategy-observe \"%s/done\" (head-ready))\n"
                     "(strategy-observe \"%s/unfold\" (head-unfold $sp $h $rk $b))\n",
                head_mode, head_mode, head_mode);
    for (int i = 0; i < head->nreduces; ++i) {
        fputs("(strategy-observe ", out);
        fput_cstring(out, head->reduces[i]);
        fprintf(out, " (%s $k))\n", beta[i]);
    }
    for (int i = 0; i < head->nvalues; ++i) {
        const TPCtor *ctor = tp_get_ctor(P, head->values[i]);
        fprintf(out, "(strategy-observe \"value/%s\" (fields", ctor->name);
        for (int f = 0; f < ctor->nfields; ++f)
            if (!strcmp(ctor->fields[f].sort, lazy->sort))
                fprintf(out, " (%d %s)", f, strategy_binder(&ctor->fields[f], lazy->sort, type_sort));
        fputs("))\n", out);
    }
    for (int i = 0; i < lazy->netas; ++i) {
        fprintf(out, "(strategy-observe \"%s/left\" (eta left %s))\n", lazy->etas[i], eta[i]);
        fprintf(out, "(strategy-observe \"%s/right\" (eta right %s))\n", lazy->etas[i], eta[i]);
    }
    for (int i = 0; i < lazy->nplains; ++i) {
        fprintf(out, "(strategy-observe \"unfold/%s/l\" (unfold left $sp $h $rk $bd))\n", lazy->plains[i]);
        fprintf(out, "(strategy-observe \"unfold/%s/r\" (unfold right $sp $h $rk $bd))\n", lazy->plains[i]);
    }
    fputs("(strategy-observe \"cmp/meet\" (head 1 left) (head 2 right))\n"
          "(strategy-observe \"cmp/meet-l\" (head 1 left))\n"
          "(strategy-observe \"cmp/meet-r\" (head 1 right))\n"
          "(strategy-observe \"pairs/yes\" (field))\n"
          "(strategy-observe \"along/yes\" (argument $m))\n"
          "(strategy-observe \"spine/head\" (save-spine))\n"
          "(strategy-observe \"differ/unfold\" (restore-spine) (unfold left $k $h $rk $bd) (unfold right $l $h $rk $bd))\n"
          "(strategy-observe \"first/right\" (unfold right $l $g $r2 $b2))\n"
          "(strategy-observe \"first/left\" (unfold left $k $h $r1 $b1))\n"
          "(strategy-observe \"same-rank/left\" (unfold left $k $h $rk $b1))\n"
          "(strategy-observe \"only/right\" (unfold right $l $g $rk $b2))\n"
          "(strategy-observe \"only/left\" (unfold left $k $h $rk $b1))\n", out);
}

void compile_tcalc_paper(const char *input_path, const char *emit_flat_tcalc,
                         const char *emit_bindings, const char *emit_c_path,
                         const char *emit_h_path, const char *binder_rt_inc,
                         const char *emit_reference_path, const char *emit_call_schedule,
                         bool discard_step_outputs, const char *split_command_input,
                         bool trace_call_ports, bool checked_admissions) {
    TPProg P = {.trace_call_ports = trace_call_ports};
    P.binder = xstrdup("lam");
    P.store_mode = xstrdup("set");
    P.prefix = xstrdup("tbp_");

    char *src = tp_read_file(input_path);
    const char *p = src;
    int n_infer = 0, n_admit = 0;
    for (;;) {
        Sx *x = tp_sx_read(&p);
        if (!x) break;
        if (discard_step_outputs && identifier_uses(x, "step-out"))
            die("tcalc-paper: cannot discard admission outputs while the input uses step-out");
        if (x->k == SX_SYM && strcmp(x->s, ",") == 0) die("tcalc-paper: `,` is the tuple marker, not a symbol");
        if (tp_head(x, "space") && x->n == 2) {
            P.store_mode = xstrdup(sx_atom(x->v[1], "space"));
        } else if (tp_head(x, "native-binder") && x->n == 2) {
            P.binder = xstrdup(sx_atom(x->v[1], "binder"));
        } else if (tp_head(x, "fresh-names")) {
            if (x->n != 2 || !tp_is_sym(x->v[1], "owned"))
                die("tcalc-paper: fresh-names expects owned");
            P.owned_fresh = true;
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
        } else if (tp_head(x, "host-rel") && (x->n == 3 || x->n == 4)) {
            TPHostRel h = {.name = xstrdup(sx_atom(x->v[1], "host-rel"))};
            if (x->n == 3) h.arity = atoi(sx_atom(x->v[2], "arity"));
            else {
                if (!tp_head(x->v[2], "in") || !tp_head(x->v[3], "out"))
                    die("tcalc-paper: %s requires (in ...) and (out ...)", h.name);
                h.outputs = x->v[3]->n - 1;
                h.arity = x->v[2]->n - 1 + h.outputs;
                if (h.outputs > UINT8_MAX) die("tcalc-paper: %s has too many host outputs", h.name);
            }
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
            TPClosure cl = {xstrdup(sx_atom(x->v[1], "transform")), xstrdup(sx_atom(x->v[2], "edge")),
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
        } else if (tp_head(x, "transform")) {
            Sx *rr = tp_list_new(x->n);
            for (int i = 0; i < x->n; i++)
                rr->v[i] = (i < 2) ? tp_clone(x->v[i]) : tp_desugar_term(&P, x->v[i]);
            VEC_PUSH(P.raw_rules, P.nraw, P.rawcap, rr);
        } else if (tp_head(x, "strategy")) {
            parse_strategy(&P, x);
        } else if (tp_head(x, "mode")) {
            parse_mode(&P, x);
        } else if (tp_head(x, "family") && x->n == 3) {
            TPFamily family = {sx_atom(x->v[1], "family"), sx_atom(x->v[2], "family judgment")};
            if (map_get(&P.family_map, family.name) >= 0)
                die("tcalc-paper: duplicate family %s", family.name);
            map_put(&P.family_map, family.name, P.nfamilies);
            VEC_PUSH(P.families, P.nfamilies, P.family_cap, family);
        } else if (tp_head(x, "induction") && x->n == 6) {
            TPInduction induction = {sx_atom(x->v[1], "inductive sort"), sx_atom(x->v[2], "induction judgment"),
                sx_atom(x->v[3], "case judgment"), sx_atom(x->v[4], "variable family"),
                sx_atom(x->v[5], "hypothesis family")};
            VEC_PUSH(P.inductions, P.ninductions, P.induction_cap, induction);
        } else if (tp_head(x, "congruence") && x->n == 3) {
            TPCongruence congruence = {sx_atom(x->v[1], "congruence judgment"), sx_atom(x->v[2], "congruence sort")};
            VEC_PUSH(P.congruences, P.ncongruences, P.congruence_cap, congruence);
        } else {
            die("tcalc-paper: unrecognized top-level form");
        }
    }
    free(src);

    const TPCtor *binder = tp_get_ctor(&P, P.binder);
    if (binder && binder->collection)
        die("tcalc-paper: collection %s collides with the native binder", binder->name);
    for (int i = 0; i < P.ncarriers; i++) {
        const TcEachCarrier *carrier = &P.carriers[i];
        const TPCtor *head = tp_get_ctor(&P, carrier->head);
        if (carrier->kind == TC_EACH_SPINE) {
            const TPCtor *end = tp_get_ctor(&P, carrier->nil);
            if (!head || head->arity != 2 || !end || end->arity != 0)
                die("tcalc-paper: spine carrier needs declarations for %s/2 and %s/0", carrier->head, carrier->nil);
        } else if (!head || !head->collection) {
            die("tcalc-paper: carrier %s needs a collection declaration", carrier->head);
        }
    }
    allow_assumptions(&P);
    if (P.ninductions || P.ncongruences)
        for (int i = 0; i < P.nctors; ++i)
            if (tp_get_ctor(&P, P.ctors[i].name) != &P.ctors[i])
                die("tcalc-paper: duplicate signature head %s in a derived rule family", P.ctors[i].name);
    expand_inductions(&P);
    expand_congruences(&P);
    if (P.nfamilies && emit_flat_tcalc)
        die("tcalc-paper: family contexts require the paper call plan");
    if (P.owned_fresh && emit_flat_tcalc)
        die("tcalc-paper: owned fresh names require the paper call plan");
    rewrite_store_sets(&P);
    if (split_command_input) {
        propagate_fresh(&P);
        split_command_inputs(&P, split_command_input);
    }
    apply_admit_steps(&P, discard_step_outputs);
    const int authored_rules = P.nrules;
    if (P.ncarriers)
        for (int i = 0; i < authored_rules; i++)
            for (int j = 0; j < P.rules[i].nprems; j++)
                lower_each_reads(&P, P.rules[i].prems[j]);
    if (P.has_each && emit_flat_tcalc)
        die("tcalc-paper: each uses the direct paper call plan");
    propagate_fresh(&P);
    bool check_memo = false;
    for (int i = 0; i < P.nmodes; ++i) check_memo |= P.modes[i].memo_size != 0;
    int reference_gen_id = P.gen_id;
    bool reference_needs_abs = P.needs_abs;
    if (emit_reference_path && !check_memo) {
        int prior = P.gen_id;
        bool needs_abs = P.needs_abs;
        emit_paper_reference(&P, emit_reference_path);
        P.gen_id = prior;
        P.needs_abs = needs_abs;
    }
    if (emit_reference_path && !check_memo && !emit_c_path && !emit_bindings && !emit_flat_tcalc) return;

    /* Emit flat .tcalc into memory first (atomic output on refusal). */
    char *fbuf = NULL; size_t flen = 0;
    FILE *fo = open_memstream(&fbuf, &flen);
    if (!fo) die("tcalc-paper: open_memstream failed");
    const char *bn = strrchr(input_path, '/');
    fprintf(fo, "; Flat Transform rules lowered generically by rulec --tcalc-paper from %s\n",
            bn ? bn + 1 : input_path);
    fprintf(fo, "(space %s)\n(native-binder %s)\n", P.store_mode, P.binder);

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

    TcPremisedRule *plans = P.nrules ? xmalloc((size_t)P.nrules * sizeof(*plans)) : NULL;
    TPPremises *premises = P.nrules ? xmalloc((size_t)P.nrules * sizeof(*premises)) : NULL;
    for (int i = 0; i < P.nrules; i++) {
        plans[i] = (TcPremisedRule){0};
        premises[i] = prepare_rule(&P, &P.rules[i], &plans[i], false);
    }

    fclose(fo);

    char *raw = NULL;
    size_t raw_len = 0;
    FILE *ro = open_memstream(&raw, &raw_len);
    if (!ro) die("tcalc-paper: open_memstream failed");
    if (P.nraw > 0) {
        fputs("\n; ---- Authored flat rules (collectors / closures) ----\n", ro);
        for (int i = 0; i < P.nraw; i++) {
            tp_print_sx(ro, P.raw_rules[i]);
            fputc('\n', ro);
            P.emitted_flat_rules++;
        }
    }
    fclose(ro);

    int n_authored = P.nrws + P.neqs + n_infer + n_admit + P.nraw + P.ninductions + P.ncongruences;
    if (emit_c_path || check_memo) {
        char *bbuf = NULL;
        size_t blen = 0;
        FILE *bindings = open_memstream(&bbuf, &blen);
        if (!bindings) die("tcalc-paper: open_memstream failed");
        emit_paper_bindings(&P, bindings, bn ? bn + 1 : input_path, has_wh, has_lc, has_eta, uf_pred, false, true);
        if (checked_admissions && has_wh && has_lc) emit_strategy_receipt_bindings(&P, bindings);
        fclose(bindings);
        TcPremisedRule *native_plans = pack_collection_plans(&P, plans);
        char *native_helpers = pack_collection_helpers(&P, fbuf);
        char *native_store = pack_collection_helpers(&P, raw);
        compile_tcalc_premises(input_path, P.binder, native_plans, P.nrules, native_helpers, native_store, bbuf,
                               emit_c_path, emit_h_path, binder_rt_inc, emit_call_schedule,
                               trace_call_ports, checked_admissions);
        if (native_helpers != fbuf) free(native_helpers);
        if (native_store != raw) free(native_store);
        if (native_plans != plans) free(native_plans);
        free(bbuf);
        if (emit_c_path)
            fprintf(stderr, "rulec --tcalc-paper: %d authored rules, %d strategies, %d direct inference/admission plans\n",
                    n_authored, P.nstrats, P.nrules);
    }
    if (emit_reference_path && check_memo) {
        int prior = P.gen_id;
        bool needs_abs = P.needs_abs;
        P.gen_id = reference_gen_id;
        P.needs_abs = reference_needs_abs;
        emit_paper_reference(&P, emit_reference_path);
        P.gen_id = prior;
        P.needs_abs = needs_abs;
    }
    if (emit_bindings) {
        FILE *bindings = fopen(emit_bindings, "w");
        if (!bindings) die("tcalc-paper: cannot open %s", emit_bindings);
        emit_paper_bindings(&P, bindings, bn ? bn + 1 : input_path, has_wh, has_lc, has_eta, uf_pred, P.needs_abs, false);
        if (fclose(bindings) != 0) die("tcalc-paper: failed writing %s", emit_bindings);
    }
    if (emit_flat_tcalc) {
        char *comparison = NULL;
        size_t length = 0;
        FILE *out = open_memstream(&comparison, &length);
        if (!out) die("tcalc-paper: open_memstream failed");
        fwrite(fbuf, 1, flen, out);
        if (P.needs_abs) emit_generic_abstract_rules(&P, out);
        fputs("\n; ---- Lowered inference & admission rules ----\n", out);
        for (int i = 0; i < P.nrules; i++) print_demand_rule(&P, out, &plans[i], premises[i]);
        fwrite(raw, 1, raw_len, out);
        fclose(out);
        write_string_file(emit_flat_tcalc, comparison, length);
        free(comparison);
        fprintf(stderr, "rulec --tcalc-paper: %d authored rules + %d strategies -> %d comparison rules\n",
                n_authored, P.nstrats, P.emitted_flat_rules);
    }

    if (trace_call_ports) {
        for (int i = 0; i < P.nrules; ++i) {
            free(plans[i].read_positions);
            for (int j = 0; j < premises[i].npaths; ++j) free(premises[i].fresh_paths[j]);
            free(premises[i].fresh_paths);
        }
    }
    free(premises);
    free(plans);
    free(raw);
    free(fbuf);
}
