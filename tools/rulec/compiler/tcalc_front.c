/* tcalc_front.c - generic demand-mode first-order .tcalc frontend for rulec.
 *
 * Reads a first-order Transform rule set written in demand/value form:
 *   - (transform L (read PREV) (make (demand CALL)))           [ask rule]
 *   - (transform L (read PREV (value CALL TGT)) (make STEP))   [call continuation step]
 *   - (transform L (read PREV (REL a0 ... ak)) (make STEP))    [host relation query step]
 *   - (transform L (read PREV) (make (value LHS RHS)))         [final answer rule]
 *
 * Unwinds every linear continuation chain structurally (defunctionalized CPS back
 * to direct-style rulec IR), checks that every call premise is backed by a matching
 * ask rule and that every input rule participates, and infers principal monomorphic
 * sorts via union-find unification.
 *
 * The resulting IR passes through rulec's standard checks, decision DAG compilation,
 * binding table, C back end, and (via --emit-wire) independent rulec_validate check.
 */
#include "rulec.h"

/* ---- comment-aware S-expression reader ---- */

static void tc_skip_ws(const char **pp) {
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

static Sx *tc_sx_read(const char **pp) {
    tc_skip_ws(pp);
    const char *p = *pp;
    if (!*p) return NULL;
    Sx *x = xcalloc(1, sizeof *x);
    if (*p == '(') {
        p++;
        int cap = 0;
        x->k = SX_LIST;
        for (;;) {
            *pp = p;
            tc_skip_ws(pp);
            p = *pp;
            if (!*p) die("tcalc: unterminated list");
            if (*p == ')') { p++; break; }
            Sx *e = tc_sx_read(pp);
            p = *pp;
            VEC_PUSH(x->v, x->n, cap, e);
        }
    } else if (*p == '"') {
        p++;
        size_t cap = 16, n = 0;
        char *b = xmalloc(cap);
        while (*p != '"') {
            if (!*p) die("tcalc: unterminated string");
            char c = *p++;
            if (c == '\\') {
                c = *p++;
                if (c == 'n') c = '\n';
                else if (c == 't') c = '\t';
                else if (c == 'r') c = '\r';
                else if (c != '"' && c != '\\') die("tcalc: unsupported escape \\%c", c);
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
        die("tcalc: unexpected ')'");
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

static bool tc_is_var(const Sx *x) {
    return x && x->k == SX_SYM && x->s[0] == '$' && x->s[1] != '\0';
}

static bool tc_is_bvar(const Sx *x) {
    return x && x->k == SX_SYM && x->s[0] == '^' && x->s[1] != '\0';
}

static const char *tc_head_name(const Sx *x) {
    if (!x) return NULL;
    if (x->k == SX_LIST && x->n >= 1 && x->v[0]->k == SX_SYM && !tc_is_var(x->v[0]))
        return x->v[0]->s;
    if (x->k == SX_SYM && !tc_is_var(x))
        return x->s;
    return NULL;
}

static int tc_arity(const Sx *x) {
    if (x->k == SX_LIST) return x->n - 1;
    return 0;
}

static Sx *tc_arg(const Sx *x, int i) {
    return x->v[i + 1];
}

static bool tc_sx_eq(const Sx *a, const Sx *b) {
    if (a == b) return true;
    if (!a || !b || a->k != b->k) return false;
    if (a->k == SX_LIST) {
        if (a->n != b->n) return false;
        for (int i = 0; i < a->n; i++)
            if (!tc_sx_eq(a->v[i], b->v[i])) return false;
        return true;
    }
    return a->n == b->n && memcmp(a->s, b->s, (size_t)a->n) == 0;
}

static void tc_reject_binders(const char *label, const Sx *x) {
    if (!x) return;
    if (tc_is_bvar(x))
        die("tcalc rule %s: bound index %s requires --tcalc-binder", label, x->s);
    if (x->k == SX_STR)
        die("tcalc rule %s: string literal \"%s\" not supported in first-order demand mode (use --tcalc-binder)", label, x->s);
    if (x->k == SX_LIST) {
        if (x->n == 0) die("tcalc rule %s: empty expression ()", label);
        if (x->v[0]->k != SX_SYM || tc_is_var(x->v[0]))
            die("tcalc rule %s: non-symbol expression head", label);
        const char *h = x->v[0]->s;
        if (!strcmp(h, "lam") || !strcmp(h, "@apply") || !strcmp(h, "@text"))
            die("tcalc rule %s: binder form (%s ...) requires --tcalc-binder", label, h);
        for (int i = 1; i < x->n; i++) tc_reject_binders(label, x->v[i]);
    }
}

/* ---- one-way pattern matching & substitution ---- */

typedef struct {
    char **names;
    Sx **vals;
    int len, cap;
} VarSub;

static Sx *vsub_get(const VarSub *sub, const char *name) {
    for (int i = 0; i < sub->len; i++)
        if (!strcmp(sub->names[i], name)) return sub->vals[i];
    return NULL;
}

static void vsub_put(VarSub *sub, const char *name, Sx *val) {
    if (sub->len == sub->cap) {
        sub->cap = sub->cap ? sub->cap * 2 : 16;
        sub->names = xrealloc(sub->names, (size_t)sub->cap * sizeof(char *));
        sub->vals = xrealloc(sub->vals, (size_t)sub->cap * sizeof(Sx *));
    }
    sub->names[sub->len] = xstrdup(name);
    sub->vals[sub->len] = val;
    sub->len++;
}

static void vsub_free(VarSub *sub) {
    for (int i = 0; i < sub->len; i++) free(sub->names[i]);
    free(sub->names);
    free(sub->vals);
    memset(sub, 0, sizeof *sub);
}

static bool tc_match(const Sx *pat, Sx *inst, VarSub *sub) {
    if (tc_is_var(pat)) {
        Sx *prev = vsub_get(sub, pat->s);
        if (prev) return tc_sx_eq(prev, inst);
        vsub_put(sub, pat->s, inst);
        return true;
    }
    if (pat->k == SX_SYM && inst->k == SX_SYM)
        return !strcmp(pat->s, inst->s);
    if (pat->k == SX_LIST && inst->k == SX_LIST && pat->n == inst->n) {
        if (pat->v[0]->k != SX_SYM || inst->v[0]->k != SX_SYM || strcmp(pat->v[0]->s, inst->v[0]->s))
            return false;
        for (int i = 1; i < pat->n; i++)
            if (!tc_match(pat->v[i], inst->v[i], sub)) return false;
        return true;
    }
    return false;
}

static Sx *tc_apply_sub(const Sx *t, VarSub *sub, int *fresh_counter) {
    if (tc_is_var(t)) {
        Sx *v = vsub_get(sub, t->s);
        if (v) return v;
        char buf[64];
        snprintf(buf, sizeof buf, "$_tc%d", (*fresh_counter)++);
        Sx *nv = xcalloc(1, sizeof *nv);
        nv->k = SX_SYM;
        nv->s = xstrdup(buf);
        nv->n = (int)strlen(buf);
        vsub_put(sub, t->s, nv);
        return nv;
    }
    if (t->k != SX_LIST) return (Sx *)t;
    Sx *r = xcalloc(1, sizeof *r);
    r->k = SX_LIST;
    r->n = t->n;
    r->v = xcalloc((size_t)t->n, sizeof(Sx *));
    r->v[0] = t->v[0];
    for (int i = 1; i < t->n; i++)
        r->v[i] = tc_apply_sub(t->v[i], sub, fresh_counter);
    return r;
}

/* ---- parsed .tcalc rules ---- */

enum { TRK_ASK, TRK_STEP, TRK_FINAL };

typedef struct {
    char *label;
    int kind;
    Sx *r0, *r1;
    Sx *mk;
    bool used;
    int next_by_head;
} TcRule;

typedef struct {
    bool is_rel;
    Sx *src;     /* call term or rel term */
    Sx *tgt;     /* call target pattern (NULL for rel) */
} FoldPrem;

typedef struct {
    char *label;
    Sx *lhs;
    Sx *rhs;
    FoldPrem *prems;
    int np;
} FoldRule;

/* ---- union-find sort inference ---- */

static int *uf_parent;
static int uf_len, uf_cap;

static int uf_new(void) {
    int id = uf_len;
    VEC_PUSH(uf_parent, uf_len, uf_cap, id);
    return id;
}

static int uf_find(int x) {
    int r = x;
    while (uf_parent[r] != r) r = uf_parent[r];
    while (uf_parent[x] != r) {
        int n = uf_parent[x];
        uf_parent[x] = r;
        x = n;
    }
    return r;
}

static void uf_union(int a, int b) {
    int ra = uf_find(a), rb = uf_find(b);
    if (ra != rb) uf_parent[rb] = ra;
}

typedef struct {
    char *name;
    int arity;
    int ret_uf;
    int *arg_uf;
    bool is_head;
} InfCtor;

typedef struct {
    char *name;
    int arity;
    int *arg_uf;
} InfRel;

static InfCtor *ictors;
static int nictors, ictorcap;
static Map ictor_map;

static InfRel *irels;
static int nirels, irelcap;
static Map irel_map;

static int inf_ctor(const char *name, int arity, const char *label) {
    int id = map_get(&ictor_map, name);
    if (id >= 0) {
        if (ictors[id].arity != arity)
            die("tcalc rule %s: constructor %s used with arity %d and %d", label, name, ictors[id].arity, arity);
        return id;
    }
    InfCtor c = {0};
    c.name = xstrdup(name);
    c.arity = arity;
    c.ret_uf = uf_new();
    if (arity > 0) {
        c.arg_uf = xcalloc((size_t)arity, sizeof(int));
        for (int i = 0; i < arity; i++) c.arg_uf[i] = uf_new();
    }
    id = nictors;
    map_put(&ictor_map, c.name, id);
    VEC_PUSH(ictors, nictors, ictorcap, c);
    return id;
}

static int inf_rel(const char *name, int arity, const char *label) {
    int id = map_get(&irel_map, name);
    if (id >= 0) {
        if (irels[id].arity != arity)
            die("tcalc rule %s: relation %s used with arity %d and %d", label, name, irels[id].arity, arity);
        return id;
    }
    InfRel r = {0};
    r.name = xstrdup(name);
    r.arity = arity;
    if (arity > 0) {
        r.arg_uf = xcalloc((size_t)arity, sizeof(int));
        for (int i = 0; i < arity; i++) r.arg_uf[i] = uf_new();
    }
    id = nirels;
    map_put(&irel_map, r.name, id);
    VEC_PUSH(irels, nirels, irelcap, r);
    return id;
}

typedef struct {
    char **raw;
    int *uf;
    int len, cap;
} RuleVars;

static int rvar_uf(RuleVars *rv, const char *raw) {
    for (int i = 0; i < rv->len; i++)
        if (!strcmp(rv->raw[i], raw)) return rv->uf[i];
    if (rv->len == rv->cap) {
        rv->cap = rv->cap ? rv->cap * 2 : 16;
        rv->raw = xrealloc(rv->raw, (size_t)rv->cap * sizeof(char *));
        rv->uf = xrealloc(rv->uf, (size_t)rv->cap * sizeof(int));
    }
    int u = uf_new();
    rv->raw[rv->len] = xstrdup(raw);
    rv->uf[rv->len] = u;
    rv->len++;
    return u;
}

static int rvar_idx(const RuleVars *rv, const char *raw) {
    for (int i = 0; i < rv->len; i++)
        if (!strcmp(rv->raw[i], raw)) return i;
    return -1;
}

static int inf_term(const Sx *t, RuleVars *rv, const char *label) {
    if (tc_is_var(t)) return rvar_uf(rv, t->s);
    const char *h = tc_head_name(t);
    if (!h) die("tcalc rule %s: malformed term", label);
    int ar = tc_arity(t);
    int cid = inf_ctor(h, ar, label);
    for (int i = 0; i < ar; i++)
        uf_union(ictors[cid].arg_uf[i], inf_term(tc_arg(t, i), rv, label));
    return ictors[cid].ret_uf;
}

static Pat *pat_from_tc(const Sx *t, const RuleVars *rv, const Rule *r) {
    Pat *p = xcalloc(1, sizeof *p);
    if (tc_is_var(t)) {
        int vi = rvar_idx(rv, t->s);
        if (vi < 0) die("tcalc internal: missing variable %s in %s", t->s, r->label);
        p->var = vi;
        p->sort = r->vs[vi];
        return p;
    }
    const char *h = tc_head_name(t);
    int cid = map_get(&ctor_map, h);
    if (cid < 0) die("tcalc internal: missing constructor %s in %s", h, r->label);
    int ar = tc_arity(t);
    p->var = -1;
    p->ctor = cid;
    p->n = ar;
    p->sort = ctors[cid].sort;
    p->k = xcalloc((size_t)(ar ? ar : 1), sizeof(Pat *));
    for (int i = 0; i < ar; i++)
        p->k[i] = pat_from_tc(tc_arg(t, i), rv, r);
    return p;
}

static char *make_sort_name(const char *seed, const Map *used) {
    char base[128];
    size_t j = 0;
    base[j++] = 'S';
    base[j++] = '_';
    for (const char *p = seed; *p && j + 16 < sizeof base; p++)
        base[j++] = (isalnum((unsigned char)*p) || *p == '_') ? *p : '_';
    base[j] = 0;
    if (map_get(used, base) < 0) return xstrdup(base);
    for (int k = 2;; k++) {
        char buf[160];
        snprintf(buf, sizeof buf, "%s_%d", base, k);
        if (map_get(used, buf) < 0) return xstrdup(buf);
    }
}

void load_tcalc_demand(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) die("cannot open %s", path);
    size_t cap = 1 << 20, n = 0;
    char *buf = xmalloc(cap);
    for (;;) {
        if (n + 65536 > cap) { cap *= 2; buf = xrealloc(buf, cap); }
        size_t r = fread(buf + n, 1, cap - n - 1, f);
        if (!r) break;
        n += r;
    }
    buf[n] = 0;
    fclose(f);

    /* Capture leading "; source-digest <hex>" comment when --source-digest is unset. */
    if (!source_digest && !strncmp(buf, "; source-digest ", 16)) {
        const char *s = buf + 16;
        const char *e = s;
        while (*e && !isspace((unsigned char)*e)) e++;
        if (e > s) {
            char *d = strndup(s, (size_t)(e - s));
            if (!d) die("out of memory");
            source_digest = d;
        }
    }

    TcRule *tr = NULL;
    int ntr = 0, trcap = 0;
    Map step_heads = {0};
    Map ask_heads = {0};

    const char *p = buf;
    for (;;) {
        Sx *x = tc_sx_read(&p);
        if (!x) break;
        if (sx_head(x, "tcalc") || sx_head(x, "space") || sx_head(x, "step")) {
            if (sx_head(x, "space") && (x->n != 2 || !sx_is_sym(x->v[1], "set")))
                die("tcalc: demand mode expects (space set)");
            continue;
        }
        if (sx_head(x, "native-binder"))
            die("tcalc: (native-binder ...) requires --tcalc-binder");
        if (!sx_head(x, "transform") || x->n < 4)
            die("tcalc: demand mode expects (transform LABEL (read ...) (make ...))");
        const char *label = sx_atom(x->v[1], "transform label");
        Sx *reads[4] = {0};
        int nr = 0;
        Sx *makes[4] = {0};
        int nm = 0;
        for (int i = 2; i < x->n; i++) {
            Sx *cl = x->v[i];
            if (sx_head(cl, "read")) {
                for (int j = 1; j < cl->n; j++) {
                    if (nr >= 4) die("tcalc rule %s: too many read atoms for demand mode", label);
                    reads[nr++] = cl->v[j];
                }
            } else if (sx_head(cl, "make")) {
                for (int j = 1; j < cl->n; j++) {
                    if (nm >= 4) die("tcalc rule %s: too many make atoms for demand mode", label);
                    makes[nm++] = cl->v[j];
                }
            } else if (sx_head(cl, "take") || sx_head(cl, "check")) {
                die("tcalc rule %s: (%s ...) requires --tcalc-binder", label, cl->v[0]->s);
            } else {
                die("tcalc rule %s: unsupported clause", label);
            }
        }
        if (nm != 1) die("tcalc rule %s: demand mode requires exactly 1 make atom", label);
        for (int i = 0; i < nr; i++) tc_reject_binders(label, reads[i]);
        tc_reject_binders(label, makes[0]);

        TcRule rec = {0};
        rec.label = xstrdup(label);
        rec.mk = makes[0];
        rec.next_by_head = -1;
        int idx = ntr;
        if (sx_head(makes[0], "demand")) {
            if (makes[0]->n != 2 || nr != 1)
                die("tcalc rule %s: malformed ask rule", label);
            rec.kind = TRK_ASK;
            rec.r0 = reads[0];
            const char *rh = tc_head_name(reads[0]);
            if (!rh) die("tcalc rule %s: malformed read atom", label);
            int prev = map_get(&ask_heads, rh);
            rec.next_by_head = prev;
            map_put(&ask_heads, rh, idx);
        } else if (sx_head(makes[0], "value")) {
            if (makes[0]->n != 3 || nr != 1)
                die("tcalc rule %s: malformed final value rule", label);
            rec.kind = TRK_FINAL;
            rec.r0 = reads[0];
        } else {
            if (nr != 2)
                die("tcalc rule %s: continuation step rule must read exactly 2 atoms (got %d)", label, nr);
            rec.kind = TRK_STEP;
            rec.r0 = reads[0];
            rec.r1 = reads[1];
            const char *mh = tc_head_name(makes[0]);
            if (!mh) die("tcalc rule %s: malformed step head", label);
            int prev = map_get(&step_heads, mh);
            rec.next_by_head = prev;
            map_put(&step_heads, mh, idx);
        }
        VEC_PUSH(tr, ntr, trcap, rec);
    }

    /* Fold every final value rule backward along its linear continuation chain. */
    FoldRule *fr = NULL;
    int nfr = 0, frcap = 0;
    int fresh_counter = 0;
    int total_call_prems = 0, total_rel_prems = 0;

    for (int i = 0; i < ntr; i++) {
        if (tr[i].kind != TRK_FINAL) continue;
        tr[i].used = true;
        Sx *lhs = tr[i].mk->v[1];
        Sx *rhs = tr[i].mk->v[2];
        Sx *cur = tr[i].r0;

        FoldPrem *rev = NULL;
        int nrev = 0, revcap = 0;
        int depth = 0;

        while (!sx_head(cur, "demand")) {
            if (++depth > ntr)
                die("tcalc rule %s: cycle detected while unwinding continuation chain", tr[i].label);
            const char *ch = tc_head_name(cur);
            if (!ch) die("tcalc rule %s: malformed continuation atom", tr[i].label);
            int match_si = -1;
            VarSub best_sub = {0};
            for (int si = map_get(&step_heads, ch); si >= 0; si = tr[si].next_by_head) {
                VarSub sub = {0};
                if (tc_match(tr[si].mk, cur, &sub)) {
                    if (match_si >= 0)
                        die("tcalc rule %s: ambiguous continuation producer for %s (%s vs %s)",
                            tr[i].label, ch, tr[match_si].label, tr[si].label);
                    match_si = si;
                    best_sub = sub;
                } else {
                    vsub_free(&sub);
                }
            }
            if (match_si < 0)
                die("tcalc rule %s: no continuation step produces %s", tr[i].label, ch);
            tr[match_si].used = true;
            Sx *prev = tc_apply_sub(tr[match_si].r0, &best_sub, &fresh_counter);
            Sx *prem = tc_apply_sub(tr[match_si].r1, &best_sub, &fresh_counter);
            vsub_free(&best_sub);

            FoldPrem fp = {0};
            if (sx_head(prem, "value")) {
                if (prem->n != 3) die("tcalc rule %s: malformed value premise", tr[match_si].label);
                /* Verify a matching ask rule produces (demand CALL) whenever prev holds. */
                const char *ph = tc_head_name(prev);
                bool found_ask = false;
                for (int ai = map_get(&ask_heads, ph); ai >= 0; ai = tr[ai].next_by_head) {
                    VarSub asub = {0};
                    if (tc_match(tr[ai].r0, prev, &asub) && tc_match(tr[ai].mk->v[1], prem->v[1], &asub)) {
                        tr[ai].used = true;
                        found_ask = true;
                    }
                    vsub_free(&asub);
                }
                if (!found_ask)
                    die("tcalc rule %s: call premise in step %s has no matching ask rule",
                        tr[i].label, tr[match_si].label);
                fp.is_rel = false;
                fp.src = prem->v[1];
                fp.tgt = prem->v[2];
                total_call_prems++;
            } else {
                const char *rh = tc_head_name(prem);
                if (!rh || !strcmp(rh, "demand") || map_get(&step_heads, rh) >= 0)
                    die("tcalc rule %s: unsupported premise %s in step %s",
                        tr[i].label, rh ? rh : "?", tr[match_si].label);
                fp.is_rel = true;
                fp.src = prem;
                total_rel_prems++;
            }
            VEC_PUSH(rev, nrev, revcap, fp);
            cur = prev;
        }
        if (cur->n != 2 || !tc_sx_eq(cur->v[1], lhs))
            die("tcalc rule %s: demand root does not match final value left side", tr[i].label);

        FoldRule rec = {0};
        rec.label = tr[i].label;
        rec.lhs = lhs;
        rec.rhs = rhs;
        rec.np = nrev;
        if (nrev > 0) {
            rec.prems = xcalloc((size_t)nrev, sizeof(FoldPrem));
            for (int k = 0; k < nrev; k++) rec.prems[k] = rev[nrev - 1 - k];
        }
        free(rev);
        VEC_PUSH(fr, nfr, frcap, rec);
    }

    int orphan = 0;
    for (int i = 0; i < ntr; i++) {
        if (!tr[i].used) {
            if (orphan < 10)
                fprintf(stderr, "rulec: tcalc orphan rule not reached by any final value rule: %s\n", tr[i].label);
            orphan++;
        }
    }
    if (orphan) die("tcalc: %d unused rule(s) in demand-mode input", orphan);

    /* Reset sort-inference state and infer principal monomorphic sorts. */
    uf_len = 0;
    nictors = 0;
    memset(&ictor_map, 0, sizeof ictor_map);
    nirels = 0;
    memset(&irel_map, 0, sizeof irel_map);

    RuleVars *rvs = xcalloc((size_t)(nfr ? nfr : 1), sizeof(RuleVars));
    for (int i = 0; i < nfr; i++) {
        const char *lh = tc_head_name(fr[i].lhs);
        if (!lh) die("tcalc rule %s: malformed left side", fr[i].label);
        int luf = inf_term(fr[i].lhs, &rvs[i], fr[i].label);
        ictors[map_get(&ictor_map, lh)].is_head = true;
        for (int j = 0; j < fr[i].np; j++) {
            FoldPrem *fp = &fr[i].prems[j];
            if (fp->is_rel) {
                const char *rh = tc_head_name(fp->src);
                int rar = tc_arity(fp->src);
                int rid = inf_rel(rh, rar, fr[i].label);
                for (int a = 0; a < rar; a++)
                    uf_union(irels[rid].arg_uf[a], inf_term(tc_arg(fp->src, a), &rvs[i], fr[i].label));
            } else {
                int suf = inf_term(fp->src, &rvs[i], fr[i].label);
                int tuf = inf_term(fp->tgt, &rvs[i], fr[i].label);
                uf_union(suf, tuf);
            }
        }
        int ruf = inf_term(fr[i].rhs, &rvs[i], fr[i].label);
        uf_union(luf, ruf);
    }

    /* Map each reachable union-find representative to a rulec Sort. */
    int *rep_to_sort = xmalloc((size_t)(uf_len ? uf_len : 1) * sizeof(int));
    for (int i = 0; i < uf_len; i++) rep_to_sort[i] = -1;

    /* Prefer naming each sort after its first data constructor (or first head if data-less). */
    const char **rep_seed = xcalloc((size_t)(uf_len ? uf_len : 1), sizeof(char *));
    for (int pass = 0; pass < 2; pass++) {
        for (int c = 0; c < nictors; c++) {
            if (pass == 0 && ictors[c].is_head) continue;
            int r = uf_find(ictors[c].ret_uf);
            if (!rep_seed[r]) rep_seed[r] = ictors[c].name;
        }
    }
    for (int c = 0; c < nictors; c++) {
        int r = uf_find(ictors[c].ret_uf);
        if (rep_to_sort[r] < 0) {
            Sort s = {0};
            s.name = make_sort_name(rep_seed[r] ? rep_seed[r] : ictors[c].name, &sort_map);
            rep_to_sort[r] = nsorts;
            map_put(&sort_map, s.name, nsorts);
            VEC_PUSH(sorts, nsorts, sortcap, s);
        }
        for (int a = 0; a < ictors[c].arity; a++) {
            int ar = uf_find(ictors[c].arg_uf[a]);
            if (rep_to_sort[ar] < 0) {
                Sort s = {0};
                char seed[128];
                snprintf(seed, sizeof seed, "%s_a%d", ictors[c].name, a);
                s.name = make_sort_name(rep_seed[ar] ? rep_seed[ar] : seed, &sort_map);
                rep_to_sort[ar] = nsorts;
                map_put(&sort_map, s.name, nsorts);
                VEC_PUSH(sorts, nsorts, sortcap, s);
            }
        }
    }
    for (int i = 0; i < nirels; i++) {
        for (int a = 0; a < irels[i].arity; a++) {
            int ar = uf_find(irels[i].arg_uf[a]);
            if (rep_to_sort[ar] < 0) {
                Sort s = {0};
                char seed[128];
                snprintf(seed, sizeof seed, "%s_r%d", irels[i].name, a);
                s.name = make_sort_name(seed, &sort_map);
                rep_to_sort[ar] = nsorts;
                map_put(&sort_map, s.name, nsorts);
                VEC_PUSH(sorts, nsorts, sortcap, s);
            }
        }
    }

    /* Populate rulec constructors. */
    for (int i = 0; i < nictors; i++) {
        Ctor c = {0};
        c.name = xstrdup(ictors[i].name);
        c.sort = rep_to_sort[uf_find(ictors[i].ret_uf)];
        c.arity = ictors[i].arity;
        c.asort = xcalloc((size_t)(c.arity ? c.arity : 1), sizeof(int));
        c.aname = xcalloc((size_t)(c.arity ? c.arity : 1), sizeof(char *));
        for (int a = 0; a < c.arity; a++) {
            char abuf[24];
            snprintf(abuf, sizeof abuf, "a%d", a);
            c.aname[a] = xstrdup(abuf);
            c.asort[a] = rep_to_sort[uf_find(ictors[i].arg_uf[a])];
        }
        c.dag_root = -1;
        c.native_op = -1;
        map_put(&ctor_map, c.name, nctors);
        VEC_PUSH(ctors, nctors, ctorcap, c);
    }

    /* Populate rulec rules. */
    for (int i = 0; i < nfr; i++) {
        Rule r = {0};
        r.id = nrules;
        r.label = xstrdup(fr[i].label);
        r.nv = rvs[i].len;
        r.vn = xcalloc((size_t)(r.nv ? r.nv : 1), sizeof(char *));
        r.vs = xcalloc((size_t)(r.nv ? r.nv : 1), sizeof(int));
        for (int v = 0; v < r.nv; v++) {
            const char *raw = rvs[i].raw[v];
            const char *clean = (raw[0] == '$' && raw[1] != '\0') ? raw + 1 : raw;
            r.vn[v] = xstrdup(clean);
            int rep = uf_find(rvs[i].uf[v]);
            if (rep_to_sort[rep] < 0) {
                Sort s = {0};
                s.name = make_sort_name("var", &sort_map);
                rep_to_sort[rep] = nsorts;
                map_put(&sort_map, s.name, nsorts);
                VEC_PUSH(sorts, nsorts, sortcap, s);
            }
            r.vs[v] = rep_to_sort[rep];
        }
        r.np = fr[i].np;
        r.p = xcalloc((size_t)(r.np ? r.np : 1), sizeof(Prem));
        for (int j = 0; j < r.np; j++) {
            FoldPrem *fp = &fr[i].prems[j];
            if (fp->is_rel) {
                r.p[j].relation = xstrdup(tc_head_name(fp->src));
                int rar = tc_arity(fp->src);
                r.p[j].nrel = rar;
                r.p[j].rel = xcalloc((size_t)(rar ? rar : 1), sizeof(Pat *));
                for (int a = 0; a < rar; a++)
                    r.p[j].rel[a] = pat_from_tc(tc_arg(fp->src, a), &rvs[i], &r);
            } else {
                r.p[j].src = pat_from_tc(fp->src, &rvs[i], &r);
                r.p[j].tgt = pat_from_tc(fp->tgt, &rvs[i], &r);
            }
        }
        r.lhs = pat_from_tc(fr[i].lhs, &rvs[i], &r);
        r.rhs = pat_from_tc(fr[i].rhs, &rvs[i], &r);
        VEC_PUSH(rules, nrules, rulecap, r);
    }

    module_name = xstrdup("TCalc");
    theory_name = xstrdup("Demand");
    fprintf(stderr, "rulec: folded %d tcalc rules -> %d rules (%d call premises, %d relation premises), %d inferred sorts, %d constructors\n",
            ntr, nfr, total_call_prems, total_rel_prems, nsorts, nctors);

    free(rep_seed);
    free(rep_to_sort);
    for (int i = 0; i < nfr; i++) {
        for (int v = 0; v < rvs[i].len; v++) free(rvs[i].raw[v]);
        free(rvs[i].raw);
        free(rvs[i].uf);
        free(fr[i].prems);
    }
    free(rvs);
    free(fr);
    free(tr);
    free(buf);
}

/* ---- wire emitter for independent rulec_validate verification ---- */

static void wire_put_pat(FILE *o, const Pat *p, const Rule *r) {
    if (p->var >= 0) {
        fputs("(FVar ", o);
        fput_quoted(o, r->vn[p->var]);
        fputc(')', o);
        return;
    }
    fputs("(PApp ", o);
    fput_quoted(o, ctors[p->ctor].name);
    fputc(' ', o);
    for (int i = 0; i < p->n; i++) {
        fputs("(LCons ", o);
        wire_put_pat(o, p->k[i], r);
        fputc(' ', o);
    }
    fputs("LNil", o);
    for (int i = 0; i < p->n; i++) fputc(')', o);
    fputc(')', o);
}

void write_wire_file(const char *path) {
    FILE *o = fopen(path, "w");
    if (!o) die("cannot write %s", path);
    if (source_digest) fprintf(o, "; source-digest %s\n", source_digest);
    fputs("(wire-module ", o);
    fput_quoted(o, module_name);
    fputc(' ', o);
    fput_quoted(o, theory_name);
    fputs(")\n", o);
    for (int s = 0; s < nsorts; s++) {
        fputs("(TypeDecl ", o);
        fput_quoted(o, sorts[s].name);
        fputs(" CarrierAst)\n", o);
    }
    for (int c = 0; c < nctors; c++) {
        const Ctor *k = &ctors[c];
        fputs("(GrammarRuleV2 ", o);
        fput_quoted(o, k->name);
        fputc(' ', o);
        fput_quoted(o, sorts[k->sort].name);
        fputc(' ', o);
        for (int a = 0; a < k->arity; a++) {
            fputs("(LCons (TermSimple ", o);
            fput_quoted(o, k->aname[a] ? k->aname[a] : "a");
            fputs(" (TBase ", o);
            fput_quoted(o, sorts[k->asort[a]].name);
            fputs(")) ", o);
        }
        fputs("LNil", o);
        for (int a = 0; a < k->arity; a++) fputc(')', o);
        fputs(" LNil EvalNone AlgebraNone)\n", o);
    }
    for (int i = 0; i < nrules; i++) {
        const Rule *r = &rules[i];
        fputs("(ScopedRewriteRuleV1 ", o);
        fput_quoted(o, r->label);
        fputc(' ', o);
        for (int v = 0; v < r->nv; v++) {
            fputs("(LCons (TypeBinding ", o);
            fput_quoted(o, r->vn[v]);
            fputs(" (TBase ", o);
            fput_quoted(o, sorts[r->vs[v]].name);
            fputs(")) ", o);
        }
        fputs("LNil", o);
        for (int v = 0; v < r->nv; v++) fputc(')', o);
        fputc(' ', o);
        for (int j = 0; j < r->np; j++) {
            const Prem *pr = &r->p[j];
            if (pr->relation) {
                fputs("(LCons (RelationQuery ", o);
                fput_quoted(o, pr->relation);
                fputc(' ', o);
                for (int a = 0; a < pr->nrel; a++) {
                    fputs("(LCons ", o);
                    wire_put_pat(o, pr->rel[a], r);
                    fputc(' ', o);
                }
                fputs("LNil", o);
                for (int a = 0; a < pr->nrel; a++) fputc(')', o);
                fputs(") ", o);
            } else {
                fputs("(LCons (Congruence ", o);
                wire_put_pat(o, pr->src, r);
                fputc(' ', o);
                wire_put_pat(o, pr->tgt, r);
                fputs(") ", o);
            }
        }
        fputs("LNil", o);
        for (int j = 0; j < r->np; j++) fputc(')', o);
        fputc(' ', o);
        wire_put_pat(o, r->lhs, r);
        fputc(' ', o);
        wire_put_pat(o, r->rhs, r);
        fputs(" RuleBindingNone)\n", o);
    }
    fprintf(o, "(wire-end %d %d 0 %d)\n", nsorts, nctors, nrules);
    if (fclose(o) != 0) die("cannot finish writing %s", path);
}
