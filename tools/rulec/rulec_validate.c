/* rulec_validate.c - independent validator of the decision DAGs rulec writes.
 *
 *   rulec_validate WIRE DAG
 *
 * It shares no code with rulec.  It reads the module's core rows (the wire) and the DAG file, and
 * for every judgment enumerates every path of its DAG, with the tests on the path (positive: the
 * subterm at an occurrence has constructor c; negative: it has none of the constructors of a
 * switch's cases).  It checks:
 *   W  well-formed tests: a switch tests an argument, or a child of an occurrence whose
 *      constructor the path has fixed, at an index below that constructor's arity; its cases are
 *      distinct data constructors of the occurrence's sort; a switch without a default lists them all;
 *   S  soundness of a leaf for each rule r it lists: every constructor of r's left side is a positive
 *      test of the path at its occurrence, so every input that reaches the leaf matches r (and the
 *      leaf's reads of r's variables are reads of subterms the path has fixed);
 *   E  exclusivity: a rule s the leaf does not list (for a failure leaf: any rule) applies to no input
 *      that satisfies the path's tests: some test of the path contradicts s's left side, or s's
 *      premises cannot hold for any input on the path (G below);
 *   X  a leaf listing several rules: no input on the path satisfies the premises of two of them (by G,
 *      or because both call one judgment on the same arguments first and their targets for that call
 *      clash, which needs that judgment to have one result: so it is by induction on derivations,
 *      over all leaves at once, and only when no rule queries a relation for unknowns);
 *   R  every rule of the judgment is reached by some leaf, or excluded wherever it is not.
 * A judgment the DAG file marks nondet (it may give several results) tries every rule of a leaf, so X
 * is not asked of it; a judgment not so marked must not call one that is, nor query a relation for
 * unknowns.  Single-valued callees (those not marked) are what the target arguments of X rely on: the
 * lockstep one, and saturation (two premises of the pair calling one single-valued judgment on
 * arguments identical so far have unified targets; a clash makes the pair exclusive).
 * Tests (rows (test NAME RELATION (COMPONENT) ...) of the DAG file: a relation's queries answered by a
 * component of the atoms representation) take part in G: term-equal unifies its arguments,
 * term-different of identical terms cannot hold, an integer test on literals is decided, and a test
 * and its complement on identical arguments cannot both hold.
 * G evaluates premises on the path's input (the constructors its positive tests fix, unknowns
 * elsewhere): a premise whose call has no result, or whose value clashes with its target, cannot hold.
 * A call's value is what every rule that may apply to it gives (each with its own premises evaluated
 * the same way); unknown when they differ, when a rule's result has an unknown of its own, or when a
 * bound on depth and work is reached.  This is written independently of rulec's evaluation.
 * Every input reaches exactly one leaf (each switch is exhaustive by W); by S, E and X at most one
 * rule applies to it, and that rule is listed at its leaf.  Paths whose tests contradict each other
 * are reached by no input and are skipped.
 * D  decided tests: per leaf and rule, the premises the path decides (a ctor-different test of a left
 *    side's variable against a constructor the path's tests at the variable's occurrence exclude); a test
 *    the generated C does not write must be decided on every path to the code it is left out of, and a rule
 *    written as a table's leaf (no code) must have every premise so decided, or evaluated by the compiler:
 *    a call of one of the atoms representation's data operations (rows (fold NAME JUDGMENT (OPERATION) ...)
 *    of the DAG file) on ground arguments (no variable but those such premises before it bound), its target
 *    a variable first bound there and matched by no later premise, which holds on them: the expression of
 *    the arguments and a boolean always do, append needs two expressions and cons an expression second (an
 *    expression: the atoms sort's expression or empty constructor, a constructor named (S N) of N children,
 *    or the value of such a premise of an expression).
 */
#define _GNU_SOURCE
#include <ctype.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void die(const char *f, ...) { va_list a; va_start(a, f); fputs("rulec_validate: ", stderr); vfprintf(stderr, f, a); fputc('\n', stderr); va_end(a); exit(2); }

/* minimal reader: atoms are symbols, strings or lists */
typedef struct X { int list; char *s; int n; struct X **v; } X;
static X *rd(const char **pp) {
    const char *p = *pp;
    while (isspace((unsigned char)*p)) p++;
    if (!*p) return NULL;
    X *x = calloc(1, sizeof *x);
    if (*p == '(') {
        p++; x->list = 1;
        int cap = 0;
        for (;;) {
            while (isspace((unsigned char)*p)) p++;
            if (*p == ')') { p++; break; }
            if (!*p) die("unterminated list");
            *pp = p; X *e = rd(pp); p = *pp;
            if (x->n == cap) { cap = cap ? 2 * cap : 8; x->v = realloc(x->v, (size_t)cap * sizeof(X *)); }
            x->v[x->n++] = e;
        }
    } else if (*p == '"') {
        p++;
        char *b = malloc(strlen(p) + 1); int n = 0;
        /* the wire's escapes, as rulec reads them: \n a newline, \t a tab, \" and \\ themselves */
        while (*p != '"') {
            if (!*p) die("unterminated string");
            char c = *p++;
            if (c == '\\') { c = *p++; if (c == 'n') c = '\n'; else if (c == 't') c = '\t'; }
            b[n++] = c;
        }
        p++; b[n] = 0; x->s = b;
    } else {
        const char *q = p;
        while (*q && !isspace((unsigned char)*q) && *q != '(' && *q != ')') q++;
        x->s = strndup(p, (size_t)(q - p)); p = q;
    }
    *pp = p;
    return x;
}
static bool is(const X *x, const char *s) { return x && !x->list && !strcmp(x->s, s); }
static bool hd(const X *x, const char *s) { return x && x->list && x->n && is(x->v[0], s); }

/* signature */
#define MAXC 32768
static char *cname[MAXC]; static int csort[MAXC], carity[MAXC], *cargs[MAXC], nc;
static bool judgment[MAXC];
static char *sname[1024]; static int ns;
static int sort_of(const char *s) { for (int i = 0; i < ns; i++) if (!strcmp(sname[i], s)) return i; die("unknown sort %s", s); return -1; }
static int ctor_of(const char *s) { for (int i = 0; i < nc; i++) if (!strcmp(cname[i], s)) return i; return -1; }

/* rules: left side, right side, premises; variables numbered per rule */
typedef struct P { int var; int c; int n; struct P **k; int vi; } P;   /* var: 1 variable (vi), 0 constructor */
typedef struct { bool rel; P *src, *tgt; char *relname; int nrel; P **args; int test; } Q;   /* a premise: call src ~> tgt, or a relation query */
typedef struct { char *label; int head; P *lhs, *rhs; int nv; Q *prem; int np; } R;
static R rules[MAXC]; static int nr;
static bool *binding_query_rule;   /* the rule has a relation query with an argument unbound before it */
static bool nondet_j[MAXC];        /* judgments the DAG file marks nondet */
static bool blocked_j[MAXC];       /* judgments the DAG file marks as having a block */
/* tests: relation name -> component kind; integer literals of the atoms sort */
enum { T_EQUAL, T_DIFFERENT, T_HEAD_APART, T_LESS, T_NOT_LESS, T_GAP, T_NO_GAP, T_SCALAR, T_NON_SCALAR, T_CTOR_DIFFERENT, T_KINDS };
static const char *const t_name[T_KINDS] = {"term-equal", "term-different", "head-apart", "int-less", "int-not-less", "int-gap", "int-no-gap",
                                            "unicode-scalar", "non-unicode-scalar", "ctor-different"};
static const int t_complement[T_KINDS] = {T_DIFFERENT, T_EQUAL, -1, T_NOT_LESS, T_LESS, T_NO_GAP, T_GAP, T_NON_SCALAR, T_SCALAR, -1};
static char *test_rel[256]; static int test_kind[256], ntests;
static bool clit[MAXC]; static long long clit_v[MAXC];
/* the atoms representation's data operations (fold rows): judgment -> operation; its expression and empty constructors */
enum { F_NONE, F_EXPRESSION, F_APPEND, F_CONS, F_BOOLEAN };
static int fold_j[MAXC];
static int atoms_sort = -1, atoms_expr_c = -1, atoms_empty_c = -1;
#define MAXRV 8192                              /* the variables of one rule, at most */
static char *vnames[MAXRV]; static int nvnames;   /* the variables of the rule being read */

static int list_items(X *x, X ***out) {
    int n = 0, cap = 0; X **v = NULL;
    while (hd(x, "LCons")) { if (n == cap) { cap = cap ? 2 * cap : 8; v = realloc(v, (size_t)cap * sizeof(X *)); } v[n++] = x->v[1]; x = x->v[2]; }
    if (!is(x, "LNil")) die("bad list");
    *out = v; return n;
}
static P *pat(X *x) {
    P *p = calloc(1, sizeof *p);
    if (hd(x, "FVar")) {
        p->var = 1; p->vi = -1;
        for (int i = 0; i < nvnames; i++) if (!strcmp(vnames[i], x->v[1]->s)) p->vi = i;
        if (p->vi < 0) { if (nvnames == MAXRV) die("too many variables in a rule"); vnames[nvnames] = x->v[1]->s; p->vi = nvnames++; }
        return p;
    }
    if (!hd(x, "PApp")) die("bad pattern");
    p->c = ctor_of(x->v[1]->s);
    if (p->c < 0) die("unknown constructor %s", x->v[1]->s);
    X **it; p->n = list_items(x->v[2], &it);
    p->k = calloc((size_t)(p->n ? p->n : 1), sizeof(P *));
    for (int i = 0; i < p->n; i++) p->k[i] = pat(it[i]);
    free(it);
    return p;
}

static void mark_vars(const P *p, bool *bound) {
    if (p->var) { bound[p->vi] = true; return; }
    for (int i = 0; i < p->n; i++) mark_vars(p->k[i], bound);
}
static bool all_bound(const P *p, const bool *bound) {
    if (p->var) return bound[p->vi];
    for (int i = 0; i < p->n; i++) if (!all_bound(p->k[i], bound)) return false;
    return true;
}

static P *vflatten(R *r, P *p, Q *out, int *nout) {
    if (p->var) return p;
    for (int i = 0; i < p->n; i++) p->k[i] = vflatten(r, p->k[i], out, nout);
    if (!judgment[p->c]) return p;
    if (r->nv == MAXRV) die("too many variables in rule %s", r->label);
    P *v = calloc(1, sizeof *v);
    v->var = 1; v->vi = r->nv++;
    if (*nout == MAXRV) die("too many premises");
    out[*nout].rel = false; out[*nout].src = p; out[*nout].tgt = v;
    (*nout)++;
    P *w = calloc(1, sizeof *w);
    w->var = 1; w->vi = v->vi;
    return w;
}

static char *slurp(const char *path) {
    FILE *f = fopen(path, "r"); if (!f) die("cannot open %s", path);
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    char *b = malloc((size_t)n + 1); if (fread(b, 1, (size_t)n, f) != (size_t)n) die("read %s", path); b[n] = 0; fclose(f); return b;
}

/* DAG */
typedef struct { int kind; int rule; int occ[64]; int olen; int ncase; int *cc; int *ch; int dflt; int ncand; int cand[64]; } N;   /* kind 0 fail 1 leaf 2 switch */
static N *nodes; static int nn;
static int root_of[MAXC];

/* path tests */
typedef struct { int occ[64]; int olen; int pos; int c; int nneg; int *neg; } Test;   /* pos: 1 positive (c), 0 negative (neg[]) */
static Test path[512]; static int depth;
static long npaths, nerr, nleaves;
static bool *rule_reached;
static int cur_j;
static uint64_t **dmask;   /* per leaf node, per rule it lists (dwords[node] words each): the premises (bits)
                              decided on every path to it */
static int *dwords;
#define DBIT(m, j) ((m)[(j) / 64] >> ((j) % 64) & 1u)

static bool occ_eq(const int *a, int al, const int *b, int bl) { return al == bl && !memcmp(a, b, (size_t)al * sizeof(int)); }

/* the constraint a left side puts on an occurrence: -1 none (a variable at or above it), else its constructor */
static int lhs_at(const P *lhs, const int *occ, int olen) {
    const P *p = lhs->k[occ[0]];
    for (int l = 1; l < olen; l++) {
        if (p->var) return -1;
        if (occ[l] >= p->n) return -2;   /* not a subterm of this constructor: contradiction */
        p = p->k[occ[l]];
    }
    return p->var ? -1 : p->c;
}
/* is some test of the path contradicted by rule s's left side? */
static bool contradicts(const P *lhs) {
    for (int t = 0; t < depth; t++) {
        /* a test below a constructor of s that differs from the path's test on the parent is already
           caught at the parent; a test whose parent is not fixed by s leaves s unconstrained */
        int c = lhs_at(lhs, path[t].occ, path[t].olen);
        if (c == -1) continue;
        if (c == -2) return true;
        if (path[t].pos) { if (c != path[t].c) return true; }
        else for (int i = 0; i < path[t].nneg; i++) if (path[t].neg[i] == c) return true;
    }
    return false;
}
/* does the path fix the constructor at an occurrence? -1 no */
static int fixed_at(const int *occ, int olen) {
    for (int t = 0; t < depth; t++) if (path[t].pos && occ_eq(path[t].occ, path[t].olen, occ, olen)) return path[t].c;
    return -1;
}
static bool excluded_at(const int *occ, int olen, int c) {
    for (int t = 0; t < depth; t++) if (!path[t].pos && occ_eq(path[t].occ, path[t].olen, occ, olen))
        for (int i = 0; i < path[t].nneg; i++) if (path[t].neg[i] == c) return true;
    return false;
}
/* sort of an occurrence along the path (its parents must be fixed) */
static int occ_sort(const int *occ, int olen) {
    int s = cargs[cur_j][occ[0]];
    for (int l = 1; l < olen; l++) {
        int c = fixed_at(occ, l);
        if (c < 0) return -1;
        if (occ[l] >= carity[c]) return -2;
        s = cargs[c][occ[l]];
    }
    return s;
}
static void report(const char *what) {
    nerr++;
    if (nerr <= 40) {
        fprintf(stderr, "rulec_validate: %s: %s; path:", cname[cur_j], what);
        for (int t = 0; t < depth; t++) {
            fputc(' ', stderr);
            for (int l = 0; l < path[t].olen; l++) fprintf(stderr, "%s%d", l ? "." : "", path[t].occ[l]);
            if (path[t].pos) fprintf(stderr, "=%s", cname[path[t].c]); else fprintf(stderr, "!=(%d ctors)", path[t].nneg);
        }
        fputc('\n', stderr);
    }
}

/* ---- G: premises evaluated on a path's input ---- */
#define MAXK 64                                 /* the children of a term, the arguments of a judgment */
typedef struct { int c; int n; int k[MAXK]; int ref; } GN;   /* c >= 0 a constructor; c == -1 an unknown (ref: its value, or -1) */
static GN *gn; static int ngn, gncap;
static int *gtrail; static int ngtrail, gtrailcap;
static long gwork;
enum { G_UNKNOWN = -1, G_NONE = -2 };
static int gnew(int c, int n) {
    if (ngn == gncap) { gncap = gncap ? 2 * gncap : 4096; gn = realloc(gn, (size_t)gncap * sizeof(GN)); if (!gn) die("out of memory"); }
    gn[ngn].c = c; gn[ngn].n = n; gn[ngn].ref = -1;
    return ngn++;
}
static int gderef(int t) { while (gn[t].c < 0 && gn[t].ref >= 0) t = gn[t].ref; return t; }
static bool goccurs(int v, int t) {
    t = gderef(t);
    if (t == v) return true;
    for (int i = 0; i < gn[t].n; i++) if (goccurs(v, gn[t].k[i])) return true;
    return false;
}
static void gbind(int v, int t) {
    gn[v].ref = t;
    if (ngtrail == gtrailcap) { gtrailcap = gtrailcap ? 2 * gtrailcap : 1024; gtrail = realloc(gtrail, (size_t)gtrailcap * sizeof(int)); if (!gtrail) die("out of memory"); }
    gtrail[ngtrail++] = v;
}
static void gundo(int mark) { while (ngtrail > mark) gn[gtrail[--ngtrail]].ref = -1; }
static bool gunify(int a, int b) {
    a = gderef(a); b = gderef(b);
    if (a == b) return true;
    if (gn[a].c < 0) { if (goccurs(a, b)) return false; gbind(a, b); return true; }
    if (gn[b].c < 0) { if (goccurs(b, a)) return false; gbind(b, a); return true; }
    if (gn[a].c != gn[b].c) return false;
    for (int i = 0; i < gn[a].n; i++) if (!gunify(gn[a].k[i], gn[b].k[i])) return false;
    return true;
}
static bool gsame(int a, int b) {
    a = gderef(a); b = gderef(b);
    if (a == b) return true;
    if (gn[a].c < 0 || gn[b].c < 0 || gn[a].c != gn[b].c) return false;
    for (int i = 0; i < gn[a].n; i++) if (!gsame(gn[a].k[i], gn[b].k[i])) return false;
    return true;
}
/* a pattern with the rule's unknowns vars[] (made on first use) */
static int ginst(const P *p, int *vars) {
    if (p->var) { if (vars[p->vi] < 0) vars[p->vi] = gnew(-1, 0); return vars[p->vi]; }
    if (p->n > MAXK) die("constructor arity above 64");
    int k[MAXK];
    for (int i = 0; i < p->n; i++) k[i] = ginst(p->k[i], vars);
    int t = gnew(p->c, p->n);
    memcpy(gn[t].k, k, (size_t)p->n * sizeof(int));
    return t;
}
/* t with known unknowns replaced by their values; *own when an unknown made since `since` remains */
static int gcopy(int t, int since, bool *own) {
    t = gderef(t);
    if (gn[t].c < 0) { if (t >= since) *own = true; return t; }
    if (!gn[t].n) return t;
    int k[MAXK], n = gn[t].n, c = gn[t].c;
    for (int i = 0; i < n; i++) k[i] = gcopy(gn[t].k[i], since, own);
    int u = gnew(c, n);
    memcpy(gn[u].k, k, (size_t)n * sizeof(int));
    return u;
}
static int gcall(int t, int depth);
typedef struct { int kind, n, a[2]; } GT;   /* a test met while premises were evaluated */
static GT *gt; static int ngt, gtcap;
static bool glit(int t, long long *v) { t = gderef(t); if (gn[t].c < 0 || !clit[gn[t].c]) return false; *v = clit_v[gn[t].c]; return true; }
static bool int_holds(int k, const long long *v) {
    bool sc = (v[0] >= 0 && v[0] < 0xD800) || (v[0] > 0xDFFF && v[0] <= 0x10FFFF);
    switch (k) {
    case T_LESS: return v[0] < v[1];
    case T_NOT_LESS: return v[1] <= v[0];
    case T_GAP: return v[0] < (long long)(~0ull >> 1) && v[0] + 1 < v[1];
    case T_NO_GAP: return v[0] == (long long)(~0ull >> 1) || v[1] <= v[0] + 1;
    case T_SCALAR: return sc;
    case T_NON_SCALAR: return !sc;
    default: return true;
    }
}
static bool gsame_expr_head(const char *a, const char *b) {
    if (!a || !b || a[0] != '(' || b[0] != '(') return false;
    const char *sa = strrchr(a, ' '), *sb = strrchr(b, ' ');
    if (!sa || !sb) return false;
    size_t la = (size_t)(sa - (a + 1)), lb = (size_t)(sb - (b + 1));
    return la == lb && memcmp(a + 1, b + 1, la) == 0;
}
/* the tests met since mark cannot all hold */
static bool gtests_fail(int mark) {
    for (int i = mark; i < ngt; i++) {
        if (gt[i].kind == T_DIFFERENT && gsame(gt[i].a[0], gt[i].a[1])) return true;
        if (gt[i].kind == T_HEAD_APART) {
            int a0 = gderef(gt[i].a[0]), a1 = gderef(gt[i].a[1]);
            if (gn[a0].c >= 0 && gn[a1].c >= 0 && gsame_expr_head(cname[gn[a0].c], cname[gn[a1].c])) return true;
        }
        if (gt[i].kind == T_CTOR_DIFFERENT) {
            int a0 = gderef(gt[i].a[0]), a1 = gderef(gt[i].a[1]);
            if (gn[a0].c >= 0 && gn[a0].c == gn[a1].c) return true;
        }
        long long v[2] = {0, 0};
        if (gt[i].kind >= T_LESS && gt[i].kind <= T_NON_SCALAR && glit(gt[i].a[0], &v[0]) && (gt[i].n < 2 || glit(gt[i].a[1], &v[1])) && !int_holds(gt[i].kind, v)) return true;
        int comp = t_complement[gt[i].kind];
        if (comp >= 0) {
            for (int j = mark; j < i; j++)
                if (gt[j].kind == comp && gt[j].n == gt[i].n && gsame(gt[i].a[0], gt[j].a[0]) &&
                    (gt[i].n < 2 || gsame(gt[i].a[1], gt[j].a[1])))
                    return true;
        }
    }
    return false;
}
static bool gprems(const R *r, int *vars, int depth) {
    for (int j = 0; j < r->np; j++) {
        const Q *q = &r->prem[j];
        if (q->rel && q->test >= 0) {
            GT t = {q->test, q->nrel, {0, 0}};
            for (int a = 0; a < q->nrel && a < 2; a++) t.a[a] = ginst(q->args[a], vars);
            if (q->test == T_EQUAL) { if (!gunify(t.a[0], t.a[1])) return false; continue; }
            if (ngt == gtcap) { gtcap = gtcap ? 2 * gtcap : 256; gt = realloc(gt, (size_t)gtcap * sizeof(GT)); if (!gt) die("out of memory"); }
            gt[ngt++] = t;
            continue;
        }
        if (q->rel) continue;
        int v = gcall(ginst(q->src, vars), depth + 1);
        if (v == G_NONE) return false;
        if (v == G_UNKNOWN) continue;
        if (!gunify(v, ginst(q->tgt, vars))) return false;
    }
    return true;
}
static bool glhs_may_unify(const P *lhs, int t) {
    if (lhs->var) return true;
    t = gderef(t);
    if (gn[t].c < 0) return true;
    if (gn[t].c != lhs->c || gn[t].n != lhs->n) return false;
    for (int i = 0; i < lhs->n; i++)
        if (!glhs_may_unify(lhs->k[i], gn[t].k[i])) return false;
    return true;
}
/* the value of a call: G_NONE when no rule can apply, a term every applicable rule gives, or G_UNKNOWN */
static int gcall(int t, int depth) {
    t = gderef(t);
    if (gn[t].c < 0 || !judgment[gn[t].c]) return G_UNKNOWN;
    if (depth > 64 || ++gwork > 400000) return G_UNKNOWN;
    int val = G_NONE, head = gn[t].c;
    if (blocked_j[head]) {
        bool any = false;
        for (int r = 0; r < nr; r++) if (rules[r].head == head) { any = true; break; }
        if (!any) return G_UNKNOWN;
    }
    for (int r = 0; r < nr; r++) {
        if (rules[r].head != head) continue;
        if (!glhs_may_unify(rules[r].lhs, t)) continue;
        if (++gwork > 400000) return G_UNKNOWN;
        int mark = ngtrail, since = ngn, vars[MAXRV], tmark = ngt;
        for (int v = 0; v < rules[r].nv; v++) vars[v] = -1;
        bool out = !gunify(ginst(rules[r].lhs, vars), t) || !gprems(&rules[r], vars, depth) || gtests_fail(tmark);
        ngt = tmark;
        if (out) { gundo(mark); ngn = since; continue; }
        bool own = false;
        int res = gcopy(ginst(rules[r].rhs, vars), since, &own);
        gundo(mark);
        if (own) { ngn = since; return G_UNKNOWN; }
        if (val == G_NONE) val = res;
        else if (!gsame(val, res)) return G_UNKNOWN;
    }
    return val;
}
/* the input on the path: the constructors fixed by positive tests, unknowns elsewhere */
static int gpath(int *occ, int olen) {
    int c = fixed_at(occ, olen);
    if (c < 0) return gnew(-1, 0);
    int k[MAXK];
    if (carity[c] > MAXK) die("constructor arity above 64");
    for (int i = 0; i < carity[c]; i++) { occ[olen] = i; k[i] = gpath(occ, olen + 1); }
    int t = gnew(c, carity[c]);
    memcpy(gn[t].k, k, (size_t)carity[c] * sizeof(int));
    return t;
}
static int gpath_input(void) {
    ngn = 0; ngtrail = 0; gwork = 0;
    int k[MAXK], occ[64];
    if (carity[cur_j] > MAXK) die("a judgment of more than 64 arguments");
    for (int a = 0; a < carity[cur_j]; a++) { occ[0] = a; k[a] = gpath(occ, 1); }
    int t = gnew(cur_j, carity[cur_j]);
    memcpy(gn[t].k, k, (size_t)carity[cur_j] * sizeof(int));
    return t;
}
/* E by G: rule s's premises cannot hold for any input on the path */
static bool g_excluded(int s) {
    int in = gpath_input(), vars[MAXRV];
    ngt = 0;
    for (int v = 0; v < rules[s].nv; v++) vars[v] = -1;
    return !gunify(ginst(rules[s].lhs, vars), in) || !gprems(&rules[s], vars, 0) || gtests_fail(0);
}
/* X: no input on the path satisfies the premises of both a and b */
static bool single_valued(int c) { return c >= 0 && judgment[c] && !nondet_j[c]; }
static bool g_saturated_clash(int a, int b, int *va, int *vb) {
    const R *rs[2] = {&rules[a], &rules[b]};
    int *vs[2] = {va, vb};
    for (int x = 0; x < 2; x++)
        for (int j = 0; j < rs[x]->np; j++) {
            const Q *q = &rs[x]->prem[j];
            if (q->rel && q->test == T_EQUAL && !gunify(ginst(q->args[0], vs[x]), ginst(q->args[1], vs[x]))) return true;
        }
    for (bool changed = true; changed;) {
        changed = false;
        for (int x = 0; x < 2; x++)
            for (int i = 0; i < rs[x]->np; i++) {
                const Q *p = &rs[x]->prem[i];
                if (p->rel || !single_valued(p->src->c)) continue;
                for (int y = x; y < 2; y++)
                    for (int j = y == x ? i + 1 : 0; j < rs[y]->np; j++) {
                        const Q *q = &rs[y]->prem[j];
                        if (q->rel || q->src->c != p->src->c) continue;
                        int ta = ginst(p->tgt, vs[x]), tb = ginst(q->tgt, vs[y]);
                        if (gsame(ta, tb) || !gsame(ginst(p->src, vs[x]), ginst(q->src, vs[y]))) continue;
                        if (!gunify(ta, tb)) return true;
                        changed = true;
                    }
            }
    }
    return false;
}
static bool g_exclusive(int a, int b) {
    int in = gpath_input(), va[MAXRV], vb[MAXRV];
    ngt = 0;
    for (int v = 0; v < rules[a].nv; v++) va[v] = -1;
    for (int v = 0; v < rules[b].nv; v++) vb[v] = -1;
    if (!gunify(ginst(rules[a].lhs, va), in) || !gunify(ginst(rules[b].lhs, vb), in)) return true;
    for (int j = 0; j < rules[a].np && j < rules[b].np; j++) {
        const Q *qa = &rules[a].prem[j], *qb = &rules[b].prem[j];
        if (qa->rel || qb->rel || qa->src->c != qb->src->c || !single_valued(qa->src->c)) break;
        if (!gsame(ginst(qa->src, va), ginst(qb->src, vb))) break;
        if (!gunify(ginst(qa->tgt, va), ginst(qb->tgt, vb))) return true;
    }
    gwork = 0;
    if (!gprems(&rules[a], va, 0)) return true;
    gwork = 0;
    if (!gprems(&rules[b], vb, 0) || gtests_fail(0)) return true;
    /* again, saturated: the results of calls both make on the same arguments unified first */
    in = gpath_input();
    ngt = 0;
    for (int v = 0; v < rules[a].nv; v++) va[v] = -1;
    for (int v = 0; v < rules[b].nv; v++) vb[v] = -1;
    gunify(ginst(rules[a].lhs, va), in);
    gunify(ginst(rules[b].lhs, vb), in);
    if (g_saturated_clash(a, b, va, vb)) return true;
    gwork = 0;
    if (!gprems(&rules[a], va, 0)) return true;
    gwork = 0;
    return !gprems(&rules[b], vb, 0) || gtests_fail(0);
}
static long nexcluded, nexclusive_pairs;

/* D: premise q a ctor-different test of a variable against a constructor's skeleton: its constructor */
static bool ctor_test(const Q *q, int *C) {
    if (!q->rel || q->test != T_CTOR_DIFFERENT || q->nrel != 2 || !q->args[0]->var || q->args[1]->var) return false;
    *C = q->args[1]->c;
    return true;
}
/* premises of rule r the compiler evaluates (D): ev[vi] 1 a value, 2 an expression, for the variables they bind */
static bool f_ground(const P *p, const signed char *ev) {
    if (p->var) return ev[p->vi] != 0;
    for (int i = 0; i < p->n; i++) if (!f_ground(p->k[i], ev)) return false;
    return true;
}
static bool f_expression(const P *p, const signed char *ev) {
    if (p->var) return ev[p->vi] == 2;
    if (p->c == atoms_expr_c || p->c == atoms_empty_c) return true;
    const char *nm = cname[p->c], *sp = strrchr(nm, ' ');
    if (judgment[p->c] || csort[p->c] != atoms_sort || nm[0] != '(' || !sp || sp <= nm + 1) return false;
    char *e; long n = strtol(sp + 1, &e, 10);
    return e[0] == ')' && !e[1] && n == carity[p->c] && n == p->n;
}
static bool f_mentions(const P *p, int vi) {
    if (p->var) return p->vi == vi;
    for (int i = 0; i < p->n; i++) if (f_mentions(p->k[i], vi)) return true;
    return false;
}
static void evaluated_premises(const R *r, bool *out) {
    signed char *ev = calloc((size_t)(r->nv ? r->nv : 1), 1);
    bool *bound = calloc((size_t)(r->nv ? r->nv : 1), 1);
    mark_vars(r->lhs, bound);
    for (int j = 0; j < r->np; j++) {
        const Q *q = &r->prem[j];
        out[j] = false;
        if (q->rel) continue;
        int k = fold_j[q->src->c];
        bool ok = k && q->tgt->var && !bound[q->tgt->vi];
        for (int a = 0; ok && a < q->src->n; a++) if (!f_ground(q->src->k[a], ev)) ok = false;
        for (int m = j + 1; ok && m < r->np; m++) if (!r->prem[m].rel && f_mentions(r->prem[m].tgt, q->tgt->vi)) ok = false;
        if (ok && k == F_APPEND) ok = q->src->n == 2 && f_expression(q->src->k[0], ev) && f_expression(q->src->k[1], ev);
        if (ok && k == F_CONS) ok = q->src->n == 2 && f_expression(q->src->k[1], ev);
        if (ok) { out[j] = true; ev[q->tgt->vi] = k == F_BOOLEAN ? 1 : 2; }
        mark_vars(q->tgt, bound);
    }
    free(ev); free(bound);
}
static bool var_occ(const P *p, int vi, int *occ, int *olen) {
    if (p->var) return p->vi == vi;
    for (int i = 0; i < p->n; i++) {
        if (*olen >= 63) return false;
        occ[(*olen)++] = i;
        if (var_occ(p->k[i], vi, occ, olen)) return true;
        (*olen)--;
    }
    return false;
}
/* the premises of rule r the path's tests decide, into m (words of bits) */
static void path_decided(int r, uint64_t *m) {
    for (int j = 0; j < rules[r].np; j++) m[j / 64] &= ~(UINT64_C(1) << (j % 64));
    for (int j = 0; j < rules[r].np; j++) {
        int C, occ[64], olen = 0;
        if (!ctor_test(&rules[r].prem[j], &C) || !var_occ(rules[r].lhs, rules[r].prem[j].args[0]->vi, occ, &olen)) continue;
        for (int t = 0; t < depth; t++) {
            if (!occ_eq(path[t].occ, path[t].olen, occ, olen)) continue;
            bool dec = path[t].pos ? path[t].c != C : false;
            for (int i = 0; !path[t].pos && i < path[t].nneg; i++) if (path[t].neg[i] == C) dec = true;
            if (dec) { m[j / 64] |= UINT64_C(1) << (j % 64); break; }
        }
    }
}

static void walk(int id) {
    N *x = &nodes[id];
    if (x->kind == 2) {
        int s = occ_sort(x->occ, x->olen);
        if (x->occ[0] >= carity[cur_j] || s < 0) { report("switch on an occurrence the path has not fixed"); return; }
        /* W: cases distinct data constructors of the sort; complete when no default */
        int ndata = 0;
        for (int c = 0; c < nc; c++) if (!judgment[c] && csort[c] == s) ndata++;
        for (int i = 0; i < x->ncase; i++) {
            if (judgment[x->cc[i]] || csort[x->cc[i]] != s) report("case is not a data constructor of the occurrence's sort");
            for (int j = 0; j < i; j++) if (x->cc[j] == x->cc[i]) report("case listed twice");
        }
        if (x->dflt < 0 && x->ncase != ndata) report("switch without default does not list every constructor");
        int fixed = fixed_at(x->occ, x->olen);
        for (int i = 0; i < x->ncase; i++) {
            if (fixed >= 0 && fixed != x->cc[i]) continue;                  /* no input takes this edge */
            if (excluded_at(x->occ, x->olen, x->cc[i])) continue;
            Test *t = &path[depth++];
            memcpy(t->occ, x->occ, sizeof t->occ); t->olen = x->olen; t->pos = 1; t->c = x->cc[i]; t->nneg = 0;
            walk(x->ch[i]);
            depth--;
        }
        if (x->dflt >= 0) {
            bool feasible = true;
            if (fixed >= 0) for (int i = 0; i < x->ncase; i++) if (x->cc[i] == fixed) feasible = false;
            if (feasible) {
                Test *t = &path[depth++];
                memcpy(t->occ, x->occ, sizeof t->occ); t->olen = x->olen; t->pos = 0; t->nneg = x->ncase; t->neg = x->cc;
                walk(x->dflt);
                depth--;
            }
        }
        return;
    }
    npaths++;
    int ncand = x->kind == 1 ? x->ncand : 0;
    for (int ci = 0; ci < ncand; ci++) {
        int r = x->cand[ci];
        nleaves++;
        if (rules[r].head != cur_j) { report("leaf names a rule of another judgment"); return; }
        rule_reached[r] = true;
        if (!dmask[id]) {
            int w = 1;
            for (int q = 0; q < ncand; q++) if ((rules[x->cand[q]].np + 63) / 64 > w) w = (rules[x->cand[q]].np + 63) / 64;
            dwords[id] = w;
            dmask[id] = malloc((size_t)(ncand * w) * sizeof(uint64_t));
            for (int q = 0; q < ncand * w; q++) dmask[id][q] = ~UINT64_C(0);
        }
        {
            uint64_t pm[256];
            int w = dwords[id];
            if (w > 256) die("a rule of more than 16384 premises");
            for (int q = 0; q < w; q++) pm[q] = ~UINT64_C(0);
            path_decided(r, pm);
            for (int q = 0; q < w; q++) dmask[id][ci * w + q] &= pm[q];
        }
        /* S: every constructor of r's left side is fixed by the path */
        /* the work list of a leaf's check (walk recurses only above leaves, so one list serves all) */
        static struct { const P *p; int occ[64]; int olen; } st[1024];
        int sp = 0;
        for (int a = 0; a < rules[r].lhs->n; a++) { st[sp].p = rules[r].lhs->k[a]; st[sp].occ[0] = a; st[sp].olen = 1; sp++; }
        while (sp) {
            sp--;
            const P *p = st[sp].p; int occ[64]; int olen = st[sp].olen;
            memcpy(occ, st[sp].occ, sizeof occ);
            if (p->var) continue;
            if (fixed_at(occ, olen) != p->c) { char m[256]; snprintf(m, sizeof m, "leaf of rule \"%s\" can be reached by an input it does not match", rules[r].label); report(m); break; }
            for (int i = 0; i < p->n; i++) { st[sp].p = p->k[i]; memcpy(st[sp].occ, occ, sizeof occ); st[sp].occ[olen] = i; st[sp].olen = olen + 1; sp++; }
        }
    }
    /* X: the rules of a leaf with several are pairwise exclusive on the path (a nondet judgment tries
     * them all) */
    for (int i = 0; i < ncand && !nondet_j[cur_j]; i++)
        for (int j = i + 1; j < ncand; j++) {
            if (g_exclusive(x->cand[i], x->cand[j])) { nexclusive_pairs++; continue; }
            char m[256];
            snprintf(m, sizeof m, "rules \"%s\" and \"%s\" share a leaf and are not shown exclusive", rules[x->cand[i]].label, rules[x->cand[j]].label);
            report(m);
        }
    /* E: every rule the leaf does not list is contradicted by the path, or excluded by G */
    for (int s = 0; s < nr; s++) {
        if (rules[s].head != cur_j) continue;
        bool listed = false;
        for (int ci = 0; ci < ncand; ci++) if (x->cand[ci] == s) listed = true;
        if (listed) continue;
        if (!contradicts(rules[s].lhs) && g_excluded(s)) { nexcluded++; continue; }
        if (!contradicts(rules[s].lhs)) {
            char m[256];
            snprintf(m, sizeof m, "an input matching rule \"%s\" reaches %s%s%s", rules[s].label, ncand ? "the leaf of rule \"" : "a failure", ncand ? rules[x->cand[0]].label : "", ncand ? "\"" : "");
            report(m);
        }
    }
}

/* ------------------------------------------------- generated C against the DAG
 * The dispatch code rulec writes is regular: per judgment J a procedure p<J> (p<J>_rules when J has a
 * native operation) whose first statement jumps to the root, one line
 *   n<id>: switch (RC_TAG_<rep>(<occurrence>)) { case <ctor>: goto <label>; ... default: goto <label>; }
 * per switch node, one block "r<id>: { /" "* <label> *" "/" containing RC_RULE(<id>) per rule alone at a
 * leaf, and one block "l<node>: {" per leaf with several rules, holding a block per rule in the leaf's
 * order ("{ /" "* <label> *" "/" for the first, "c<node>_<i>: { ..." for the others), each ending its
 * trial with rc_trial_end(tm_, <rule id>).
 * Labels: r<rule> a leaf of one rule, l<node> a leaf of several, f a failure, n<id> a switch.  This
 * checks that the code is the DAG.
 * A judgment written as a block of its one caller is the same code inside the caller's rule: its first
 * line "{ /" "* b<J> NAME: a0=X a1=Y ... *" "/" names the judgment and what its arguments are called
 * there (an occurrence's root is one of those names), its failure label is f<J>, and its last line is
 * "} /" "* end b<J> *" "/"; blocks nest. */
#define MAXBLK 64
/* the ctor-different tests the C writes, by the code they are in: a rule alone at its leaves (node -1) or
 * candidate ci of the trial leaf node */
typedef struct { int rule, node, ci, c, olen; int occ[16]; } Tested;   /* olen -1: the value's occurrence not known */
static Tested *tested; static long ntested, tested_cap;
static bool *table_leaf_rule;   /* a rule written as a table's leaf */
static int parse_occ(const char *s, int *occ, int *olen);
/* the locals the code being read holds occurrences in (T *v<N> = <occurrence>;), by block depth */
typedef struct { char name[48]; int occ[16], olen, depth; } VLoc;
static VLoc vloc[1024]; static int nvloc;
static void note_tested(int rule, int node, int ci, const char *line) {
    const char *t = strstr(line, "rc_test_");
    if (!t || rule < 0) return;
    t += 8;
    while (isdigit((unsigned char)*t)) t++;
    if (strncmp(t, "_tag(", 5)) return;
    t += 5;
    const char *arg = t;
    int d = 1; const char *last = NULL;
    for (; *t && d; t++) {
        if (*t == '(') d++;
        else if (*t == ')') d--;
        else if (*t == ',' && d == 1) last = t;
    }
    if (d || !last) return;
    if (ntested == tested_cap) { tested_cap = tested_cap ? 2 * tested_cap : 1024; tested = realloc(tested, (size_t)tested_cap * sizeof *tested); }
    Tested *x = &tested[ntested++];
    *x = (Tested){rule, node, ci, atoi(last + 1), -1, {0}};
    /* the tested value: an occurrence written out, or a local holding one */
    char e[512];
    size_t n = (size_t)(last - arg);
    if (n >= sizeof e) return;
    memcpy(e, arg, n); e[n] = 0;
    int occ[64], olen = 0;
    for (int i = nvloc - 1; i >= 0; i--)
        if (!strcmp(vloc[i].name, e)) { memcpy(x->occ, vloc[i].occ, sizeof x->occ); x->olen = vloc[i].olen; return; }
    if (parse_occ(e, occ, &olen) == (int)n && olen <= 16) { memcpy(x->occ, occ, (size_t)olen * sizeof(int)); x->olen = olen; }
}
/* a local T *v<N> = <occurrence>; of the code being read */
static void note_local(const char *p, int depth) {
    char name[48]; int k;
    if (sscanf(p, "T *%47[A-Za-z0-9_] = %n", name, &k) != 1 || name[0] != 'v' || nvloc == 1024) return;
    const char *e = p + k;
    size_t n = strlen(e);
    if (!n || e[n - 1] != ';') return;
    char b[512];
    if (n - 1 >= sizeof b) return;
    memcpy(b, e, n - 1); b[n - 1] = 0;
    int occ[64], olen = 0;
    if (parse_occ(b, occ, &olen) != (int)(n - 1) || olen > 16) return;
    VLoc *v = &vloc[nvloc++];
    snprintf(v->name, sizeof v->name, "%s", name); memcpy(v->occ, occ, (size_t)olen * sizeof(int)); v->olen = olen; v->depth = depth;
}
static void forget_locals(int depth) { while (nvloc && vloc[nvloc - 1].depth >= depth) nvloc--; }
/* the code of rule (node, ci) writes a test against c of the value at occ */
static bool was_tested(int rule, int node, int ci, int c, const int *occ, int olen) {
    for (long i = 0; i < ntested; i++)
        if (tested[i].rule == rule && tested[i].node == node && tested[i].ci == ci && tested[i].c == c &&
            (tested[i].olen < 0 || (tested[i].olen == olen && !memcmp(tested[i].occ, occ, (size_t)olen * sizeof(int)))))
            return true;
    return false;
}
/* a table (rc_td<J>, rc_tl<J>) being read: its node records and leaves */
typedef struct { int id, off, arg, ncase, dflt; int *cs; } TabNode;
static TabNode *tnodes; static int ntnodes, tnode_cap, tab_off;
static int *tleaf; static int ntleaf, tleaf_cap;
static int parse_ints(const char *p, int *out, int cap) {   /* comma-separated integers (INT32_MIN allowed) */
    int n = 0;
    while (*p) {
        while (*p == ' ' || *p == ',') p++;
        if (!*p) break;
        if (!strncmp(p, "INT32_MIN", 9)) { if (n < cap) out[n] = INT32_MIN; n++; p += 9; continue; }
        char *e; long v = strtol(p, &e, 10);
        if (e == p) return -1;
        if (n < cap) out[n] = (int)v;
        n++; p = e;
    }
    return n;
}
static char blk_names[MAXBLK][16][48];   /* per open block: its arguments' names */
static int blk_nargs[MAXBLK], blk_top = -1;
static char fail_label[24] = "f";
static int parse_occ(const char *s, int *occ, int *olen) {   /* returns characters consumed or -1 */
    const char *p = s;
    if (!strncmp(p, "RC_KID_", 7)) {
        p += 7;
        while (isalnum((unsigned char)*p) || *p == '_') p++;
        if (*p++ != '(') return -1;
        int n = parse_occ(p, occ, olen);
        if (n < 0) return -1;
        p += n;
        if (*p++ != ',' || *p++ != ' ') return -1;
        char *e; long k = strtol(p, &e, 10);
        if (e == p || *e != ')') return -1;
        occ[(*olen)++] = (int)k;
        p = e + 1;
        return (int)(p - s);
    }
    if (blk_top >= 0) {   /* in a block: one of its arguments' names */
        int n = 0;
        while (isalnum((unsigned char)p[n]) || p[n] == '_') n++;
        for (int a = 0; a < blk_nargs[blk_top]; a++)
            if ((int)strlen(blk_names[blk_top][a]) == n && !strncmp(p, blk_names[blk_top][a], (size_t)n)) {
                *olen = 0;
                occ[(*olen)++] = a;
                return (int)(p + n - s);
            }
        return -1;
    }
    if (*p != 'a') return -1;
    char *e; long a = strtol(p + 1, &e, 10);
    if (e == p + 1) return -1;
    *olen = 0;
    occ[(*olen)++] = (int)a;
    return (int)(e - s);
}
static bool label_is(const char *lab, int child) {
    N *x = &nodes[child];
    char want[32];
    if (x->kind == 1 && x->ncand > 1) snprintf(want, sizeof want, "l%d", child);
    else if (x->kind == 1) snprintf(want, sizeof want, "r%d", x->rule);
    else if (x->kind == 0) snprintf(want, sizeof want, "%s", fail_label);
    else snprintf(want, sizeof want, "n%d", child);
    return !strcmp(lab, want);
}
static void reach(int id, bool *seen) {
    if (seen[id]) return;
    seen[id] = true;
    if (nodes[id].kind == 2) { for (int i = 0; i < nodes[id].ncase; i++) reach(nodes[id].ch[i], seen); if (nodes[id].dflt >= 0) reach(nodes[id].dflt, seen); }
}
static long check_c(const char *cpath) {
    char *src = slurp(cpath);
    long bad = 0, nsw = 0, nblk = 0;
    int cur = -1;            /* judgment of the current procedure body (the one with the DAG) */
    bool expect_root = false;
    bool *seen_sw = calloc((size_t)nn, 1), *seen_blk = calloc((size_t)nr, 1), *proc_seen = calloc(MAXC, 1);
    bool *reachable = calloc((size_t)nn, 1);
    int blk_rule = -1;
    int trial = -1, trial_i = 0, trial_rule = -1;   /* the trial block being read, its next candidate, the current one */
    bool *seen_trial = calloc((size_t)nn, 1);
    long ntrial = 0, ntables = 0, ntable_leaves = 0;
    int own_rule = -1, own_node = -1, own_ci = -1;   /* whose code the tests read now are in */
    int tab_mode = 0, tab_j = -1;                    /* reading a table's nodes (1) or leaves (2) */
    table_leaf_rule = calloc((size_t)nr, 1);
    int *ints = malloc(65536 * sizeof(int));
#define BAD(...) do { bad++; if (bad <= 20) { fprintf(stderr, "rulec_validate: generated C: "); fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); } } while (0)
    for (char *line = strtok(src, "\n"); line; line = strtok(NULL, "\n")) {
        int j; char tail[64];
        if (trial >= 0 && (line[0] == 'r' || line[0] == 'l' || line[0] == 'n' || line[0] == 'f' || line[0] == 's' || line[0] == '}')) {
            if (line[0] != '}' || line[1] == 0) {
                if (trial_i != nodes[trial].ncand) BAD("trial block l%d lists %d of its leaf's %d rules", trial, trial_i, nodes[trial].ncand);
                trial = -1;
            }
        }
        {   /* a block: the caller's state kept, the judgment's read */
            const char *q = line;
            while (*q == ' ') q++;
            int bj;
            static struct { int cur, blk_rule; bool expect_root; char fail[24]; int own_rule, own_node, own_ci; } saved[MAXBLK];
            static bool *saved_reach[MAXBLK];
            if (sscanf(q, "{ /* b%d ", &bj) == 1) {
                if (cur < 0 || blk_top + 1 >= MAXBLK) { BAD("block b%d outside a procedure, or blocks nested too deep", bj); continue; }
                if (bj < 0 || bj >= nc || !judgment[bj]) { BAD("block b%d is not a judgment", bj); continue; }
                blk_top++;
                saved[blk_top].cur = cur; saved[blk_top].blk_rule = blk_rule; saved[blk_top].expect_root = expect_root;
                saved[blk_top].own_rule = own_rule; saved[blk_top].own_node = own_node; saved[blk_top].own_ci = own_ci;
                memcpy(saved[blk_top].fail, fail_label, sizeof fail_label);
                if (!saved_reach[blk_top]) saved_reach[blk_top] = calloc((size_t)nn, 1);
                memcpy(saved_reach[blk_top], reachable, (size_t)nn);
                blk_nargs[blk_top] = 0;
                for (const char *t = strstr(q, ": "); t && (t = strstr(t, " a")); ) {
                    int ai; char nm[48];
                    if (sscanf(t, " a%d=%47[A-Za-z0-9_]", &ai, nm) != 2) { t += 2; continue; }
                    if (ai != blk_nargs[blk_top] || ai >= 16) { BAD("block b%d names its arguments out of order", bj); break; }
                    snprintf(blk_names[blk_top][ai], sizeof blk_names[0][0], "%s", nm);
                    blk_nargs[blk_top]++;
                    t += 2;
                }
                if (blk_nargs[blk_top] != carity[bj]) BAD("block b%d names %d arguments of %s's %d", bj, blk_nargs[blk_top], cname[bj], carity[bj]);
                for (int a = 0; a < blk_nargs[blk_top]; a++) for (int b2 = 0; b2 < a; b2++)
                    if (!strcmp(blk_names[blk_top][a], blk_names[blk_top][b2])) BAD("block b%d names two arguments alike", bj);
                if (proc_seen[bj]) BAD("%s is written twice", cname[bj]);
                proc_seen[bj] = true;
                cur = bj; expect_root = true; blk_rule = -1;
                snprintf(fail_label, sizeof fail_label, "f%d", bj);
                memset(reachable, 0, (size_t)nn);
                if (root_of[bj] >= 0) reach(root_of[bj], reachable);
                continue;
            }
            if (sscanf(q, "} /* end b%d */", &bj) == 1) {
                if (blk_top < 0 || cur != bj) { BAD("the end of block b%d does not close it", bj); continue; }
                cur = saved[blk_top].cur; blk_rule = saved[blk_top].blk_rule; expect_root = saved[blk_top].expect_root;
                own_rule = saved[blk_top].own_rule; own_node = saved[blk_top].own_node; own_ci = saved[blk_top].own_ci;
                memcpy(fail_label, saved[blk_top].fail, sizeof fail_label);
                memcpy(reachable, saved_reach[blk_top], (size_t)nn);
                blk_top--;
                forget_locals(blk_top + 2);
                continue;
            }
        }
        /* a procedure's definition: "static [attributes ]T *p<J>..." or "static int p<J>..." */
        const char *hd = line;
        char hbuf[160];
        if (!strncmp(line, "static __attribute__((", 22) && strstr(line, ")) ")) {
            snprintf(hbuf, sizeof hbuf, "static %s", strstr(line, ")) ") + 3);
            hd = hbuf;
        }
        bool nd_proc = sscanf(hd, "static int p%d%63[^(]", &j, tail) >= 1 && strchr(line, '{');
        if (nd_proc || (sscanf(hd, "static T *p%d%63[^(]", &j, tail) >= 1 && strchr(line, '{'))) {
            bool rules_version = !nd_proc && !strncmp(tail, "_rules", 6);
            if (j < 0 || j >= nc || !judgment[j]) { BAD("procedure p%d is not a judgment", j); cur = -1; continue; }
            if (nd_proc != nondet_j[j]) BAD("p%d (%s) is %s, its DAG says %s", j, cname[j], nd_proc ? "nondet" : "not nondet", nondet_j[j] ? "nondet" : "not");
            /* the body with the DAG: p<J>_rules when it exists, else p<J> */
            bool has_rules_version = strstr(src + (line - src) + strlen(line) + 1, "") != NULL && false;
            (void)has_rules_version;
            if (rules_version || !proc_seen[j]) {
                cur = j; expect_root = true;
                memset(reachable, 0, (size_t)nn);
                if (root_of[j] >= 0) reach(root_of[j], reachable);
            } else cur = -1;
            if (rules_version) proc_seen[j] = true;
            continue;
        }
        if (!strncmp(line, "static ", 7) || !strncmp(line, "struct ", 7)) { cur = -1; continue; }   /* another function or a continuation's object */
        if (cur < 0) continue;
        const char *p = line;
        while (*p == ' ') p++;
        {   /* a table: its node records, one per line, then its leaves (rule, value index) */
            int tj;
            if (sscanf(p, "static const int32_t rc_td%d[] = {", &tj) == 1) {
                if (tj != cur) BAD("table rc_td%d in the code of %s", tj, cname[cur]);
                tab_mode = 1; tab_j = tj; ntnodes = 0; tab_off = 0; ntleaf = 0; expect_root = false; ntables++;
                continue;
            }
            if (sscanf(p, "static const uint16_t rc_tl%d[] = {", &tj) == 1) {
                if (tj != tab_j) BAD("leaves rc_tl%d without their table", tj);
                tab_mode = 2;
                continue;
            }
            if (tab_mode && !strncmp(p, "};", 2)) {
                if (tab_mode == 2) {   /* the table read: its records against the DAG */
                    if (!ntnodes || tnodes[0].id != root_of[cur]) BAD("table rc_td%d does not start at %s's DAG root", tab_j, cname[cur]);
                    for (int i = 0; i < ntleaf / 2; i++) {
                        int r = tleaf[2 * i];
                        if (r < 0 || r >= nr || rules[r].head != cur) { BAD("table rc_td%d: leaf %d names no rule of %s", tab_j, i, cname[cur]); continue; }
                        seen_blk[r] = true; table_leaf_rule[r] = true; ntable_leaves++;
                    }
                    for (int i = 0; i < ntnodes; i++) {
                        TabNode *t = &tnodes[i];
                        if (t->id < 0 || t->id >= nn || nodes[t->id].kind != 2) { BAD("table rc_td%d: n%d is not a switch node", tab_j, t->id); continue; }
                        if (!reachable[t->id]) { BAD("table rc_td%d: n%d is not reachable from %s's root", tab_j, t->id, cname[cur]); continue; }
                        N *x = &nodes[t->id];
                        seen_sw[t->id] = true; nsw++;
                        if (x->olen != 1 || x->occ[0] != t->arg) BAD("table rc_td%d: n%d tests another occurrence than the DAG", tab_j, t->id);
                        if (t->ncase != x->ncase) { BAD("table rc_td%d: n%d's cases differ from the DAG", tab_j, t->id); continue; }
                        /* a target: a node's offset, ~leaf, or INT32_MIN (no rule) */
                        #define TARGET_IS(tg, child) ( \
                            nodes[child].kind == 0 ? (tg) == INT32_MIN : \
                            nodes[child].kind == 1 ? ((tg) < 0 && (tg) != INT32_MIN && ~(tg) < ntleaf / 2 && nodes[child].ncand == 1 && tleaf[2 * ~(tg)] == nodes[child].rule) : \
                            ({ bool f_ = false; for (int q_ = 0; q_ < ntnodes; q_++) if (tnodes[q_].off == (tg) && tnodes[q_].id == (child)) f_ = true; f_; }))
                        for (int c = 0; c < t->ncase; c++) {
                            int tag = t->cs[2 * c], tg = t->cs[2 * c + 1], k = -1;
                            if (c && tag <= t->cs[2 * c - 2]) BAD("table rc_td%d: n%d's tags are not ascending", tab_j, t->id);
                            for (int q = 0; q < x->ncase; q++) if (x->cc[q] == tag) k = q;
                            if (k < 0 || !TARGET_IS(tg, x->ch[k])) BAD("table rc_td%d: n%d's case %d differs from the DAG", tab_j, t->id, tag);
                        }
                        if (x->dflt >= 0 ? !TARGET_IS(t->dflt, x->dflt) : t->dflt != INT32_MIN) BAD("table rc_td%d: n%d's default differs from the DAG", tab_j, t->id);
                        #undef TARGET_IS
                    }
                    for (int i = 0; i < ntnodes; i++) free(tnodes[i].cs);
                }
                tab_mode = tab_mode == 1 ? -1 : 0;   /* -1: between the nodes and the leaves */
                continue;
            }
            if (tab_mode == 1) {
                int id;
                const char *q = strstr(p, "*/");
                if (sscanf(p, "/* n%d */", &id) != 1 || !q) { BAD("table rc_td%d: a line that is no node record", tab_j); continue; }
                int n = parse_ints(q + 2, ints, 65536);
                if (n < 3 || n > 65536 || n != 3 + 2 * ints[1]) { BAD("table rc_td%d: n%d's record is malformed", tab_j, id); continue; }
                if (ntnodes == tnode_cap) { tnode_cap = tnode_cap ? 2 * tnode_cap : 64; tnodes = realloc(tnodes, (size_t)tnode_cap * sizeof *tnodes); }
                TabNode *t = &tnodes[ntnodes++];
                t->id = id; t->off = tab_off; t->arg = ints[0]; t->ncase = ints[1]; t->dflt = ints[2];
                t->cs = malloc((size_t)(2 * t->ncase + 1) * sizeof(int));
                memcpy(t->cs, ints + 3, (size_t)(2 * t->ncase) * sizeof(int));
                tab_off += n;
                continue;
            }
            if (tab_mode == 2) {
                int n = parse_ints(p, ints, 65536);
                if (n < 0 || n > 65536) { BAD("table rc_td%d: a malformed leaf line", tab_j); continue; }
                for (int i = 0; i < n; i++) {
                    if (ntleaf == tleaf_cap) { tleaf_cap = tleaf_cap ? 2 * tleaf_cap : 256; tleaf = realloc(tleaf, (size_t)tleaf_cap * sizeof(int)); }
                    tleaf[ntleaf++] = ints[i];
                }
                continue;
            }
            if (tab_mode == -1) tab_mode = 0;
        }
        if (strstr(p, "rc_test_")) note_tested(own_rule, own_node, own_ci, p);
        if (p[0] == 'T' && p[1] == ' ') note_local(p, blk_top + 1);
        if (expect_root && !strncmp(p, "goto ", 5)) {
            char lab[32];
            if (sscanf(p, "goto %31[^;];", lab) == 1 && !label_is(lab, root_of[cur])) BAD("p%d (%s) starts at %s, not at its DAG root", cur, cname[cur], lab);
            expect_root = false;
            continue;
        }
        if (expect_root && strncmp(p, "rc_roots", 8) && strncmp(p, "rc_safepoint", 12) && strncmp(p, "a", 1) && strncmp(p, "if (rc_trace_on)", 16) && strncmp(p, "#", 1))
            { /* native-operation wrapper or safepoint prelude lines are skipped until the root jump */ }
        int id;
        if (line[0] == 'n' && sscanf(line, "n%d: switch (RC_TAG_", &id) == 1) {
            nsw++;
            if (id < 0 || id >= nn || nodes[id].kind != 2) { BAD("n%d is not a switch node", id); continue; }
            if (!reachable[id]) { BAD("n%d in p%d is not reachable from %s's root", id, cur, cname[cur]); continue; }
            if (seen_sw[id] && 0) {}
            seen_sw[id] = true;
            N *x = &nodes[id];
            const char *q = strchr(line, '(');                /* "(RC_TAG_rep(" */
            q = strchr(q + 1, '(') + 1;                       /* start of the occurrence */
            int occ[64], olen = 0;
            int used = parse_occ(q, occ, &olen);
            if (used < 0 || !occ_eq(occ, olen, x->occ, x->olen)) { BAD("n%d tests another occurrence than the DAG", id); continue; }
            /* cases */
            int ncase = 0; const char *c = strstr(line, "{");
            bool ok = true; char dlab[32] = "";
            for (const char *t = c; (t = strstr(t, "case ")); ) {
                int ctor; char lab[32];
                if (sscanf(t, "case %d: goto %31[^;];", &ctor, lab) != 2) { ok = false; break; }
                if (ncase >= x->ncase || x->cc[ncase] != ctor || !label_is(lab, x->ch[ncase])) ok = false;
                ncase++;
                t += 5;
            }
            const char *dd = strstr(line, "default: goto ");
            if (!dd || sscanf(dd, "default: goto %31[^;];", dlab) != 1) ok = false;
            else if (x->dflt >= 0 ? !label_is(dlab, x->dflt) : strcmp(dlab, fail_label)) ok = false;
            if (!ok || ncase != x->ncase) BAD("n%d's cases differ from the DAG", id);
            continue;
        }
        if (line[0] == 'r' && sscanf(line, "r%d: { /*", &id) == 1) {
            nblk++;
            if (id < 0 || id >= nr) { BAD("block r%d names no rule", id); blk_rule = -1; continue; }
            const char *lb = strstr(line, "/* ");
            char label[256];
            if (!lb || sscanf(lb, "/* %255s", label) != 1 || strcmp(label, rules[id].label)) BAD("block r%d is not labelled %s", id, rules[id].label);
            if (rules[id].head != cur) BAD("block of rule %s is in p%d, not in its judgment's procedure", rules[id].label, cur);
            seen_blk[id] = true;
            blk_rule = id;
            own_rule = id; own_node = -1; own_ci = -1;
            forget_locals(blk_top + 1);
            continue;
        }
        if (line[0] == 'l' && sscanf(line, "l%d: {", &id) == 1) {
            if (id < 0 || id >= nn || nodes[id].kind != 1 || nodes[id].ncand < 2) { BAD("l%d is not a leaf of several rules", id); continue; }
            if (!reachable[id]) { BAD("l%d in p%d is not reachable from %s's root", id, cur, cname[cur]); continue; }
            seen_trial[id] = true; ntrial++;
            trial = id; trial_i = 0; trial_rule = nodes[id].cand[0];
            continue;
        }
        if (trial >= 0) {
            int ci, cn;
            const char *lb = strstr(p, "/* ");
            bool first = !strncmp(p, "{ /* ", 5), later = sscanf(p, "c%d_%d: { /*", &cn, &ci) == 2;
            if ((first || later) && lb) {
                char label[256];
                if (trial_i >= nodes[trial].ncand) { BAD("trial block l%d has more rules than its leaf", trial); continue; }
                if (later && (cn != trial || ci != trial_i)) BAD("trial block l%d: candidate label c%d_%d out of order", trial, cn, ci);
                if (first && trial_i != 0) BAD("trial block l%d: an unlabelled candidate after the first", trial);
                trial_rule = nodes[trial].cand[trial_i];
                if (sscanf(lb, "/* %255s", label) != 1 || strcmp(label, rules[trial_rule].label)) BAD("trial block l%d: candidate %d is not %s", trial, trial_i, rules[trial_rule].label);
                own_rule = trial_rule; own_node = trial; own_ci = trial_i;
                forget_locals(blk_top + 1);
                trial_i++;
                continue;
            }
            if (nondet_j[cur] && strstr(p, "rc_trial_")) BAD("l%d of the nondet %s commits to one rule", trial, cname[cur]);
            const char *te = strstr(p, "rc_trial_end(tm_, ");
            int tr;
            if (te && sscanf(te, "rc_trial_end(tm_, %d)", &tr) == 1 && tr != trial_rule) BAD("trial block l%d: a candidate of rule %d ends its trial as rule %d", trial, trial_rule, tr);
            continue;
        }
        int rr;
        if (blk_rule >= 0 && (sscanf(p, "RC_RULE(%d);", &rr) == 1 || (nondet_j[cur] && sscanf(p, "RC_COUNT_RULE(%d);", &rr) == 1))) {
            if (rr != blk_rule) BAD("block r%d records rule %d", blk_rule, rr);
            blk_rule = -1;
        }
    }
    for (int c = 0; c < nc; c++) {
        if (!judgment[c] || root_of[c] < 0) continue;
        bool *rch = calloc((size_t)nn, 1);
        reach(root_of[c], rch);
        for (int i = 0; i < nn; i++) if (rch[i] && nodes[i].kind == 2 && !seen_sw[i]) BAD("switch node %d of %s is not in the code", i, cname[c]);
        free(rch);
    }
    /* every rule alone at a reachable leaf has its block; every reachable leaf of several rules its trial block */
    bool *alone = calloc((size_t)nr, 1);
    for (int c = 0; c < nc; c++) {
        if (!judgment[c] || root_of[c] < 0) continue;
        bool *rch = calloc((size_t)nn, 1);
        reach(root_of[c], rch);
        for (int i = 0; i < nn; i++) {
            if (!rch[i] || nodes[i].kind != 1) continue;
            if (nodes[i].ncand == 1) alone[nodes[i].rule] = true;
            else if (!seen_trial[i]) BAD("leaf %d of %s (several rules) has no trial block", i, cname[c]);
        }
        free(rch);
    }
    for (int r = 0; r < nr; r++) if (alone[r] && !seen_blk[r]) BAD("rule %s has no block", rules[r].label);
    /* D: a test not written is decided on every path to the code it is left out of; a table's leaf writes none */
    long ndecided = 0, nevaluated = 0;
    for (int r = 0; r < nr; r++) {
        if (!alone[r]) continue;
        bool ev[MAXRV];
        if (table_leaf_rule[r]) evaluated_premises(&rules[r], ev);
        int w = (rules[r].np + 63) / 64;
        uint64_t *m = malloc((size_t)(w ? w : 1) * sizeof(uint64_t));
        for (int q = 0; q < w; q++) m[q] = ~UINT64_C(0);
        for (int i = 0; i < nn; i++) if (nodes[i].kind == 1 && nodes[i].ncand == 1 && nodes[i].rule == r && dmask[i]) for (int q = 0; q < w; q++) m[q] &= dmask[i][q];
        for (int j = 0; j < rules[r].np; j++) {
            int C;
            bool test = ctor_test(&rules[r].prem[j], &C), dec = DBIT(m, j);
            if (table_leaf_rule[r]) {
                if (test && dec) ndecided++;
                else if (ev[j]) nevaluated++;
                else BAD("rule %s is a table's leaf, but its premise %d is neither a test the dispatch decides nor evaluated by the compiler", rules[r].label, j);
                continue;
            }
            int occ[64], olen = 0;
            if (!test || !var_occ(rules[r].lhs, rules[r].prem[j].args[0]->vi, occ, &olen) || was_tested(r, -1, -1, C, occ, olen)) continue;
            if (dec) ndecided++;
            else BAD("rule %s: its test against %s is not written, and the dispatch does not decide it", rules[r].label, cname[C]);
        }
        free(m);
    }
    for (int x = 0; x < nn; x++) {
        if (!seen_trial[x] || !dmask[x]) continue;
        for (int ci = 0; ci < nodes[x].ncand; ci++) {
            int r = nodes[x].cand[ci];
            for (int j = 0; j < rules[r].np; j++) {
                int C;
                int occ[64], olen = 0;
                if (!ctor_test(&rules[r].prem[j], &C) || !var_occ(rules[r].lhs, rules[r].prem[j].args[0]->vi, occ, &olen) ||
                    was_tested(r, x, ci, C, occ, olen)) continue;
                if (DBIT(dmask[x] + ci * dwords[x], j)) ndecided++;
                else BAD("rule %s (a candidate of l%d): its test against %s is not written, and the dispatch does not decide it", rules[r].label, x, cname[C]);
            }
        }
    }
    free(alone); free(seen_trial); free(ints);
    printf("rulec_validate: generated C: %ld switch lines, %ld rule blocks, %ld trial blocks, %ld tables (%ld leaves) checked against the DAG; "
           "%ld tests not written, each decided by the dispatch; %ld premises evaluated by the compiler: %ld problems\n", nsw, nblk, ntrial, ntables,
           ntable_leaves, ndecided, nevaluated, bad);
    free(src);
    return bad;
}

int main(int argc, char **argv) {
    if (argc != 3 && argc != 4) die("usage: rulec_validate WIRE DAG [GENERATED.c]");
    char *w = slurp(argv[1]);
    binding_query_rule = calloc(MAXC, 1);
    static char *rows_seen_name[MAXC * 2], *rows_seen_text[MAXC * 2]; static bool rows_seen_kind[MAXC * 2]; int nrows_seen = 0;
    for (char *line = strtok(w, "\n"); line; line = strtok(NULL, "\n")) {
        const char *p = line;
        const char *line_text = line;
        X *x = rd(&p);
        if (!x) continue;
        /* a declaration repeated identically (joined theories share it) is one declaration */
        if (hd(x, "TypeDecl") || hd(x, "GrammarRuleV2")) {
            bool seen = false;
            for (int i = 0; i < nrows_seen && !seen; i++)
                if (!strcmp(rows_seen_name[i], x->v[1]->s) && rows_seen_kind[i] == hd(x, "TypeDecl")) {
                    if (strcmp(rows_seen_text[i], line_text)) die("%s declared twice, differently", x->v[1]->s);
                    seen = true;
                }
            if (seen) continue;
            if (nrows_seen == MAXC * 2) die("too many declarations");
            rows_seen_name[nrows_seen] = x->v[1]->s; rows_seen_kind[nrows_seen] = hd(x, "TypeDecl");
            rows_seen_text[nrows_seen++] = strdup(line_text);
        }
        if (hd(x, "TypeDecl")) sname[ns++] = x->v[1]->s;
        else if (hd(x, "GrammarRuleV2")) {
            if (nc == MAXC) die("too many constructors");
            cname[nc] = x->v[1]->s; csort[nc] = sort_of(x->v[2]->s);
            X **ps; carity[nc] = list_items(x->v[3], &ps);
            cargs[nc] = calloc((size_t)(carity[nc] ? carity[nc] : 1), sizeof(int));
            for (int i = 0; i < carity[nc]; i++) cargs[nc][i] = sort_of(ps[i]->v[2]->v[1]->s);
            free(ps);
            nc++;
        } else if (hd(x, "Judgment")) {
            int c = ctor_of(x->v[1]->s);
            if (c < 0) die("(Judgment %s): no such constructor", x->v[1]->s);
            judgment[c] = true;
        } else if (hd(x, "ScopedRewriteRuleV1")) {
            R *r = &rules[nr];
            nvnames = 0;
            r->label = x->v[1]->s;
            r->lhs = pat(x->v[4]);
            r->rhs = pat(x->v[5]);
            r->head = r->lhs->c;
            X **ps; r->np = list_items(x->v[3], &ps);
            r->prem = calloc((size_t)(r->np ? r->np : 1), sizeof(Q));
            /* variables bound so far: those of the left side, then each premise's target */
            bool bound[MAXRV] = {0};
            mark_vars(r->lhs, bound);
            for (int j = 0; j < r->np; j++) {
                if (hd(ps[j], "Congruence")) {
                    r->prem[j].src = pat(ps[j]->v[1]); r->prem[j].tgt = pat(ps[j]->v[2]);
                    mark_vars(r->prem[j].tgt, bound);
                } else if (hd(ps[j], "RelationQuery")) {
                    Q *q = &r->prem[j];
                    q->rel = true; q->test = -1; q->relname = ps[j]->v[1]->s;
                    X **as; q->nrel = list_items(ps[j]->v[2], &as);
                    q->args = calloc((size_t)(q->nrel ? q->nrel : 1), sizeof(P *));
                    for (int a = 0; a < q->nrel; a++) {
                        q->args[a] = pat(as[a]);
                        if (!all_bound(q->args[a], bound)) binding_query_rule[nr] = true;
                        mark_vars(q->args[a], bound);
                    }
                    free(as);
                } else die("unknown premise form in rule %s", r->label);
            }
            free(ps);
            r->nv = nvnames;
            judgment[r->head] = true;
            nr++;
        }
    }
    /* rules in functional form: a call nested in a premise's arguments or the right side is made a
     * premise before it (call by value, innermost first, left to right; the right side's after every
     * premise), as the module's reading of such rules says; written here independently of rulec */
    for (int i = 0; i < nr; i++) {
        R *r = &rules[i];
        static Q out[MAXRV]; int nout = 0;
        for (int j = 0; j < r->np; j++) {
            if (!r->prem[j].rel) for (int a = 0; a < r->prem[j].src->n; a++) r->prem[j].src->k[a] = vflatten(r, r->prem[j].src->k[a], out, &nout);
            if (nout == MAXRV) die("too many premises");
            out[nout++] = r->prem[j];
        }
        r->rhs = vflatten(r, r->rhs, out, &nout);
        if (nout != r->np) {
            r->prem = realloc(r->prem, (size_t)nout * sizeof(Q));
            memcpy(r->prem, out, (size_t)nout * sizeof(Q));
            r->np = nout;
        }
    }
    char *d = slurp(argv[2]);
    for (int i = 0; i < MAXC; i++) root_of[i] = -1;
    int declared_nodes = -1;
    for (char *line = strtok(d, "\n"); line; line = strtok(NULL, "\n")) {
        const char *p = line;
        X *x = rd(&p);
        if (!x) continue;
        if (hd(x, "dag-file")) {
            if (atoi(x->v[3]->s) != nr) die("the DAG file was written for %s rules, the wire has %d", x->v[3]->s, nr);
            declared_nodes = atoi(x->v[4]->s);
            nodes = calloc((size_t)declared_nodes, sizeof(N));
        } else if (hd(x, "node")) {
            int id = atoi(x->v[1]->s);
            if (!nodes || id < 0 || id >= declared_nodes) die("node id out of range");
            N *n = &nodes[id];
            if (id >= nn) nn = id + 1;
            if (is(x->v[2], "fail")) n->kind = 0;   /* an (excluded ...) list is checked by E as any unlisted rule */
            else if (is(x->v[2], "leaf")) {
                n->kind = 1; n->rule = -1; n->ncand = 0;
                for (int c = 3; c < x->n; c++) {
                    if (hd(x->v[c], "excluded")) continue;
                    int found = -1;
                    for (int r = 0; r < nr; r++) if (!strcmp(rules[r].label, x->v[c]->s)) found = r;
                    if (found < 0) die("leaf names an unknown rule %s", x->v[c]->s);
                    if (n->ncand == 64) die("leaf lists too many rules");
                    n->cand[n->ncand++] = found;
                }
                if (!n->ncand) die("leaf lists no rule");
                n->rule = n->cand[0];
            } else if (is(x->v[2], "switch")) {
                n->kind = 2;
                X *o = x->v[3]; n->olen = o->n - 1;
                for (int i = 1; i < o->n; i++) n->occ[i - 1] = atoi(o->v[i]->s);
                X *cs = x->v[4]; n->ncase = cs->n - 1;
                n->cc = calloc((size_t)(n->ncase ? n->ncase : 1), sizeof(int)); n->ch = calloc((size_t)(n->ncase ? n->ncase : 1), sizeof(int));
                for (int i = 1; i < cs->n; i++) {
                    n->cc[i - 1] = ctor_of(cs->v[i]->v[0]->s);
                    if (n->cc[i - 1] < 0) die("case names an unknown constructor");
                    n->ch[i - 1] = atoi(cs->v[i]->v[1]->s);
                }
                n->dflt = atoi(x->v[5]->v[1]->s);
            } else die("unknown node kind");
        } else if (hd(x, "root")) {
            int c = ctor_of(x->v[1]->s);
            if (c < 0 || !judgment[c]) die("root for %s, which is no judgment", x->v[1]->s);
            root_of[c] = atoi(x->v[2]->s);
            if (x->n == 4 && is(x->v[3], "nondet")) nondet_j[c] = true;
        } else if (hd(x, "block") && x->n >= 3) {
            int c = ctor_of(x->v[2]->s);
            if (c >= 0) blocked_j[c] = true;
        } else if (hd(x, "test")) {
            if (x->n < 4 || !x->v[3]->list || x->v[3]->n != 1 || ntests == 256) die("bad test row");
            int k = -1;
            for (int i = 0; i < T_KINDS; i++) if (is(x->v[3]->v[0], t_name[i])) k = i;
            if (k < 0) die("unknown test component %s", x->v[3]->v[0]->s);
            test_rel[ntests] = x->v[2]->s; test_kind[ntests++] = k;
        } else if (hd(x, "fold")) {
            if (x->n < 4 || !x->v[3]->list || x->v[3]->n < 1) die("bad fold row");
            int c = ctor_of(x->v[2]->s), k = F_NONE;
            if (c < 0 || !judgment[c]) die("fold row for %s, which is no judgment", x->v[2]->s);
            if (is(x->v[3]->v[0], "expression")) k = F_EXPRESSION;
            else if (is(x->v[3]->v[0], "append")) k = F_APPEND;
            else if (is(x->v[3]->v[0], "cons")) k = F_CONS;
            else if (is(x->v[3]->v[0], "boolean")) k = F_BOOLEAN;
            else die("unknown fold operation %s", x->v[3]->v[0]->s);
            fold_j[c] = k;
        } else if (hd(x, "rep") && x->n >= 3 && !strncmp(x->v[2]->s, "atoms_", 6)) {
            /* the atoms sort: a nullary constructor named by a decimal integer is that integer; its expression
             * and empty constructors */
            int s = sort_of(x->v[1]->s);
            atoms_sort = s;
            if (x->n >= 4) atoms_expr_c = ctor_of(x->v[3]->s);
            if (x->n >= 5) atoms_empty_c = ctor_of(x->v[4]->s);
            for (int c = 0; c < nc; c++) {
                if (csort[c] != s || judgment[c] || carity[c]) continue;
                char *e; const char *q = cname[c];
                long long v = strtoll(q, &e, 10);
                if (*q && !*e && (isdigit((unsigned char)q[0]) || (q[0] == '-' && isdigit((unsigned char)q[1])))) { clit[c] = true; clit_v[c] = v; }
            }
        }
    }
    /* each relation query answered by a test knows its component */
    for (int i = 0; i < nr; i++)
        for (int j = 0; j < rules[i].np; j++) {
            Q *q = &rules[i].prem[j];
            if (!q->rel) continue;
            for (int t = 0; t < ntests; t++) if (!strcmp(test_rel[t], q->relname)) q->test = test_kind[t];
            if (q->test >= 0 && binding_query_rule[i]) { cur_j = rules[i].head; report("a test with an argument no earlier premise binds"); }
        }
    /* a judgment not marked nondet has at most one result: it queries no relation for unknowns and
     * calls no judgment marked nondet */
    for (int i = 0; i < nr; i++) {
        if (nondet_j[rules[i].head]) continue;
        cur_j = rules[i].head;
        if (binding_query_rule[i]) { char m[256]; snprintf(m, sizeof m, "rule \"%s\" queries a relation for unknowns but its judgment is not nondet", rules[i].label); report(m); }
        for (int j = 0; j < rules[i].np; j++)
            if (!rules[i].prem[j].rel && nondet_j[rules[i].prem[j].src->c]) {
                char m[256]; snprintf(m, sizeof m, "rule \"%s\" calls the nondet %s but its judgment is not nondet", rules[i].label, cname[rules[i].prem[j].src->c]);
                report(m);
            }
    }
    rule_reached = calloc((size_t)nr, 1);
    dmask = calloc((size_t)(nn ? nn : 1), sizeof *dmask);
    dwords = calloc((size_t)(nn ? nn : 1), sizeof *dwords);
    int nj = 0;
    for (int c = 0; c < nc; c++) {
        if (!judgment[c]) continue;
        nj++;
        if (root_of[c] < 0) { cur_j = c; report("judgment has no DAG"); continue; }
        cur_j = c;
        depth = 0;
        walk(root_of[c]);
    }
    for (int r = 0; r < nr; r++) if (!rule_reached[r]) { cur_j = rules[r].head; char m[256]; snprintf(m, sizeof m, "rule \"%s\" is reached by no leaf", rules[r].label); report(m); }
    printf("rulec_validate: %d judgments, %d rules, %d nodes, %ld paths (%ld rule leaves; %ld exclusions by premises, %ld exclusive pairs at shared leaves): %ld problems\n",
           nj, nr, nn, npaths, nleaves, nexcluded, nexclusive_pairs, nerr);
    long cbad = argc == 4 ? check_c(argv[3]) : 0;
    return nerr || cbad ? 1 : 0;
}
