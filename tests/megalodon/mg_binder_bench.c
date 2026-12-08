/*
 * mg_binder_bench.c - In-process C verification & benchmark harness for the
 * binder-native Megalodon kernel (native.tcalc verbatim + megalodon_binder_kernel.tcalc)
 * running directly on tcalc/reference (tr_fire_ext / tc_find_matches).
 *
 * Compares head-to-head against:
 *   1. Compiled rulec MegalodonKernel (mg_kernel_instance.c) as ground-truth oracle
 *   2. First-order megalodon_kernel.tcalc (2,437 rules; numbers from mg_tcalc_bench)
 *
 * Tests:
 *   - All 8 real .mg files (53 theorems, 158 decls + 24 assoc) in BOTH:
 *       * Live session mode (all declarations sequentially admitted in ONE store)
 *       * Isolated per-theorem mode (one store per theorem with prior theory rows)
 *     verifying 100% acceptance AND exact transitive (axioms, holes) dependency parity.
 *   - Reference-matcher cross-check (tc_find_matches == semi-naive tr_fire_ext final store).
 *   - 17 explicit negative & positive refusal controls (wrong proof, bad hyp, ill-typed
 *     TermApp, non-prop claim, beta-redex def, eta-redex def, non-eta control, duplicate
 *     term/known names, unauthorized param/axiom, direct & indirect cyclic realization,
 *     acyclic realization + unfolding control, unprotected TypeApp, out-of-scope var,
 *     Pf.typeLam in non-pure context).
 *
 * Zero edits to tracked CeTTa / Mettapedia / tcalc files; zero new Python; uses
 * native.tcalc unmodified.
 */

#define _POSIX_C_SOURCE 200809L

#include "mg_compiled_kernel.h"
#include "mg_core.h"
#include "mg_elab.h"
#include "mg_library.h"
#include "mg_run.h"
#include "tcalc_engine.h"

#include <ctype.h>
#include <errno.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static inline uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static void die(const char *file, int line, const char *msg, const char *what) {
    fprintf(stderr, "%s:%d: %s%s%s\n", file, line, msg, what ? ": " : "", what ? what : "");
    exit(2);
}

static void *xrealloc(void *p, size_t n) {
    p = realloc(p, n ? n : 1u);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(2); }
    return p;
}

/* ── S-expression reader (exact runner.c grammar) ────────────────────── */

typedef struct snode {
    char *atom;
    struct snode **item;
    size_t n;
    int line;
} snode;

typedef struct { const char *file, *p; int line; } sreader;

static void s_skip(sreader *r) {
    for (;;) {
        while (*r->p && isspace((unsigned char)*r->p)) { if (*r->p == '\n') r->line++; r->p++; }
        if (*r->p != ';') return;
        while (*r->p && *r->p != '\n') r->p++;
    }
}

static snode *s_read_node(sreader *r) {
    s_skip(r);
    snode *nd = calloc(1, sizeof *nd);
    if (!nd) { fprintf(stderr, "out of memory\n"); exit(2); }
    nd->line = r->line;
    if (*r->p == '(') {
        r->p++;
        for (;;) {
            s_skip(r);
            if (!*r->p) die(r->file, nd->line, "unclosed parenthesis", NULL);
            if (*r->p == ')') { r->p++; return nd; }
            nd->item = xrealloc(nd->item, (nd->n + 1) * sizeof *nd->item);
            nd->item[nd->n++] = s_read_node(r);
        }
    }
    if (*r->p == ')') die(r->file, r->line, "unexpected ')'", NULL);
    const char *start = r->p;
    while (*r->p && !isspace((unsigned char)*r->p) && *r->p != '(' && *r->p != ')' && *r->p != ';') r->p++;
    size_t len = (size_t)(r->p - start);
    nd->atom = xrealloc(NULL, len + 1);
    memcpy(nd->atom, start, len);
    nd->atom[len] = '\0';
    return nd;
}

static void s_free_node(snode *nd) {
    if (!nd) return;
    free(nd->atom);
    for (size_t i = 0; i < nd->n; i++) s_free_node(nd->item[i]);
    free(nd->item);
    free(nd);
}

static bool s_is_list(const snode *nd, const char *head) {
    return !nd->atom && nd->n > 0 && nd->item[0]->atom && strcmp(nd->item[0]->atom, head) == 0;
}

static bool parse_int64(const char *a, int64_t *v) {
    const char *p = a + (*a == '-');
    if (!*p) return false;
    for (const char *q = p; *q; q++) if (!isdigit((unsigned char)*q)) return false;
    char *end = NULL;
    errno = 0;
    long long val = strtoll(a, &end, 10);
    if (*end != '\0' || errno == ERANGE) return false;
    *v = (int64_t)val;
    return true;
}

/* ── Program loader into tr_ctx ──────────────────────────────────────── */

#define LIST_SYMBOL ","
#define MAX_LOCALS 64

typedef struct { char *name[MAX_LOCALS]; uint32_t n; } local_tab;

enum { RCLS_FO = 0, RCLS_HO_APPLY = 1, RCLS_HO_TEXT = 2 };
enum {
    RCAT_NATIVE_BETA = 0, RCAT_NATIVE_OTHER = 1, RCAT_WH = 2, RCAT_ABS = 3,
    RCAT_CTX = 4, RCAT_TP = 5, RCAT_TM = 6, RCAT_NF = 7, RCAT_PF = 8,
    RCAT_DEP = 9, RCAT_ADM = 10, RCAT_COUNT = 11
};
static const char *const RCAT_NAMES[RCAT_COUNT] = {
    "native/Beta+TypeBeta", "native/CEK+compare", "wh (delta WHNF)",
    "abs+lift (@text)", "ctx (t/m/h/strip/pure)", "tp (plain+poly)",
    "tm (infer+check)", "nf (is-nf+noeta+occ)", "pf (pfc+pfi)",
    "dep (collect+Datalog)", "adm+notin+noreach"
};

typedef struct {
    char *name;
    int file_idx;
    bool takes_rows;
    uint8_t bclass;
    uint8_t cat;
} rule_meta;

typedef struct {
    tr_ctx *C;
    tc_rule *rules;
    rule_meta *meta;
    size_t nrules;
    size_t nrules_native;
    size_t nrules_kernel;
    tr_term *init_rows;
    size_t ninit_rows;
    bool store_set;
    uint32_t sym_apply;
    uint32_t sym_text;
    /* Frequently used constants */
    tr_term c_ap, c_cell, c_nil, c_fv, c_pf, c_empty;
    tr_term c_s_prop, c_s_base, c_s_arr, c_s_forall;
    tr_term c_s_prim, c_s_named, c_s_app, c_s_imp, c_s_lam, c_s_all;
    tr_term c_s_tapp, c_s_tlam, c_s_tall;
    tr_term c_s_hyp, c_s_known, c_s_tmap, c_s_pfap, c_s_tpap, c_s_plam, c_s_mlam, c_s_tplam;
    tr_term c_out, c_t, c_m, c_h;
    tr_term c_prim_type, c_term_type, c_entry, c_none, c_holds, c_s_defined;
    tr_term c_known_prop, c_known_auth, c_known_dep_ax, c_known_dep_hole;
    tr_term c_axiom, c_hole, c_thm;
    tr_term c_sel_param, c_sel_known, c_identity;
    tr_term c_adm_state, c_adm_param, c_adm_def, c_adm_realize, c_adm_axiom, c_adm_hole, c_adm_thm;
    tr_term c_admitted;
} BinderProg;

static tr_term mk_list(tr_ctx *C, const tr_term *items, uint32_t n) {
    return tr_app(C, tr_symbol(C, LIST_SYMBOL, n), items);
}
static tr_term mk2(tr_ctx *C, tr_term a, tr_term b) { tr_term v[2] = {a, b}; return mk_list(C, v, 2); }
static tr_term mk3(tr_ctx *C, tr_term a, tr_term b, tr_term c) { tr_term v[3] = {a, b, c}; return mk_list(C, v, 3); }
static tr_term mk4(tr_ctx *C, tr_term a, tr_term b, tr_term c, tr_term d) { tr_term v[4] = {a, b, c, d}; return mk_list(C, v, 4); }
static tr_term mk5(tr_ctx *C, tr_term a, tr_term b, tr_term c, tr_term d, tr_term e) { tr_term v[5] = {a, b, c, d, e}; return mk_list(C, v, 5); }
static tr_term mk6(tr_ctx *C, tr_term a, tr_term b, tr_term c, tr_term d, tr_term e, tr_term f) { tr_term v[6] = {a, b, c, d, e, f}; return mk_list(C, v, 6); }

static tr_term term_of_node(tr_ctx *C, const char *file, const char *binder, const snode *nd, local_tab *ls) {
    int64_t v;
    if (nd->atom) {
        if (nd->atom[0] == '$') {
            if (!ls) die(file, nd->line, "unknown in ground row", nd->atom);
            for (uint32_t i = 0; i < ls->n; i++)
                if (strcmp(ls->name[i], nd->atom) == 0) return tr_local(C, i);
            if (ls->n == MAX_LOCALS) die(file, nd->line, "too many locals", NULL);
            ls->name[ls->n] = nd->atom;
            return tr_local(C, ls->n++);
        }
        if (binder && nd->atom[0] == '^' && parse_int64(nd->atom + 1, &v) && v >= 0)
            return tr_bvar(C, (uint64_t)v);
        if (parse_int64(nd->atom, &v)) return tr_code(C, v);
        return tr_const(C, nd->atom);
    }
    if (nd->n == 0) return tr_const(C, "()");
    tr_term *arg = xrealloc(NULL, nd->n * sizeof *arg);
    for (size_t i = 0; i < nd->n; i++) arg[i] = term_of_node(C, file, binder, nd->item[i], ls);
    tr_term t;
    if (binder && s_is_list(nd, binder)) {
        if (nd->n != 2) die(file, nd->line, "binder takes 1 body", NULL);
        t = tr_lam(C, arg[1]);
    } else if (binder && s_is_list(nd, "@apply")) {
        if (nd->n < 2) die(file, nd->line, "@apply needs fn", NULL);
        t = tr_apply(C, arg[1], arg + 2, (uint32_t)(nd->n - 2));
    } else if (binder && s_is_list(nd, "@text")) {
        if (nd->n != 2) die(file, nd->line, "@text takes 1 unknown", NULL);
        t = tr_text(C, arg[1]);
    } else {
        t = tr_app(C, tr_symbol(C, LIST_SYMBOL, (uint32_t)nd->n), arg);
    }
    free(arg);
    if (t == TR_NONE) die(file, nd->line, "engine refused term", NULL);
    return t;
}

#define PUSH(arr, n, x) ((arr) = xrealloc((arr), ((n) + 1) * sizeof *(arr)), (arr)[(n)++] = (x))

static uint8_t term_binder_class(const tr_ctx *C, tr_term t, bool under_lam) {
    tr_kind k = tr_term_kind(C, t);
    if (k == TR_LOCAL) return under_lam ? RCLS_HO_TEXT : RCLS_FO;
    if (k == TR_BVAR) return under_lam ? RCLS_HO_APPLY : RCLS_HO_TEXT;
    if (k == TR_LAM) {
        uint8_t sub = term_binder_class(C, tr_term_arg(C, t, 0), true);
        return sub > RCLS_HO_APPLY ? sub : RCLS_HO_APPLY;
    }
    if (k == TR_APP) {
        const char *nm = tr_symbol_name(C, tr_term_symbol(C, t));
        if (strcmp(nm, "@text") == 0) return RCLS_HO_TEXT;
        uint8_t best = (strcmp(nm, "@apply") == 0) ? RCLS_HO_APPLY : RCLS_FO;
        uint32_t n = tr_term_arity(C, t);
        bool is_app = (strcmp(nm, "@apply") == 0);
        for (uint32_t i = 0; i < n; i++) {
            /* Head of (@apply $f ^0) under lam is a normal Miller pattern local, not a bare-under-lam text lift. */
            bool child_ul = (is_app && i == 0) ? false : under_lam;
            uint8_t sub = term_binder_class(C, tr_term_arg(C, t, i), child_ul);
            if (sub > best) best = sub;
        }
        return best;
    }
    return RCLS_FO;
}

static uint8_t classify_rule_cat(const char *name, int file_idx) {
    if (file_idx == 0) {
        if (strcmp(name, "Beta") == 0 || strcmp(name, "TypeBeta") == 0) return RCAT_NATIVE_BETA;
        return RCAT_NATIVE_OTHER;
    }
    if (strncmp(name, "wh/", 3) == 0) return RCAT_WH;
    if (strncmp(name, "lift/", 5) == 0 || strncmp(name, "abs/", 4) == 0) return RCAT_ABS;
    if (strncmp(name, "tctx/", 5) == 0 || strncmp(name, "mctx/", 5) == 0 ||
        strncmp(name, "hctx/", 5) == 0 || strncmp(name, "stripm/", 7) == 0 ||
        strncmp(name, "puret/", 6) == 0) return RCAT_CTX;
    if (strncmp(name, "tpp/", 4) == 0 || strncmp(name, "tpoly/", 6) == 0) return RCAT_TP;
    if (strncmp(name, "infer/", 6) == 0 || strncmp(name, "tmcheck/", 8) == 0 ||
        strncmp(name, "isprop/", 7) == 0) return RCAT_TM;
    if (strncmp(name, "nf/", 3) == 0 || strncmp(name, "noeta-", 6) == 0 ||
        strncmp(name, "occ/", 4) == 0) return RCAT_NF;
    if (strncmp(name, "pfc/", 4) == 0 || strncmp(name, "pfi/", 4) == 0) return RCAT_PF;
    if (strncmp(name, "dep/", 4) == 0) return RCAT_DEP;
    return RCAT_ADM;
}

static void prog_add_rule(BinderProg *P, const char *file, int file_idx, const char *binder, const snode *nd) {
    if (nd->n < 2 || !nd->item[1]->atom) die(file, nd->line, "rule needs name", NULL);
    local_tab ls = {0};
    tc_pat *takes = NULL, *reads = NULL;
    tc_make_pat *makes = NULL;
    tr_eq *tells = NULL;
    tr_guard *guards = NULL;
    size_t ntakes = 0, nreads = 0, nmakes = 0, ntells = 0, nguards = 0;
    for (size_t i = 2; i < nd->n; i++) {
        const snode *cl = nd->item[i];
        if (cl->atom || cl->n == 0 || !cl->item[0]->atom) die(file, cl->line, "bad clause", NULL);
        const char *kw = cl->item[0]->atom;
        for (size_t j = 1; j < cl->n; j++) {
            const snode *x = cl->item[j];
            if (strcmp(kw, "take") == 0) PUSH(takes, ntakes, ((tc_pat){0, term_of_node(P->C, file, binder, x, &ls)}));
            else if (strcmp(kw, "read") == 0) PUSH(reads, nreads, ((tc_pat){0, term_of_node(P->C, file, binder, x, &ls)}));
            else if (strcmp(kw, "make") == 0) PUSH(makes, nmakes, ((tc_make_pat){0, term_of_node(P->C, file, binder, x, &ls), 0}));
            else if (strcmp(kw, "absent") == 0)
                PUSH(guards, nguards, ((tr_guard){.kind = TR_G_NONE, .a = term_of_node(P->C, file, binder, x, &ls)}));
            else if (strcmp(kw, "tell") == 0 || strcmp(kw, "check") == 0) {
                if (x->atom || x->n != 3 || !x->item[0]->atom) die(file, x->line, "expected (REL A B)", NULL);
                const char *rel = x->item[0]->atom;
                tr_term a = term_of_node(P->C, file, binder, x->item[1], &ls);
                tr_term b = term_of_node(P->C, file, binder, x->item[2], &ls);
                if (strcmp(kw, "tell") == 0) {
                    if (strcmp(rel, "=") != 0) die(file, x->line, "tell only supports =", rel);
                    PUSH(tells, ntells, ((tr_eq){a, b}));
                } else {
                    tr_guard_kind k = strcmp(rel, "=") == 0 ? TR_G_EQUAL : strcmp(rel, "/=") == 0 ? TR_G_DIFFERENT
                                    : strcmp(rel, "<") == 0 ? TR_G_LESS : strcmp(rel, "<=") == 0 ? TR_G_LE : (tr_guard_kind)-1;
                    if ((int)k < 0) die(file, x->line, "unsupported check", rel);
                    PUSH(guards, nguards, ((tr_guard){.kind = k, .a = a, .b = b}));
                }
            } else die(file, cl->line, "unsupported clause", kw);
        }
    }
    char *rname = xrealloc(NULL, strlen(nd->item[1]->atom) + 1);
    strcpy(rname, nd->item[1]->atom);
    for (size_t i = 0; i < P->nrules; i++)
        if (strcmp(P->meta[i].name, rname) == 0) die(file, nd->line, "duplicate rule name", rname);
    tc_rule r = {
        .name = rname, .locals = ls.n,
        .takes = takes, .ntakes = ntakes,
        .reads = reads, .nreads = nreads,
        .makes = makes, .nmakes = nmakes,
        .tells = tells, .ntells = ntells,
        .guards = guards,
        .guard_exts = calloc(nguards ? nguards : 1, sizeof(tr_guard_ext)),
        .nguards = nguards
    };
    uint8_t bcls = RCLS_FO;
    for (size_t i = 0; i < ntakes; i++) { uint8_t c = term_binder_class(P->C, takes[i].pattern, false); if (c > bcls) bcls = c; }
    for (size_t i = 0; i < nreads; i++) { uint8_t c = term_binder_class(P->C, reads[i].pattern, false); if (c > bcls) bcls = c; }
    for (size_t i = 0; i < nmakes; i++) { uint8_t c = term_binder_class(P->C, makes[i].label, false); if (c > bcls) bcls = c; }
    for (size_t i = 0; i < nguards; i++) {
        uint8_t c = term_binder_class(P->C, guards[i].a, false); if (c > bcls) bcls = c;
        if (guards[i].b) { c = term_binder_class(P->C, guards[i].b, false); if (c > bcls) bcls = c; }
    }
    P->rules = xrealloc(P->rules, (P->nrules + 1) * sizeof *P->rules);
    P->meta = xrealloc(P->meta, (P->nrules + 1) * sizeof *P->meta);
    P->rules[P->nrules] = r;
    P->meta[P->nrules] = (rule_meta){rname, file_idx, ntakes > 0, bcls, classify_rule_cat(rname, file_idx)};
    P->nrules++;
    if (file_idx == 0) P->nrules_native++;
    else P->nrules_kernel++;
}

static void prog_load_file(BinderProg *P, const char *path, int file_idx) {
    FILE *f = fopen(path, "rb");
    if (!f) die(path, 0, "cannot open", NULL);
    size_t cap = 1u << 16, len = 0;
    char *text = xrealloc(NULL, cap);
    for (size_t got; (got = fread(text + len, 1, cap - len - 1, f)) > 0;) {
        len += got;
        if (len + 1 >= cap) text = xrealloc(text, cap *= 2);
    }
    fclose(f);
    text[len] = '\0';
    sreader r = {path, text, 1};
    char *binder = NULL;
    for (;;) {
        s_skip(&r);
        if (!*r.p) break;
        snode *nd = s_read_node(&r);
        if (s_is_list(nd, "rule")) prog_add_rule(P, path, file_idx, binder, nd);
        else if (s_is_list(nd, "native-binder") && nd->n == 2 && nd->item[1]->atom) {
            free(binder);
            binder = xrealloc(NULL, strlen(nd->item[1]->atom) + 1);
            strcpy(binder, nd->item[1]->atom);
        } else if (s_is_list(nd, "store") && nd->n == 2 && nd->item[1]->atom) {
            if (strcmp(nd->item[1]->atom, "set") != 0) die(path, nd->line, "requires (store set)", NULL);
            P->store_set = true;
        } else if (s_is_list(nd, "step") || s_is_list(nd, "observe")) {
            /* ignored */
        } else {
            tr_term row = term_of_node(P->C, path, binder, nd, NULL);
            PUSH(P->init_rows, P->ninit_rows, row);
        }
        s_free_node(nd);
    }
    free(binder);
    free(text);
}

static void prog_init(BinderProg *P, const char *native_path, const char *kernel_path) {
    memset(P, 0, sizeof *P);
    P->C = tr_ctx_new();
    prog_load_file(P, native_path, 0);
    prog_load_file(P, kernel_path, 1);
    if (!P->store_set) die(native_path, 0, "missing (store set)", NULL);
    tr_ctx *C = P->C;
    P->sym_apply = tr_symbol(C, "@apply", 2);
    P->sym_text = tr_symbol(C, "@text", 1);
#define KC(f, s) P->f = tr_const(C, s)
    KC(c_ap, "ap"); KC(c_cell, "cell"); KC(c_nil, "nil"); KC(c_fv, "fv"); KC(c_pf, "pf"); KC(c_empty, "empty");
    KC(c_s_prop, "\"Prop\""); KC(c_s_base, "\"Base\""); KC(c_s_arr, "\"Arr\""); KC(c_s_forall, "\"Forall\"");
    KC(c_s_prim, "\"Prim\""); KC(c_s_named, "\"Named\""); KC(c_s_app, "\"App\""); KC(c_s_imp, "\"Imp\"");
    KC(c_s_lam, "\"Lam\""); KC(c_s_all, "\"All\""); KC(c_s_tapp, "\"TypeApp\""); KC(c_s_tlam, "\"TypeLam\"");
    KC(c_s_tall, "\"TypeAll\"");
    KC(c_s_hyp, "\"Hyp\""); KC(c_s_known, "\"Known\""); KC(c_s_tmap, "\"TermApp\""); KC(c_s_pfap, "\"ProofApp\"");
    KC(c_s_tpap, "\"TypeApp\""); KC(c_s_plam, "\"ProofLam\""); KC(c_s_mlam, "\"TermLam\""); KC(c_s_tplam, "\"TypeLam\"");
    KC(c_out, "out"); KC(c_t, "t"); KC(c_m, "m"); KC(c_h, "h");
    KC(c_prim_type, "prim-type"); KC(c_term_type, "term-type"); KC(c_entry, "entry"); KC(c_none, "none");
    KC(c_holds, "holds"); KC(c_s_defined, "\"defined\"");
    KC(c_known_prop, "known-prop"); KC(c_known_auth, "known-auth");
    KC(c_known_dep_ax, "known-dep-ax"); KC(c_known_dep_hole, "known-dep-hole");
    KC(c_axiom, "axiom"); KC(c_hole, "hole"); KC(c_thm, "thm");
    KC(c_sel_param, "sel-param"); KC(c_sel_known, "sel-known"); KC(c_identity, "identity");
    KC(c_adm_state, "adm-state"); KC(c_adm_param, "adm-param"); KC(c_adm_def, "adm-def");
    KC(c_adm_realize, "adm-realize"); KC(c_adm_axiom, "adm-axiom"); KC(c_adm_hole, "adm-hole");
    KC(c_adm_thm, "adm-thm"); KC(c_admitted, "admitted");
#undef KC
}

/* ── Unified-binder encoder (bit-for-bit pilot.py for Tp/Tm, + Pf) ──── */

enum { CTX_T = 1, CTX_M = 2, CTX_H = 3 };

typedef struct {
    uint8_t kinds[1024];
    uint32_t depth;
} BindStack;

static tr_term enc_cells0(const BinderProg *P) { return P->c_nil; }
static tr_term enc_cells1(const BinderProg *P, tr_term a) { return mk3(P->C, P->c_cell, a, P->c_nil); }
static tr_term enc_cells2(const BinderProg *P, tr_term a, tr_term b) {
    return mk3(P->C, P->c_cell, a, mk3(P->C, P->c_cell, b, P->c_nil));
}
static tr_term enc_ap0(const BinderProg *P, tr_term ctor) { return mk3(P->C, P->c_ap, ctor, enc_cells0(P)); }
static tr_term enc_ap1(const BinderProg *P, tr_term ctor, tr_term a) { return mk3(P->C, P->c_ap, ctor, enc_cells1(P, a)); }
static tr_term enc_ap2(const BinderProg *P, tr_term ctor, tr_term a, tr_term b) { return mk3(P->C, P->c_ap, ctor, enc_cells2(P, a, b)); }

static tr_term enc_fv_i(const BinderProg *P, uint32_t i) {
    char buf[32];
    snprintf(buf, sizeof buf, "i%" PRIu32, i);
    return mk2(P->C, P->c_fv, tr_const(P->C, buf));
}

static tr_term enc_fv_c(const BinderProg *P, uint32_t id) {
    char buf[32];
    snprintf(buf, sizeof buf, "c%" PRIu32, id);
    return mk2(P->C, P->c_fv, tr_const(P->C, buf));
}

static tr_term enc_place(const BinderProg *P, const BindStack *st, uint8_t kind, uint32_t k) {
    uint32_t found = 0;
    for (uint32_t pos = 0; pos < st->depth; pos++) {
        if (st->kinds[st->depth - 1u - pos] == kind) {
            if (found == k) return tr_bvar(P->C, (uint64_t)pos);
            found++;
        }
    }
    tr_term ks = (kind == CTX_T) ? P->c_t : (kind == CTX_M) ? P->c_m : P->c_h;
    return mk2(P->C, P->c_fv, mk3(P->C, P->c_out, ks, tr_code(P->C, (int64_t)(k - found))));
}

static tr_term enc_tp(const BinderProg *P, BindStack *st, const MgTp *a) {
    switch (a->tag) {
    case MG_TP_VAR:  return enc_place(P, st, CTX_T, a->n);
    case MG_TP_PROP: return enc_ap0(P, P->c_s_prop);
    case MG_TP_BASE: return enc_ap1(P, P->c_s_base, enc_fv_i(P, a->n));
    case MG_TP_ARR:  return enc_ap2(P, P->c_s_arr, enc_tp(P, st, a->a), enc_tp(P, st, a->b));
    case MG_TP_ALL: {
        st->kinds[st->depth++] = CTX_T;
        tr_term body = enc_tp(P, st, a->a);
        st->depth--;
        return enc_ap1(P, P->c_s_forall, tr_lam(P->C, body));
    }
    default: return TR_NONE;
    }
}

static tr_term enc_tm(const BinderProg *P, BindStack *st, const MgTm *m) {
    switch (m->tag) {
    case MG_TM_DB:   return enc_place(P, st, CTX_M, m->n);
    case MG_TM_PRIM: return enc_ap1(P, P->c_s_prim, enc_fv_i(P, m->n));
    case MG_TM_NAME: return enc_ap1(P, P->c_s_named, enc_fv_c(P, m->n));
    case MG_TM_AP:   return enc_ap2(P, P->c_s_app, enc_tm(P, st, m->f), enc_tm(P, st, m->x));
    case MG_TM_IMP:  return enc_ap2(P, P->c_s_imp, enc_tm(P, st, m->f), enc_tm(P, st, m->x));
    case MG_TM_LAM: {
        tr_term tp = enc_tp(P, st, m->tp);
        st->kinds[st->depth++] = CTX_M;
        tr_term body = enc_tm(P, st, m->f);
        st->depth--;
        return enc_ap2(P, P->c_s_lam, tp, tr_lam(P->C, body));
    }
    case MG_TM_ALL: {
        tr_term tp = enc_tp(P, st, m->tp);
        st->kinds[st->depth++] = CTX_M;
        tr_term body = enc_tm(P, st, m->f);
        st->depth--;
        return enc_ap2(P, P->c_s_all, tp, tr_lam(P->C, body));
    }
    case MG_TM_TAP:  return enc_ap2(P, P->c_s_tapp, enc_tm(P, st, m->f), enc_tp(P, st, m->tp));
    case MG_TM_TLAM: {
        st->kinds[st->depth++] = CTX_T;
        tr_term body = enc_tm(P, st, m->f);
        st->depth--;
        return enc_ap1(P, P->c_s_tlam, tr_lam(P->C, body));
    }
    case MG_TM_TALL: {
        st->kinds[st->depth++] = CTX_T;
        tr_term body = enc_tm(P, st, m->f);
        st->depth--;
        return enc_ap1(P, P->c_s_tall, tr_lam(P->C, body));
    }
    default: return TR_NONE;
    }
}

static tr_term enc_pf(const BinderProg *P, BindStack *st, const MgPf *pf) {
    switch (pf->tag) {
    case MG_PF_HYP:   return mk3(P->C, P->c_pf, P->c_s_hyp, enc_place(P, st, CTX_H, pf->n));
    case MG_PF_KNOWN: return mk3(P->C, P->c_pf, P->c_s_known, enc_fv_c(P, pf->n));
    case MG_PF_TMAP:  return mk4(P->C, P->c_pf, P->c_s_tmap, enc_pf(P, st, pf->p), enc_tm(P, st, pf->t));
    case MG_PF_PFAP:  return mk4(P->C, P->c_pf, P->c_s_pfap, enc_pf(P, st, pf->p), enc_pf(P, st, pf->q));
    case MG_PF_TPAP:  return mk4(P->C, P->c_pf, P->c_s_tpap, enc_pf(P, st, pf->p), enc_tp(P, st, pf->tp));
    case MG_PF_PLAM: {
        tr_term prop = enc_tm(P, st, pf->t);
        st->kinds[st->depth++] = CTX_H;
        tr_term body = enc_pf(P, st, pf->p);
        st->depth--;
        return mk4(P->C, P->c_pf, P->c_s_plam, prop, tr_lam(P->C, body));
    }
    case MG_PF_TLAM: {
        tr_term tp = enc_tp(P, st, pf->tp);
        st->kinds[st->depth++] = CTX_M;
        tr_term body = enc_pf(P, st, pf->p);
        st->depth--;
        return mk4(P->C, P->c_pf, P->c_s_mlam, tp, tr_lam(P->C, body));
    }
    case MG_PF_TPLAM: {
        st->kinds[st->depth++] = CTX_T;
        tr_term body = enc_pf(P, st, pf->p);
        st->depth--;
        return mk3(P->C, P->c_pf, P->c_s_tplam, tr_lam(P->C, body));
    }
    default: return TR_NONE;
    }
}

/* ── Semi-naive hash-indexed driver over tcalc/reference tr_fire_ext ─── */

typedef struct {
    tr_term head;
    uint32_t arity;
} BucketKey;

typedef struct {
    tr_occ occ;
    tr_term label;
} OccRow;

typedef struct {
    uint64_t key;       /* 0 = empty */
    uint32_t *indices;  /* indices into Bucket.rows */
    uint32_t count, cap;
} IdxSlot;

typedef struct {
    IdxSlot *slots;
    size_t cap;         /* power of two */
    size_t used;
} HashIdx;

typedef struct {
    BucketKey key;
    OccRow *rows;
    uint32_t nrows, rcap;
    uint32_t nalive;
    HashIdx by_arg1;    /* key = (arg1 + 1) */
    HashIdx by_arg12;   /* key = mix(arg1, arg2) */
    HashIdx by_arg2;    /* key = (arg2 + 1) */
} Bucket;

typedef struct {
    size_t rule_idx;
    size_t leg_idx;     /* 0..ntakes-1 are takes, ntakes..ntakes+nreads-1 are reads */
} RuleLegRef;

typedef struct {
    RuleLegRef *items;
    size_t count, cap;
} LegRefList;

typedef struct {
    int bucket;
    tr_term pattern;
    tr_term pat_arg1;   /* TR_NONE if arity < 2 */
    tr_term pat_arg2;   /* TR_NONE if arity < 3 */
    bool arg1_is_local; uint32_t arg1_local;
    bool arg1_is_ground;
    bool arg2_is_local; uint32_t arg2_local;
    bool arg2_is_ground;
} CompiledLeg;

typedef struct {
    CompiledLeg *legs;
    size_t nlegs;
} CompiledRule;

typedef struct {
    const BinderProg *P;
    Bucket *buckets;
    size_t nbuckets, bcap;
    LegRefList *wake;   /* parallel to buckets */
    CompiledRule *crules;
} ProgIndex;

static inline uint64_t mix64(uint64_t x) {
    x ^= x >> 33; x *= UINT64_C(0xff51afd7ed558ccd);
    x ^= x >> 33; x *= UINT64_C(0xc4ceb9fe1a85ec53);
    return x ^ (x >> 33);
}

static inline uint64_t key_pair(tr_term a, tr_term b) {
    uint64_t k = mix64(((uint64_t)a << 32) | (uint64_t)b);
    return k ? k : 1u;
}

static void hidx_free(HashIdx *h) {
    for (size_t i = 0; i < h->cap; i++) free(h->slots[i].indices);
    free(h->slots);
    memset(h, 0, sizeof *h);
}

static void hidx_grow(HashIdx *h) {
    size_t ncap = h->cap ? h->cap * 2 : 16;
    IdxSlot *ns = calloc(ncap, sizeof *ns);
    if (!ns) { fprintf(stderr, "out of memory\n"); exit(2); }
    for (size_t i = 0; i < h->cap; i++) {
        if (!h->slots[i].key) continue;
        size_t pos = (size_t)mix64(h->slots[i].key) & (ncap - 1);
        while (ns[pos].key) pos = (pos + 1) & (ncap - 1);
        ns[pos] = h->slots[i];
    }
    free(h->slots);
    h->slots = ns;
    h->cap = ncap;
}

static void hidx_add(HashIdx *h, uint64_t key, uint32_t row_idx) {
    if ((h->used + 1) * 2 >= h->cap) hidx_grow(h);
    size_t pos = (size_t)mix64(key) & (h->cap - 1);
    while (h->slots[pos].key && h->slots[pos].key != key) pos = (pos + 1) & (h->cap - 1);
    if (!h->slots[pos].key) { h->slots[pos].key = key; h->used++; }
    IdxSlot *sl = &h->slots[pos];
    if (sl->count == sl->cap) {
        sl->cap = sl->cap ? sl->cap * 2 : 4;
        sl->indices = xrealloc(sl->indices, sl->cap * sizeof *sl->indices);
    }
    sl->indices[sl->count++] = row_idx;
}

static const IdxSlot *hidx_get(const HashIdx *h, uint64_t key) {
    if (!h->cap) return NULL;
    size_t pos = (size_t)mix64(key) & (h->cap - 1);
    while (h->slots[pos].key) {
        if (h->slots[pos].key == key) return &h->slots[pos];
        pos = (pos + 1) & (h->cap - 1);
    }
    return NULL;
}

static bool term_is_ground(const tr_ctx *C, tr_term t) {
    switch (tr_term_kind(C, t)) {
    case TR_LOCAL: case TR_VAR: case TR_FRESH: return false;
    case TR_LAM: return term_is_ground(C, tr_term_arg(C, t, 0));
    case TR_APP: {
        uint32_t n = tr_term_arity(C, t);
        for (uint32_t i = 0; i < n; i++)
            if (!term_is_ground(C, tr_term_arg(C, t, i))) return false;
        return true;
    }
    default: return true;
    }
}

static int prog_index_bucket(ProgIndex *I, tr_term head, uint32_t arity, bool create) {
    for (size_t i = 0; i < I->nbuckets; i++)
        if (I->buckets[i].key.head == head && I->buckets[i].key.arity == arity) return (int)i;
    if (!create) return -1;
    if (I->nbuckets == I->bcap) {
        I->bcap = I->bcap ? I->bcap * 2 : 64;
        I->buckets = xrealloc(I->buckets, I->bcap * sizeof *I->buckets);
        I->wake = xrealloc(I->wake, I->bcap * sizeof *I->wake);
    }
    int idx = (int)I->nbuckets++;
    memset(&I->buckets[idx], 0, sizeof I->buckets[idx]);
    I->buckets[idx].key = (BucketKey){head, arity};
    memset(&I->wake[idx], 0, sizeof I->wake[idx]);
    return idx;
}

static bool row_head_arity(const tr_ctx *C, tr_term t, tr_term *head, uint32_t *arity) {
    if (tr_term_kind(C, t) != TR_APP) return false;
    uint32_t n = tr_term_arity(C, t);
    if (n == 0) { *head = t; *arity = 0; return true; }
    tr_term h = tr_term_arg(C, t, 0);
    if (tr_term_kind(C, h) != TR_APP || tr_term_arity(C, h) != 0) return false;
    *head = h;
    *arity = n;
    return true;
}

static void prog_index_build(ProgIndex *I, const BinderProg *P) {
    memset(I, 0, sizeof *I);
    I->P = P;
    I->crules = calloc(P->nrules, sizeof *I->crules);
    for (size_t ri = 0; ri < P->nrules; ri++) {
        const tc_rule *r = &P->rules[ri];
        size_t nlegs = r->ntakes + r->nreads;
        I->crules[ri].nlegs = nlegs;
        I->crules[ri].legs = calloc(nlegs ? nlegs : 1, sizeof(CompiledLeg));
        for (size_t li = 0; li < nlegs; li++) {
            tr_term pat = (li < r->ntakes) ? r->takes[li].pattern : r->reads[li - r->ntakes].pattern;
            tr_term head = TR_NONE;
            uint32_t arity = 0;
            if (!row_head_arity(P->C, pat, &head, &arity))
                die("prog_index", 0, "rule leg has non-constant head", P->meta[ri].name);
            int b = prog_index_bucket(I, head, arity, true);
            CompiledLeg *cl = &I->crules[ri].legs[li];
            cl->bucket = b;
            cl->pattern = pat;
            if (arity >= 2) {
                cl->pat_arg1 = tr_term_arg(P->C, pat, 1);
                if (tr_term_kind(P->C, cl->pat_arg1) == TR_LOCAL) {
                    cl->arg1_is_local = true;
                    cl->arg1_local = tr_term_index(P->C, cl->pat_arg1);
                } else if (term_is_ground(P->C, cl->pat_arg1)) {
                    cl->arg1_is_ground = true;
                }
            }
            if (arity >= 3) {
                cl->pat_arg2 = tr_term_arg(P->C, pat, 2);
                if (tr_term_kind(P->C, cl->pat_arg2) == TR_LOCAL) {
                    cl->arg2_is_local = true;
                    cl->arg2_local = tr_term_index(P->C, cl->pat_arg2);
                } else if (term_is_ground(P->C, cl->pat_arg2)) {
                    cl->arg2_is_ground = true;
                }
            }
            LegRefList *wl = &I->wake[b];
            if (wl->count == wl->cap) {
                wl->cap = wl->cap ? wl->cap * 2 : 8;
                wl->items = xrealloc(wl->items, wl->cap * sizeof *wl->items);
            }
            wl->items[wl->count++] = (RuleLegRef){ri, li};
        }
    }
}

static void prog_index_reset_store(ProgIndex *I) {
    for (size_t i = 0; i < I->nbuckets; i++) {
        Bucket *b = &I->buckets[i];
        b->nrows = 0;
        b->nalive = 0;
        hidx_free(&b->by_arg1);
        hidx_free(&b->by_arg12);
        hidx_free(&b->by_arg2);
    }
}

/* Conservative ground-term pre-matcher: NEVER drops a match that tr_fire_ext would admit. */
static bool is_special_ho(const tr_ctx *C, tr_term t) {
    if (tr_term_kind(C, t) != TR_APP) return false;
    const char *nm = tr_symbol_name(C, tr_term_symbol(C, t));
    return strcmp(nm, "@apply") == 0 || strcmp(nm, "@text") == 0;
}

static bool pre_match(const tr_ctx *C, tr_term pat, tr_term lbl,
                      tr_term *bound, uint8_t *has_bound) {
    tr_kind pk = tr_term_kind(C, pat);
    if (pk == TR_LOCAL) {
        uint32_t idx = tr_term_index(C, pat);
        if (has_bound[idx]) return bound[idx] == lbl;
        has_bound[idx] = 1;
        bound[idx] = lbl;
        return true;
    }
    if (pk == TR_LAM) return tr_term_kind(C, lbl) == TR_LAM;
    if (pk == TR_APP) {
        if (is_special_ho(C, pat)) return true;
        if (tr_term_kind(C, lbl) != TR_APP) return false;
        if (tr_term_symbol(C, pat) != tr_term_symbol(C, lbl)) return false;
        uint32_t n = tr_term_arity(C, pat);
        if (n != tr_term_arity(C, lbl)) return false;
        for (uint32_t i = 0; i < n; i++)
            if (!pre_match(C, tr_term_arg(C, pat, i), tr_term_arg(C, lbl, i), bound, has_bound))
                return false;
        return true;
    }
    return pat == lbl;
}

typedef struct {
    /* Additive phase nanoseconds (sum ~= wall_ns) */
    uint64_t ns_setup;
    uint64_t ns_dispatch;
    uint64_t ns_join_plan;
    uint64_t ns_join_pm;
    uint64_t ns_fire_new[3];
    uint64_t ns_fire_noop;
    uint64_t ns_fire_refused;
    uint64_t ns_dup_drop;
    uint64_t ns_index_add;
    /* Exact work counters */
    uint64_t wake_total, wake_pm_ok, wake_pm_fail;
    uint64_t join_calls, inst_calls, hidx_probes, hidx_empty, scan_fallbacks;
    uint64_t join_cands, join_dead_skips, join_pm_ok, join_pm_fail;
    uint64_t fire_new_cnt[3], fire_noop_cnt, fire_refused_cnt;
    uint64_t dup_drops, rows_added;
    /* Per-rule accumulators (allocated of length nrules) */
    size_t nrules;
    uint64_t *r_fired;
    uint64_t *r_tried;
    uint64_t *r_refused;
    uint64_t *r_noop;
    uint64_t *r_join_cands;
    uint64_t *r_fire_ns;
} ProfAcc;

static void prof_init(ProfAcc *p, size_t nrules) {
    memset(p, 0, sizeof *p);
    p->nrules = nrules;
    p->r_fired = calloc(nrules, sizeof(uint64_t));
    p->r_tried = calloc(nrules, sizeof(uint64_t));
    p->r_refused = calloc(nrules, sizeof(uint64_t));
    p->r_noop = calloc(nrules, sizeof(uint64_t));
    p->r_join_cands = calloc(nrules, sizeof(uint64_t));
    p->r_fire_ns = calloc(nrules, sizeof(uint64_t));
}

static void prof_free(ProfAcc *p) {
    free(p->r_fired); free(p->r_tried); free(p->r_refused);
    free(p->r_noop); free(p->r_join_cands); free(p->r_fire_ns);
    memset(p, 0, sizeof *p);
}

typedef struct {
    uint64_t firings;
    uint64_t firings_native;
    uint64_t firings_kernel;
    uint64_t tried_fires;
    uint64_t noop_fires;
    uint64_t by_route[8];
    uint64_t *rule_fired;
    size_t input_rows;
    size_t final_rows;
    double fire_ms;
    double wall_ms;
    bool finished;
} RunStats;

typedef struct {
    const BinderProg *P;
    ProgIndex *I;
    tr_state *S;
    tr_backend backend;
    uint8_t *present;
    size_t present_cap;
    uint8_t *occ_alive;
    size_t occ_cap;
    OccRow *queue;
    size_t qhead, qtail, qcap;
    uint64_t limit;
    RunStats *st;
    ProfAcc *prof;      /* NULL when uninstrumented */
} SemiCtx;

static void sc_mark_present(SemiCtx *sc, tr_term l, uint8_t val) {
    if (l >= sc->present_cap) {
        size_t ncap = (size_t)l * 2 + 64;
        sc->present = xrealloc(sc->present, ncap);
        memset(sc->present + sc->present_cap, 0, ncap - sc->present_cap);
        sc->present_cap = ncap;
    }
    sc->present[l] = val;
}

static bool sc_is_present(const SemiCtx *sc, tr_term l) {
    return l < sc->present_cap && sc->present[l];
}

static void sc_mark_occ(SemiCtx *sc, tr_occ o, uint8_t val) {
    if (o >= sc->occ_cap) {
        size_t ncap = (size_t)o * 2 + 64;
        sc->occ_alive = xrealloc(sc->occ_alive, ncap);
        memset(sc->occ_alive + sc->occ_cap, 0, ncap - sc->occ_cap);
        sc->occ_cap = ncap;
    }
    sc->occ_alive[o] = val;
}

static bool sc_is_occ_alive(const SemiCtx *sc, tr_occ o) {
    return o < sc->occ_cap && sc->occ_alive[o];
}

static void sc_drop_dup(tr_state *S, tr_occ id, tr_term label) {
    tr_use u = {label, id};
    tr_firing f = {.takes = &u, .ntakes = 1};
    if (tr_fire(S, &f, NULL) != TR_ADMITTED) die("sc_drop_dup", 0, "failed to drop dup", NULL);
}

static void sc_add_row(SemiCtx *sc, tr_occ occ, tr_term label) {
    sc_mark_present(sc, label, 1);
    sc_mark_occ(sc, occ, 1);
    tr_term head = TR_NONE;
    uint32_t arity = 0;
    if (row_head_arity(sc->P->C, label, &head, &arity)) {
        int bi = prog_index_bucket(sc->I, head, arity, false);
        if (bi >= 0) {
            Bucket *b = &sc->I->buckets[bi];
            if (b->nrows == b->rcap) {
                b->rcap = b->rcap ? b->rcap * 2 : 16;
                b->rows = xrealloc(b->rows, b->rcap * sizeof *b->rows);
            }
            uint32_t ridx = b->nrows++;
            b->nalive++;
            b->rows[ridx] = (OccRow){occ, label};
            if (arity >= 2) {
                tr_term a1 = tr_term_arg(sc->P->C, label, 1);
                hidx_add(&b->by_arg1, (uint64_t)a1 + 1u, ridx);
                if (arity >= 3) {
                    tr_term a2 = tr_term_arg(sc->P->C, label, 2);
                    hidx_add(&b->by_arg12, key_pair(a1, a2), ridx);
                    hidx_add(&b->by_arg2, (uint64_t)a2 + 1u, ridx);
                }
            }
        }
    }
    if (sc->qtail == sc->qcap) {
        sc->qcap = sc->qcap ? sc->qcap * 2 : 256;
        sc->queue = xrealloc(sc->queue, sc->qcap * sizeof *sc->queue);
    }
    sc->queue[sc->qtail++] = (OccRow){occ, label};
}

static void sc_try_fire(SemiCtx *sc, size_t ri, const tr_occ *chosen_occs, const tr_term *chosen_lbls) {
    const tc_rule *r = &sc->P->rules[ri];
    size_t nlegs = r->ntakes + r->nreads;
    /* Verify all chosen occurrences are still alive (an earlier firing in this recursion could have taken one). */
    for (size_t i = 0; i < nlegs; i++)
        if (!sc_is_occ_alive(sc, chosen_occs[i])) return;
    tr_use uses_buf[16];
    tr_make mk_buf[16];
    tr_occ made_buf[16];
    tr_use *uses = nlegs <= 16 ? uses_buf : xrealloc(NULL, nlegs * sizeof *uses);
    tr_make *mk = r->nmakes <= 16 ? mk_buf : xrealloc(NULL, (r->nmakes ? r->nmakes : 1) * sizeof *mk);
    tr_occ *made = r->nmakes <= 16 ? made_buf : xrealloc(NULL, (r->nmakes ? r->nmakes : 1) * sizeof *made);
    for (size_t k = 0; k < r->ntakes; k++) uses[k] = (tr_use){r->takes[k].pattern, chosen_occs[k]};
    for (size_t k = 0; k < r->nreads; k++) uses[r->ntakes + k] = (tr_use){r->reads[k].pattern, chosen_occs[r->ntakes + k]};
    for (size_t k = 0; k < r->nmakes; k++) mk[k] = (tr_make){r->makes[k].label, 0, 0};
    tr_firing f = {
        .locals = r->locals, .takes = uses, .ntakes = r->ntakes,
        .reads = uses + r->ntakes, .nreads = r->nreads,
        .makes = mk, .nmakes = r->nmakes,
        .tells = r->tells, .ntells = r->ntells,
        .guards = r->guards, .nguards = r->nguards
    };
    tr_firing_ext ext = {.guards = r->guard_exts};
    tr_result res = {.made = made};
    sc->st->tried_fires++;
    uint64_t f0 = now_ns();
    tr_verdict v = tr_fire_ext(sc->S, &f, &ext, &res);
    uint64_t f1 = now_ns();
    uint64_t df = f1 - f0;
    sc->st->fire_ms += (double)df / 1e6;
    ProfAcc *pr = sc->prof;
    if (pr) {
        pr->r_tried[ri]++;
        pr->r_fire_ns[ri] += df;
    }
    if (v == TR_ADMITTED) {
        sc->st->by_route[res.decision_route < 8 ? res.decision_route : 0]++;
        bool changed = r->ntakes > 0;
        for (size_t k = 0; k < r->ntakes; k++) {
            sc_mark_occ(sc, chosen_occs[k], 0);
            sc_mark_present(sc, chosen_lbls[k], 0);
            int bi = sc->I->crules[ri].legs[k].bucket;
            if (bi >= 0 && sc->I->buckets[bi].nalive > 0) sc->I->buckets[bi].nalive--;
        }
        for (size_t k = 0; k < r->nmakes; k++) {
            tr_term l;
            if (!tr_present(sc->S, made[k], &l)) continue;
            if (sc_is_present(sc, l)) {
                if (pr) {
                    uint64_t d0 = now_ns();
                    sc_drop_dup(sc->S, made[k], l);
                    pr->ns_dup_drop += now_ns() - d0;
                    pr->dup_drops++;
                } else {
                    sc_drop_dup(sc->S, made[k], l);
                }
            } else {
                changed = true;
                if (pr) {
                    uint64_t a0 = now_ns();
                    sc_add_row(sc, made[k], l);
                    pr->ns_index_add += now_ns() - a0;
                    pr->rows_added++;
                } else {
                    sc_add_row(sc, made[k], l);
                }
            }
        }
        if (changed) {
            sc->st->firings++;
            sc->st->rule_fired[ri]++;
            if (sc->P->meta[ri].file_idx == 0) sc->st->firings_native++;
            else sc->st->firings_kernel++;
            if (pr) {
                uint8_t bc = sc->P->meta[ri].bclass;
                pr->ns_fire_new[bc] += df;
                pr->fire_new_cnt[bc]++;
                pr->r_fired[ri]++;
            }
        } else {
            sc->st->noop_fires++;
            if (pr) {
                pr->ns_fire_noop += df;
                pr->fire_noop_cnt++;
                pr->r_noop[ri]++;
            }
        }
    } else if (pr) {
        pr->ns_fire_refused += df;
        pr->fire_refused_cnt++;
        pr->r_refused[ri]++;
    }
    if (uses != uses_buf) free(uses);
    if (mk != mk_buf) free(mk);
    if (made != made_buf) free(made);
}

static bool inst_if_bound(tr_ctx *C, tr_term pat, const tr_term *bound, const uint8_t *has_bound, tr_term *out) {
    tr_kind pk = tr_term_kind(C, pat);
    if (pk == TR_LOCAL) {
        uint32_t idx = tr_term_index(C, pat);
        if (!has_bound[idx]) return false;
        *out = bound[idx];
        return true;
    }
    if (pk == TR_LAM || pk == TR_VAR || pk == TR_FRESH) return false;
    if (pk == TR_APP) {
        if (is_special_ho(C, pat)) return false;
        uint32_t n = tr_term_arity(C, pat);
        if (n == 0) { *out = pat; return true; }
        tr_term buf[16];
        tr_term *args = n <= 16 ? buf : xrealloc(NULL, n * sizeof *args);
        for (uint32_t i = 0; i < n; i++) {
            if (!inst_if_bound(C, tr_term_arg(C, pat, i), bound, has_bound, &args[i])) {
                if (args != buf) free(args);
                return false;
            }
        }
        tr_term res = tr_app(C, tr_term_symbol(C, pat), args);
        if (args != buf) free(args);
        if (res == TR_NONE) return false;
        *out = res;
        return true;
    }
    *out = pat;
    return true;
}

static void sc_join_rec(SemiCtx *sc, size_t ri, uint32_t filled_mask,
                        tr_occ *chosen_occs, tr_term *chosen_lbls,
                        const tr_term *bound, const uint8_t *has_bound) {
    if (sc->st->firings >= sc->limit) return;
    ProfAcc *pr = sc->prof;
    uint64_t t_jp = pr ? now_ns() : 0;
    if (pr) pr->join_calls++;
    const CompiledRule *cr = &sc->I->crules[ri];
    size_t nlegs = cr->nlegs;
    /* Pick the unfilled leg with the smallest candidate set. */
    int best_leg = -1;
    int best_mode = 0; /* 0 = scan, 1 = arg1, 2 = arg12, 3 = arg2 */
    const IdxSlot *best_slot = NULL;
    size_t best_est = SIZE_MAX;

    for (size_t li = 0; li < nlegs; li++) {
        if (filled_mask & (1u << li)) continue;
        const CompiledLeg *cl = &cr->legs[li];
        const Bucket *b = &sc->I->buckets[cl->bucket];
        if (b->nalive == 0) { if (pr) pr->ns_join_plan += now_ns() - t_jp; return; }
        tr_term v1 = TR_NONE, v2 = TR_NONE;
        bool has1 = false, has2 = false;
        if (cl->pat_arg1 != TR_NONE) { if (pr) pr->inst_calls++; has1 = inst_if_bound(sc->P->C, cl->pat_arg1, bound, has_bound, &v1); }
        if (cl->pat_arg2 != TR_NONE) { if (pr) pr->inst_calls++; has2 = inst_if_bound(sc->P->C, cl->pat_arg2, bound, has_bound, &v2); }

        const IdxSlot *sl = NULL;
        int mode = 0;
        size_t est = b->nalive;
        if (has1 && has2) {
            if (pr) pr->hidx_probes++;
            sl = hidx_get(&b->by_arg12, key_pair(v1, v2));
            if (!sl) { if (pr) { pr->hidx_empty++; pr->ns_join_plan += now_ns() - t_jp; } return; }
            mode = 2; est = sl->count;
        } else if (has1) {
            if (pr) pr->hidx_probes++;
            sl = hidx_get(&b->by_arg1, (uint64_t)v1 + 1u);
            if (!sl) { if (pr) { pr->hidx_empty++; pr->ns_join_plan += now_ns() - t_jp; } return; }
            mode = 1; est = sl->count;
        } else if (has2) {
            if (pr) pr->hidx_probes++;
            sl = hidx_get(&b->by_arg2, (uint64_t)v2 + 1u);
            if (!sl) { if (pr) { pr->hidx_empty++; pr->ns_join_plan += now_ns() - t_jp; } return; }
            mode = 3; est = sl->count;
        }
        if (est < best_est) {
            best_est = est;
            best_leg = (int)li;
            best_mode = mode;
            best_slot = sl;
            if (est == 0) { if (pr) pr->ns_join_plan += now_ns() - t_jp; return; }
        }
    }

    if (best_leg < 0) {
        if (pr) pr->ns_join_plan += now_ns() - t_jp;
        sc_try_fire(sc, ri, chosen_occs, chosen_lbls);
        return;
    }

    const CompiledLeg *cl = &cr->legs[best_leg];
    int bidx = cl->bucket;
    uint32_t next_mask = filled_mask | (1u << best_leg);
    size_t ncand = (best_mode == 0) ? (size_t)sc->I->buckets[bidx].nrows : (size_t)best_slot->count;
    if (pr && best_mode == 0) pr->scan_fallbacks++;
    /* Snapshot candidate row indices before recursing, because sc_add_row can grow HashIdx slots! */
    uint32_t idx_stack[64];
    uint32_t *cand_idx = NULL;
    if (best_mode != 0) {
        cand_idx = (ncand <= 64) ? idx_stack : xrealloc(NULL, ncand * sizeof *cand_idx);
        memcpy(cand_idx, best_slot->indices, ncand * sizeof *cand_idx);
    }
    if (pr) pr->ns_join_plan += now_ns() - t_jp;

    for (size_t i = 0; i < ncand && sc->st->firings < sc->limit; i++) {
        uint64_t t_pm = pr ? now_ns() : 0;
        uint32_t ridx = (best_mode == 0) ? (uint32_t)i : cand_idx[i];
        OccRow row = sc->I->buckets[bidx].rows[ridx];
        if (!sc_is_occ_alive(sc, row.occ)) {
            if (pr) { pr->join_dead_skips++; pr->ns_join_pm += now_ns() - t_pm; }
            continue;
        }
        if (pr) { pr->join_cands++; pr->r_join_cands[ri]++; }
        tr_term nb[MAX_LOCALS];
        uint8_t nh[MAX_LOCALS];
        memcpy(nb, bound, sizeof nb);
        memcpy(nh, has_bound, sizeof nh);
        if (!pre_match(sc->P->C, cl->pattern, row.label, nb, nh)) {
            if (pr) { pr->join_pm_fail++; pr->ns_join_pm += now_ns() - t_pm; }
            continue;
        }
        if (pr) { pr->join_pm_ok++; pr->ns_join_pm += now_ns() - t_pm; }
        chosen_occs[best_leg] = row.occ;
        chosen_lbls[best_leg] = row.label;
        sc_join_rec(sc, ri, next_mask, chosen_occs, chosen_lbls, nb, nh);
    }
    if (cand_idx && cand_idx != idx_stack) free(cand_idx);
}

static tr_state *run_seminaive_prof(const BinderProg *P, ProgIndex *I,
                                    const tr_term *extra_rows, size_t nextra,
                                    tr_backend backend, uint64_t limit, RunStats *st, ProfAcc *prof) {
    memset(st, 0, sizeof *st);
    st->rule_fired = calloc(P->nrules, sizeof *st->rule_fired);
    prog_index_reset_store(I);

    tr_state *S = tr_state_new(P->C);
    tr_state_set_backend(S, backend);

    SemiCtx sc = { .P = P, .I = I, .S = S, .backend = backend, .limit = limit, .st = st, .prof = prof };

    uint64_t t0 = now_ns();
    /* Insert program initial rows + caller extra rows (deduplicated). */
    for (int pass = 0; pass < 2; pass++) {
        const tr_term *arr = (pass == 0) ? P->init_rows : extra_rows;
        size_t n = (pass == 0) ? P->ninit_rows : nextra;
        for (size_t i = 0; i < n; i++) {
            if (sc_is_present(&sc, arr[i])) continue;
            tr_make m = {arr[i], 0, 0};
            tr_occ made = 0;
            tr_firing f = {.makes = &m, .nmakes = 1};
            tr_result res = {.made = &made};
            if (tr_fire(S, &f, &res) != TR_ADMITTED) die("run_seminaive", 0, "engine refused input row", NULL);
            sc_add_row(&sc, made, arr[i]);
            st->input_rows++;
        }
    }
    if (prof) prof->ns_setup += now_ns() - t0;

    while (sc.qhead < sc.qtail && st->firings < limit) {
        uint64_t t_disp = prof ? now_ns() : 0;
        OccRow cur = sc.queue[sc.qhead++];
        if (!sc_is_occ_alive(&sc, cur.occ)) { if (prof) prof->ns_dispatch += now_ns() - t_disp; continue; }
        tr_term head = TR_NONE;
        uint32_t arity = 0;
        if (!row_head_arity(P->C, cur.label, &head, &arity)) { if (prof) prof->ns_dispatch += now_ns() - t_disp; continue; }
        int bi = prog_index_bucket(I, head, arity, false);
        if (bi < 0) { if (prof) prof->ns_dispatch += now_ns() - t_disp; continue; }
        const LegRefList *wl = &I->wake[bi];
        for (size_t wi = 0; wi < wl->count && st->firings < limit; wi++) {
            if (!sc_is_occ_alive(&sc, cur.occ)) break;
            size_t ri = wl->items[wi].rule_idx;
            size_t li = wl->items[wi].leg_idx;
            const CompiledLeg *cl = &I->crules[ri].legs[li];
            tr_term bound[MAX_LOCALS] = {0};
            uint8_t has_bound[MAX_LOCALS] = {0};
            if (prof) prof->wake_total++;
            if (!pre_match(P->C, cl->pattern, cur.label, bound, has_bound)) {
                if (prof) prof->wake_pm_fail++;
                continue;
            }
            if (prof) {
                prof->wake_pm_ok++;
                prof->ns_dispatch += now_ns() - t_disp;
            }
            tr_occ chosen_occs[16] = {0};
            tr_term chosen_lbls[16] = {0};
            chosen_occs[li] = cur.occ;
            chosen_lbls[li] = cur.label;
            sc_join_rec(&sc, ri, (uint32_t)(1u << li), chosen_occs, chosen_lbls, bound, has_bound);
            if (prof) t_disp = now_ns();
        }
        if (prof) prof->ns_dispatch += now_ns() - t_disp;
    }
    uint64_t t1 = now_ns();
    st->wall_ms = (double)(t1 - t0) / 1e6;
    st->finished = (sc.qhead == sc.qtail);

    tr_term l;
    size_t rows = 0;
    for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l)) rows++;
    st->final_rows = rows;

    free(sc.present);
    free(sc.occ_alive);
    free(sc.queue);
    return S;
}

static tr_state *run_seminaive(const BinderProg *P, ProgIndex *I,
                               const tr_term *extra_rows, size_t nextra,
                               tr_backend backend, uint64_t limit, RunStats *st) {
    return run_seminaive_prof(P, I, extra_rows, nextra, backend, limit, st, NULL);
}

/* Exact runner.c reference matcher loop for differential parity check. */
static tr_state *run_ref_matcher(const BinderProg *P, const tr_term *extra_rows, size_t nextra,
                                 tr_backend backend, uint64_t limit, RunStats *st) {
    memset(st, 0, sizeof *st);
    st->rule_fired = calloc(P->nrules, sizeof *st->rule_fired);
    tr_state *S = tr_state_new(P->C);
    tr_state_set_backend(S, backend);

    uint8_t *present = NULL;
    size_t present_cap = 0;
#define REF_SET(l) do { \
    if ((l) >= present_cap) { \
        size_t nc = (size_t)(l) * 2 + 64; \
        present = xrealloc(present, nc); \
        memset(present + present_cap, 0, nc - present_cap); \
        present_cap = nc; \
    } \
    present[(l)] = 1; \
} while (0)
#define REF_HAS(l) ((l) < present_cap && present[(l)])

    uint64_t t0 = now_ns();
    for (int pass = 0; pass < 2; pass++) {
        const tr_term *arr = (pass == 0) ? P->init_rows : extra_rows;
        size_t n = (pass == 0) ? P->ninit_rows : nextra;
        for (size_t i = 0; i < n; i++) {
            if (REF_HAS(arr[i])) continue;
            tr_make m = {arr[i], 0, 0};
            tr_firing f = {.makes = &m, .nmakes = 1};
            if (tr_fire(S, &f, NULL) != TR_ADMITTED) die("run_ref", 0, "refused row", NULL);
            REF_SET(arr[i]);
            st->input_rows++;
        }
    }

    tc_program prog = {P->rules, P->nrules};
    bool finished = false;
    while (!finished && st->firings < limit) {
        tc_match_list ms = {0};
        tc_find_matches(S, &prog, &ms);
        memset(present, 0, present_cap);
        tr_term l;
        for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l)) REF_SET(l);
        uint64_t before = st->firings;
        for (size_t i = 0; i < ms.count && st->firings < limit; i++) {
            const tc_match *m = &ms.items[i];
            const tc_rule *r = &P->rules[m->rule_idx];
            bool changes = P->meta[m->rule_idx].takes_rows;
            for (size_t k = 0; k < m->nmakes && !changes; k++)
                changes = tr_present(m->next, m->made_ids[k], &l) && !REF_HAS(l);
            if (!changes) continue;
            tr_use *uses = xrealloc(NULL, (r->ntakes + r->nreads + 1) * sizeof *uses);
            tr_make *mk = xrealloc(NULL, (r->nmakes + 1) * sizeof *mk);
            tr_occ *made = xrealloc(NULL, (r->nmakes + 1) * sizeof *made);
            for (size_t k = 0; k < r->ntakes; k++) uses[k] = (tr_use){r->takes[k].pattern, m->take_ids[k]};
            for (size_t k = 0; k < r->nreads; k++) uses[r->ntakes + k] = (tr_use){r->reads[k].pattern, m->read_ids[k]};
            for (size_t k = 0; k < r->nmakes; k++) mk[k] = (tr_make){r->makes[k].label, 0, 0};
            tr_firing f = {
                .locals = r->locals, .takes = uses, .ntakes = r->ntakes,
                .reads = uses + r->ntakes, .nreads = r->nreads,
                .makes = mk, .nmakes = r->nmakes,
                .tells = r->tells, .ntells = r->ntells,
                .guards = r->guards, .nguards = r->nguards
            };
            tr_firing_ext ext = {.guards = r->guard_exts};
            tr_result res = {.made = made};
            uint64_t f0 = now_ns();
            tr_verdict v = tr_fire_ext(S, &f, &ext, &res);
            uint64_t f1 = now_ns();
            st->fire_ms += (double)(f1 - f0) / 1e6;
            if (v == TR_ADMITTED) {
                for (size_t k = 0; k < r->nmakes; k++) {
                    if (!tr_present(S, made[k], &l)) continue;
                    if (REF_HAS(l)) sc_drop_dup(S, made[k], l);
                    else REF_SET(l);
                }
                if (P->meta[m->rule_idx].takes_rows) {
                    memset(present, 0, present_cap);
                    for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l)) REF_SET(l);
                }
                st->firings++;
                st->rule_fired[m->rule_idx]++;
                if (P->meta[m->rule_idx].file_idx == 0) st->firings_native++;
                else st->firings_kernel++;
            }
            free(uses); free(mk); free(made);
        }
        tc_match_list_free(&ms);
        if (st->firings == before) finished = true;
    }
    uint64_t t1 = now_ns();
    st->wall_ms = (double)(t1 - t0) / 1e6;
    st->finished = finished;
    tr_term l;
    size_t rows = 0;
    for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l)) rows++;
    st->final_rows = rows;
    free(present);
    return S;
#undef REF_SET
#undef REF_HAS
}

/* ── Store inspection helpers ────────────────────────────────────────── */

static int cmp_term(const void *a, const void *b) {
    tr_term x = *(const tr_term *)a, y = *(const tr_term *)b;
    return (x < y) ? -1 : (x > y) ? 1 : 0;
}

static bool states_same_row_set(const tr_state *a, const tr_state *b) {
    size_t na = tr_present_count(a), nb = tr_present_count(b);
    if (na != nb) return false;
    tr_term *va = xrealloc(NULL, (na ? na : 1) * sizeof *va);
    tr_term *vb = xrealloc(NULL, (nb ? nb : 1) * sizeof *vb);
    size_t ia = 0, ib = 0;
    tr_term l;
    for (tr_occ o = tr_next_present(a, 0, &l); o; o = tr_next_present(a, o, &l)) va[ia++] = l;
    for (tr_occ o = tr_next_present(b, 0, &l); o; o = tr_next_present(b, o, &l)) vb[ib++] = l;
    qsort(va, ia, sizeof *va, cmp_term);
    qsort(vb, ib, sizeof *vb, cmp_term);
    bool eq = (ia == ib) && (memcmp(va, vb, ia * sizeof *va) == 0);
    free(va); free(vb);
    return eq;
}

static bool state_has_adm_state(const BinderProg *P, const tr_state *S, int64_t step) {
    tr_term target_k = tr_code(P->C, step);
    tr_term l;
    for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l)) {
        if (tr_term_kind(P->C, l) == TR_APP && tr_term_arity(P->C, l) == 4 &&
            tr_term_arg(P->C, l, 0) == P->c_adm_state &&
            tr_term_arg(P->C, l, 1) == target_k)
            return true;
    }
    return false;
}

static int64_t state_max_adm_state(const BinderProg *P, const tr_state *S) {
    int64_t best = -1;
    tr_term l;
    for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l)) {
        if (tr_term_kind(P->C, l) == TR_APP && tr_term_arity(P->C, l) == 4 &&
            tr_term_arg(P->C, l, 0) == P->c_adm_state &&
            tr_term_kind(P->C, tr_term_arg(P->C, l, 1)) == TR_CODE) {
            int64_t k = tr_term_code(P->C, tr_term_arg(P->C, l, 1));
            if (k > best) best = k;
        }
    }
    return best;
}

static bool check_thm_deps(const BinderProg *P, const tr_state *S, const MgDecl *d) {
    tr_term tname = enc_fv_c(P, d->name);
    tr_term *got_ax = NULL, *got_hl = NULL;
    size_t nga = 0, ngh = 0;
    tr_term l;
    for (tr_occ o = tr_next_present(S, 0, &l); o; o = tr_next_present(S, o, &l)) {
        if (tr_term_kind(P->C, l) == TR_APP && tr_term_arity(P->C, l) == 3 &&
            tr_term_arg(P->C, l, 1) == tname) {
            tr_term h = tr_term_arg(P->C, l, 0);
            if (h == P->c_known_dep_ax) PUSH(got_ax, nga, tr_term_arg(P->C, l, 2));
            else if (h == P->c_known_dep_hole) PUSH(got_hl, ngh, tr_term_arg(P->C, l, 2));
        }
    }
    tr_term *exp_ax = d->known_axiom_count ? xrealloc(NULL, d->known_axiom_count * sizeof *exp_ax) : NULL;
    tr_term *exp_hl = d->known_hole_count ? xrealloc(NULL, d->known_hole_count * sizeof *exp_hl) : NULL;
    for (uint32_t i = 0; i < d->known_axiom_count; i++) exp_ax[i] = enc_fv_c(P, d->known_axioms[i]);
    for (uint32_t i = 0; i < d->known_hole_count; i++) exp_hl[i] = enc_fv_c(P, d->known_holes[i]);

    qsort(got_ax, nga, sizeof *got_ax, cmp_term);
    qsort(got_hl, ngh, sizeof *got_hl, cmp_term);
    qsort(exp_ax, d->known_axiom_count, sizeof *exp_ax, cmp_term);
    qsort(exp_hl, d->known_hole_count, sizeof *exp_hl, cmp_term);

    bool ok = (nga == d->known_axiom_count) && (ngh == d->known_hole_count) &&
              (nga == 0 || memcmp(got_ax, exp_ax, nga * sizeof *got_ax) == 0) &&
              (ngh == 0 || memcmp(got_hl, exp_hl, ngh * sizeof *got_hl) == 0);
    free(got_ax); free(got_hl); free(exp_ax); free(exp_hl);
    return ok;
}

static bool is_reserved(const MgTheory *t, uint32_t id) {
    const MgName *n = mg_name_get(&t->store, id);
    if (!n) return false;
    for (uint32_t i = 0; i < t->reserved_len; i++)
        if (strcmp(n->text, t->reserved[i]) == 0) return true;
    return false;
}

/* ── Benchmark one .mg file ──────────────────────────────────────────── */

typedef struct {
    const char *path;
    uint64_t decls;
    uint32_t assoc;
    uint32_t nthms;
    double comp_thm_ms;
    MgCkStats comp_thm_ck;
    MgCkStats comp_elab_ck;
    /* Live session (Option b) */
    bool live_ok;
    uint32_t live_deps_ok;
    size_t live_inputs, live_final, live_derived;
    uint64_t live_firings, live_conv, live_kern;
    uint64_t live_by_route[8];
    double live_enc_ms, live_fire_ms, live_wall_ms;
    /* Isolated per-theorem (Option a') */
    uint32_t iso_ok;
    size_t iso_derived_sum;
    uint64_t iso_firings_sum, iso_conv_sum, iso_kern_sum;
    double iso_enc_ms, iso_fire_ms, iso_wall_ms;
    /* Reference matcher cross-check */
    bool ref_checked;
    bool ref_exact_match;
    double ref_wall_ms;
} FileReport;

static void collect_lams(const tr_ctx *C, tr_term t, tr_term **out, size_t *n, size_t *cap, int depth) {
    if (depth > 64 || t == TR_NONE) return;
    tr_kind k = tr_term_kind(C, t);
    if (k == TR_LAM) {
        if (*n == *cap) { *cap = *cap ? *cap * 2 : 256; *out = xrealloc(*out, *cap * sizeof **out); }
        (*out)[(*n)++] = t;
        collect_lams(C, tr_term_arg(C, t, 0), out, n, cap, depth + 1);
    } else if (k == TR_APP) {
        uint32_t ar = tr_term_arity(C, t);
        for (uint32_t i = 0; i < ar; i++) collect_lams(C, tr_term_arg(C, t, i), out, n, cap, depth + 1);
    }
}

static FileReport bench_file(const BinderProg *P, ProgIndex *I, const char *mg_path,
                             tr_backend backend, bool do_ref_check, bool verbose,
                             ProfAcc *live_prof, ProfAcc *iso_prof,
                             tr_term **lam_pool, size_t *nlam_pool, size_t *cap_lam_pool) {
    FileReport rep = { .path = mg_path };

    MgLedger *ledger = mg_ledger_new();
    MgElabOptions opt = {
        .theory = MG_PROFILE_EGAL, .kernel = true, .ledger = ledger,
        .theorem_work = 1000000000ULL, .kernel_mode = MG_KERNEL_COMPILED
    };
    MgElab *e = mg_elab_new(&opt);
    mg_ck_set_timing(live_prof != NULL);
    MgRunFile rf = {mg_path, false};
    char msg[1024], summary[512];
    MgRunStatus rs = mg_run_files(e, &rf, 1, msg, sizeof msg);
    (void)mg_elab_finish(e, summary, sizeof summary);
    MgTheory *th = mg_elab_theory(e);
    if (rs != MG_RUN_OK && th->decl_len == 0) {
        fprintf(stderr, "ERROR: compiled mg_run_files failed with 0 decls on %s: %s\n", mg_path, msg);
        mg_elab_free(e); mg_ledger_free(ledger);
        return rep;
    }
    if (th->ck) rep.comp_elab_ck = mg_ck_stats(th->ck);
    rep.decls = th->decl_len;
    rep.assoc = th->assoc_len;

    /* Measure compiled rulec theorem-checking baseline directly. */
    if (th->ck) mg_ck_stats_reset(th->ck);
    uint64_t comp_ns = 0;
    for (uint64_t i = 0; i < th->decl_len; i++) {
        const MgDecl *d = th->decls[i];
        if (d->kind != MG_DECL_THEOREM || !d->proof) continue;
        rep.nthms++;
        MgCheck chk = {.env = {.theory = th, .rev = d->added_rev - 1u}};
        MgKnownDeps deps = {0};
        uint64_t c0 = now_ns();
        MgStatus st = mg_ck_check_theorem_proof_deps(th->ck, &chk, d->prop, d->proof, &deps);
        uint64_t c1 = now_ns();
        mg_known_deps_free(&deps);
        comp_ns += (c1 - c0);
        if (st != MG_OK) fprintf(stderr, "WARN: compiled oracle refused %s\n", d->source_name ? d->source_name : "?");
    }
    rep.comp_thm_ms = (double)comp_ns / 1e6;
    if (th->ck) rep.comp_thm_ck = mg_ck_stats(th->ck);

    /* 1. LIVE SESSION MODE: admit all declarations of the file in ONE store. */
    uint64_t e0 = now_ns();
    tr_term *rows = NULL;
    size_t nrows = 0;
    BindStack bs = {0};

    /* Primitives */
    for (uint32_t i = 0; i < th->prim_len; i++) {
        if (!th->prims[i]) continue;
        tr_term r = mk3(P->C, P->c_prim_type, enc_fv_i(P, i), enc_tp(P, &bs, th->prims[i]));
        PUSH(rows, nrows, r);
    }
    /* Reserved names list */
    tr_term res_list = P->c_nil;
    for (uint32_t id = 1; id < th->store.name_len; id++)
        if (is_reserved(th, id)) res_list = mk3(P->C, P->c_cell, enc_fv_c(P, id), res_list);

    /* Selections / associations */
    for (uint32_t i = 0; i < th->assoc_len; i++) {
        const MgAssociation *a = &th->assoc[i];
        if (a->ns == MG_NS_TERM)
            PUSH(rows, nrows, mk3(P->C, P->c_sel_param, enc_fv_c(P, a->name), enc_tp(P, &bs, a->type)));
        else
            PUSH(rows, nrows, mk3(P->C, P->c_sel_known, enc_fv_c(P, a->name), enc_tm(P, &bs, a->prop)));
    }

    PUSH(rows, nrows, mk4(P->C, P->c_adm_state, tr_code(P->C, 0), res_list, res_list));
    int64_t step = 0;
    for (uint64_t i = 0; i < th->decl_len; i++) {
        const MgDecl *d = th->decls[i];
        tr_term k = tr_code(P->C, step);
        tr_term nxt = tr_code(P->C, step + 1);
        tr_term nm = enc_fv_c(P, d->name);
        switch (d->kind) {
        case MG_DECL_PARAMETER:
            PUSH(rows, nrows, mk5(P->C, P->c_adm_param, k, nxt, nm, enc_tp(P, &bs, d->type)));
            step++;
            break;
        case MG_DECL_DEFINITION:
            PUSH(rows, nrows, mk6(P->C, P->c_adm_def, k, nxt, nm, enc_tp(P, &bs, d->type), enc_tm(P, &bs, d->def)));
            step++;
            break;
        case MG_DECL_AXIOM:
            PUSH(rows, nrows, mk5(P->C, P->c_adm_axiom, k, nxt, nm, enc_tm(P, &bs, d->prop)));
            step++;
            break;
        case MG_DECL_HOLE:
            PUSH(rows, nrows, mk5(P->C, P->c_adm_hole, k, nxt, nm, enc_tm(P, &bs, d->prop)));
            step++;
            break;
        case MG_DECL_THEOREM:
            PUSH(rows, nrows, mk6(P->C, P->c_adm_thm, k, nxt, nm, enc_tm(P, &bs, d->prop), enc_pf(P, &bs, d->proof)));
            step++;
            break;
        default: break;
        }
    }
    uint64_t e1 = now_ns();
    rep.live_enc_ms = (double)(e1 - e0) / 1e6;
    if (lam_pool) {
        for (size_t i = 0; i < nrows; i++) collect_lams(P->C, rows[i], lam_pool, nlam_pool, cap_lam_pool, 0);
    }

    RunStats live_st;
    tr_state *S_live = run_seminaive_prof(P, I, rows, nrows, backend, 2000000u, &live_st, live_prof);
    rep.live_inputs = live_st.input_rows;
    rep.live_final = live_st.final_rows;
    rep.live_derived = (live_st.final_rows >= live_st.input_rows) ? (live_st.final_rows - live_st.input_rows) : 0;
    rep.live_firings = live_st.firings;
    rep.live_conv = live_st.firings_native;
    rep.live_kern = live_st.firings_kernel;
    memcpy(rep.live_by_route, live_st.by_route, sizeof rep.live_by_route);
    rep.live_fire_ms = live_st.fire_ms;
    rep.live_wall_ms = live_st.wall_ms;
    rep.live_ok = live_st.finished && state_has_adm_state(P, S_live, step);
    if (!rep.live_ok) {
        int64_t reached = state_max_adm_state(P, S_live);
        fprintf(stderr, "FAIL [live] %s: reached step %" PRId64 "/%" PRId64 " (finished=%d, firings=%" PRIu64 ")\n",
                mg_path, reached, step, (int)live_st.finished, live_st.firings);
        if (reached >= 0 && (uint64_t)reached < th->decl_len) {
            const MgDecl *fd = th->decls[reached];
            fprintf(stderr, "  stalled on decl #%" PRId64 ": kind=%d name=%s\n",
                    reached, (int)fd->kind, fd->source_name ? fd->source_name : "?");
        }
    }
    for (uint64_t i = 0; i < th->decl_len; i++) {
        const MgDecl *d = th->decls[i];
        if (d->kind != MG_DECL_THEOREM) continue;
        if (check_thm_deps(P, S_live, d)) rep.live_deps_ok++;
        else fprintf(stderr, "DEPS MISMATCH [live] %s: %s\n", mg_path, d->source_name ? d->source_name : "?");
    }

    if (do_ref_check) {
        RunStats ref_st;
        tr_state *S_ref = run_ref_matcher(P, rows, nrows, backend, 2000000u, &ref_st);
        rep.ref_checked = true;
        rep.ref_exact_match = states_same_row_set(S_live, S_ref);
        rep.ref_wall_ms = ref_st.wall_ms;
        if (!rep.ref_exact_match) {
            fprintf(stderr, "REF MATCHER MISMATCH on %s! live_rows=%zu ref_rows=%zu\n",
                    mg_path, live_st.final_rows, ref_st.final_rows);
        }
        tr_state_free(S_ref);
        free(ref_st.rule_fired);
    }

    if (verbose) {
        printf("  [live %s] tried=%" PRIu64 " noop=%" PRIu64 " firings=%" PRIu64 " fire_ms=%.2f wall_ms=%.2f\n",
               mg_path, live_st.tried_fires, live_st.noop_fires, live_st.firings, live_st.fire_ms, live_st.wall_ms);
        for (size_t ri = 0; ri < P->nrules; ri++) {
            if (live_st.rule_fired[ri] >= 10)
                printf("    %-24s %6" PRIu64 " (%s)\n", P->meta[ri].name, live_st.rule_fired[ri],
                       P->meta[ri].file_idx == 0 ? "native" : "kernel");
        }
    }

    tr_state_free(S_live);
    free(live_st.rule_fired);
    free(rows);

    /* 2. ISOLATED PER-THEOREM MODE (matches Option a' of mg_tcalc_bench.c):
     *    Fresh store per theorem containing prior theory rows + single adm-thm. */
    tr_term *prefix = NULL;
    size_t nprefix = 0;
    for (uint32_t i = 0; i < th->prim_len; i++) {
        if (!th->prims[i]) continue;
        PUSH(prefix, nprefix, mk3(P->C, P->c_prim_type, enc_fv_i(P, i), enc_tp(P, &bs, th->prims[i])));
    }
    tr_term ks_seen = res_list;

    for (uint64_t i = 0; i < th->decl_len; i++) {
        const MgDecl *d = th->decls[i];
        tr_term nm = enc_fv_c(P, d->name);
        if (d->kind == MG_DECL_THEOREM) {
            uint64_t ie0 = now_ns();
            size_t tot = nprefix + 2;
            tr_term *trows = xrealloc(NULL, tot * sizeof *trows);
            memcpy(trows, prefix, nprefix * sizeof *trows);
            trows[nprefix] = mk4(P->C, P->c_adm_state, tr_code(P->C, 0), P->c_nil, ks_seen);
            trows[nprefix + 1] = mk6(P->C, P->c_adm_thm, tr_code(P->C, 0), tr_code(P->C, 1),
                                     nm, enc_tm(P, &bs, d->prop), enc_pf(P, &bs, d->proof));
            uint64_t ie1 = now_ns();
            rep.iso_enc_ms += (double)(ie1 - ie0) / 1e6;

            RunStats ist;
            tr_state *Si = run_seminaive_prof(P, I, trows, tot, backend, 500000u, &ist, iso_prof);
            size_t derived = (ist.final_rows >= ist.input_rows) ? (ist.final_rows - ist.input_rows) : 0;
            bool ok = ist.finished && state_has_adm_state(P, Si, 1) && check_thm_deps(P, Si, d);
            if (ok) rep.iso_ok++;
            else {
                fprintf(stderr, "FAIL [iso] %s :: %s (ok_state=%d finished=%d firings=%" PRIu64 " rows=%zu)\n",
                        mg_path, d->source_name ? d->source_name : "?",
                        (int)state_has_adm_state(P, Si, 1), (int)ist.finished, ist.firings, ist.final_rows);
                if (verbose) {
                    tr_term ll;
                    for (tr_occ oo = tr_next_present(Si, 0, &ll); oo; oo = tr_next_present(Si, oo, &ll)) {
                        if (tr_term_kind(P->C, ll) == TR_APP && tr_term_arity(P->C, ll) >= 2) {
                            tr_term hh = tr_term_arg(P->C, ll, 0);
                            const char *hn = tr_symbol_name(P->C, tr_term_symbol(P->C, hh));
                            if (strcmp(hn, "ask-pfi") == 0 || strcmp(hn, "compared") == 0) {
                                fprintf(stderr, "    ROW: ");
                                tc_print_sexpr(stderr, P->C, ll);
                                fprintf(stderr, "\n");
                            }
                        }
                    }
                }
            }
            rep.iso_derived_sum += derived;
            rep.iso_firings_sum += ist.firings;
            rep.iso_conv_sum += ist.firings_native;
            rep.iso_kern_sum += ist.firings_kernel;
            rep.iso_fire_ms += ist.fire_ms;
            rep.iso_wall_ms += ist.wall_ms;
            tr_state_free(Si);
            free(ist.rule_fired);
            free(trows);
        }

        /* Advance prefix past decl i. */
        switch (d->kind) {
        case MG_DECL_PARAMETER:
            PUSH(prefix, nprefix, mk3(P->C, P->c_term_type, nm, enc_tp(P, &bs, d->type)));
            PUSH(prefix, nprefix, mk3(P->C, P->c_entry, enc_ap1(P, P->c_s_named, nm), P->c_none));
            break;
        case MG_DECL_DEFINITION:
            PUSH(prefix, nprefix, mk3(P->C, P->c_term_type, nm, enc_tp(P, &bs, d->type)));
            PUSH(prefix, nprefix, mk4(P->C, P->c_holds, P->c_s_defined, tr_code(P->C, (int64_t)d->seq),
                                      enc_cells2(P, nm, enc_tm(P, &bs, d->def))));
            break;
        case MG_DECL_AXIOM:
            PUSH(prefix, nprefix, mk3(P->C, P->c_known_prop, nm, enc_tm(P, &bs, d->prop)));
            PUSH(prefix, nprefix, mk3(P->C, P->c_known_dep_ax, nm, nm));
            ks_seen = mk3(P->C, P->c_cell, nm, ks_seen);
            break;
        case MG_DECL_HOLE:
            PUSH(prefix, nprefix, mk3(P->C, P->c_known_prop, nm, enc_tm(P, &bs, d->prop)));
            PUSH(prefix, nprefix, mk3(P->C, P->c_known_dep_hole, nm, nm));
            ks_seen = mk3(P->C, P->c_cell, nm, ks_seen);
            break;
        case MG_DECL_THEOREM:
            PUSH(prefix, nprefix, mk3(P->C, P->c_known_prop, nm, enc_tm(P, &bs, d->prop)));
            for (uint32_t j = 0; j < d->known_axiom_count; j++)
                PUSH(prefix, nprefix, mk3(P->C, P->c_known_dep_ax, nm, enc_fv_c(P, d->known_axioms[j])));
            for (uint32_t j = 0; j < d->known_hole_count; j++)
                PUSH(prefix, nprefix, mk3(P->C, P->c_known_dep_hole, nm, enc_fv_c(P, d->known_holes[j])));
            ks_seen = mk3(P->C, P->c_cell, nm, ks_seen);
            break;
        default: break;
        }
    }

    free(prefix);
    mg_elab_free(e);
    mg_ledger_free(ledger);
    return rep;
}

/* ── 17 Explicit Negative & Positive Refusal Controls ────────────────── */

static bool run_control(const BinderProg *P, ProgIndex *I, tr_backend backend,
                        const char *label, const tr_term *rows, size_t nrows,
                        int64_t target_step, bool expect_accept) {
    RunStats st;
    tr_state *S = run_seminaive(P, I, rows, nrows, backend, 100000u, &st);
    bool accepted = st.finished && state_has_adm_state(P, S, target_step);
    bool pass = (accepted == expect_accept);
    printf("  [%s] %-58s expect=%-6s got=%-6s (firings=%4" PRIu64 ", rows=%3zu)\n",
           pass ? "PASS" : "FAIL", label,
           expect_accept ? "ACCEPT" : "REFUSE",
           accepted ? "ACCEPT" : "REFUSE",
           st.firings, st.final_rows);
    tr_state_free(S);
    free(st.rule_fired);
    return pass;
}

static bool run_engine_binder_control(tr_ctx *C, tr_backend backend,
                                      const char *label, const tr_firing *f,
                                      const tr_firing_ext *ext, bool require_no_verdict) {
    tr_state *S = tr_state_new(C);
    tr_state_set_backend(S, backend);
    tr_result r;
    memset(&r, 0, sizeof r);
    tr_verdict v = tr_fire_ext(S, f, ext, &r);
    bool pass = require_no_verdict ? (v == TR_NO_VERDICT) : (v != TR_ADMITTED);
    const char *vs = v == TR_ADMITTED ? "ADMIT" :
                     v == TR_REFUSED ? "REFUSE" :
                     v == TR_NO_VERDICT ? "NOVRD" : "BUDGET";
    printf("  [%s] %-58s expect=%-6s got=%-6s (engine binder control)\n",
           pass ? "PASS" : "FAIL", label,
           require_no_verdict ? "NOVRD" : "!ADMIT", vs);
    tr_state_free(S);
    return pass;
}

static bool run_all_controls(const BinderProg *P, ProgIndex *I, tr_backend backend) {
    printf("\n=== Negative & Positive Refusal Controls (28 cases) ===\n");
    tr_ctx *C = P->C;
    tr_term t_prop = enc_ap0(P, P->c_s_prop);
    tr_term t_set  = enc_ap1(P, P->c_s_base, enc_fv_i(P, 0));
    tr_term t_ss   = enc_ap2(P, P->c_s_arr, t_set, t_set);
    tr_term t_sss  = enc_ap2(P, P->c_s_arr, t_set, t_ss);
    tr_term t_poly = enc_ap1(P, P->c_s_forall, tr_lam(C, enc_ap2(P, P->c_s_arr, tr_bvar(C, 0), tr_bvar(C, 0))));
    tr_term c1 = enc_fv_c(P, 1), c2 = enc_fv_c(P, 2), c3 = enc_fv_c(P, 3), c4 = enc_fv_c(P, 4);
    tr_term nm1 = enc_ap1(P, P->c_s_named, c1);
    tr_term nm2 = enc_ap1(P, P->c_s_named, c2);
    tr_term nm3 = enc_ap1(P, P->c_s_named, c3);
    tr_term s0 = tr_code(C, 0), s1 = tr_code(C, 1), s2 = tr_code(C, 2), s3 = tr_code(C, 3);
    tr_term b0 = tr_bvar(C, 0), b1 = tr_bvar(C, 1), b2 = tr_bvar(C, 2);

    /* Useful propositions & proofs */
    /* forall P:prop, P -> P */
    tr_term prop_id = enc_ap2(P, P->c_s_all, t_prop, tr_lam(C, enc_ap2(P, P->c_s_imp, b0, b0)));
    tr_term pf_id   = mk4(C, P->c_pf, P->c_s_mlam, t_prop,
                          tr_lam(C, mk4(C, P->c_pf, P->c_s_plam, b0, tr_lam(C, mk3(C, P->c_pf, P->c_s_hyp, b0)))));
    /* forall P Q:prop, P -> Q */
    tr_term prop_pq = enc_ap2(P, P->c_s_all, t_prop,
                              tr_lam(C, enc_ap2(P, P->c_s_all, t_prop, tr_lam(C, enc_ap2(P, P->c_s_imp, b1, b0)))));
    tr_term pf_pq_wrong = mk4(C, P->c_pf, P->c_s_mlam, t_prop,
                              tr_lam(C, mk4(C, P->c_pf, P->c_s_mlam, t_prop,
                                            tr_lam(C, mk4(C, P->c_pf, P->c_s_plam, b1,
                                                          tr_lam(C, mk3(C, P->c_pf, P->c_s_hyp, b0)))))));

    int pass = 0, total = 0;
#define CTRL(name, arr, step, exp) do { total++; if (run_control(P, I, backend, name, arr, sizeof(arr)/sizeof(arr[0]), step, exp)) pass++; } while (0)

    /* 1. NEG: wrong proof (proves P instead of Q) */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk6(C, P->c_adm_thm, s0, s1, c1, prop_pq, pf_pq_wrong),
        };
        CTRL("1. NEG wrong proof (P -> Q proved by H:P)", r, 1, false);
    }
    /* 2. NEG: wrong hyp index (Hyp ^2 out of scope) */
    {
        tr_term pf_badhyp = mk4(C, P->c_pf, P->c_s_mlam, t_prop,
                                tr_lam(C, mk4(C, P->c_pf, P->c_s_plam, b0,
                                              tr_lam(C, mk3(C, P->c_pf, P->c_s_hyp,
                                                            mk2(C, P->c_fv, mk3(C, P->c_out, P->c_h, s0)))))));
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk6(C, P->c_adm_thm, s0, s1, c1, prop_id, pf_badhyp),
        };
        CTRL("2. NEG out-of-scope hypothesis index", r, 1, false);
    }
    /* 3. NEG: ill-typed TermApp (passing set term to forall P:prop, P->P) */
    {
        tr_term pf_bad_tmap = mk4(C, P->c_pf, P->c_s_tmap, mk3(C, P->c_pf, P->c_s_known, c2), nm1);
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_set),
            mk5(C, P->c_adm_param, s0, s1, c1, t_set),
            mk6(C, P->c_adm_thm, s1, s2, c2, prop_id, pf_id),
            mk6(C, P->c_adm_thm, s2, s3, c3, enc_ap2(P, P->c_s_imp, nm1, nm1), pf_bad_tmap),
        };
        CTRL("3. NEG ill-typed TermApp (set passed to forall P:prop)", r, 3, false);
    }
    /* 4. NEG: non-prop claim in adm-thm */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_set),
            mk5(C, P->c_adm_param, s0, s1, c1, t_set),
            mk6(C, P->c_adm_thm, s1, s2, c2, nm1, pf_id),
        };
        CTRL("4. NEG non-proposition claim in adm-thm", r, 2, false);
    }
    /* 5. NEG: non-prop claim in adm-axiom */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_set),
            mk3(C, P->c_sel_known, c2, nm1),
            mk5(C, P->c_adm_param, s0, s1, c1, t_set),
            mk5(C, P->c_adm_axiom, s1, s2, c2, nm1),
        };
        CTRL("5. NEG non-proposition claim in adm-axiom", r, 2, false);
    }
    /* 6. NEG: beta-redex in definition body: (fun x:set => x) c1 */
    {
        tr_term beta_body = enc_ap2(P, P->c_s_app, enc_ap2(P, P->c_s_lam, t_set, tr_lam(C, b0)), nm1);
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_set),
            mk5(C, P->c_adm_param, s0, s1, c1, t_set),
            mk6(C, P->c_adm_def, s1, s2, c2, t_set, beta_body),
        };
        CTRL("6. NEG beta-redex in definition body", r, 2, false);
    }
    /* 7. NEG: eta-redex in definition body: fun x:set => F x */
    {
        tr_term eta_body = enc_ap2(P, P->c_s_lam, t_set, tr_lam(C, enc_ap2(P, P->c_s_app, nm1, b0)));
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_ss),
            mk5(C, P->c_adm_param, s0, s1, c1, t_ss),
            mk6(C, P->c_adm_def, s1, s2, c2, t_ss, eta_body),
        };
        CTRL("7. NEG eta-redex in definition body (fun x => F x)", r, 2, false);
    }
    /* 8. POS: non-eta lambda in definition body: fun x:set => G x x */
    {
        tr_term noneta_body = enc_ap2(P, P->c_s_lam, t_set,
                                      tr_lam(C, enc_ap2(P, P->c_s_app, enc_ap2(P, P->c_s_app, nm1, b0), b0)));
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_sss),
            mk5(C, P->c_adm_param, s0, s1, c1, t_sss),
            mk6(C, P->c_adm_def, s1, s2, c2, t_ss, noneta_body),
        };
        CTRL("8. POS non-eta lambda in def body (fun x => G x x)", r, 2, true);
    }
    /* 9. NEG: duplicate term name */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_set),
            mk5(C, P->c_adm_param, s0, s1, c1, t_set),
            mk5(C, P->c_adm_param, s1, s2, c1, t_set),
        };
        CTRL("9. NEG duplicate term name", r, 2, false);
    }
    /* 10. NEG: duplicate known name */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk6(C, P->c_adm_thm, s0, s1, c1, prop_id, pf_id),
            mk6(C, P->c_adm_thm, s1, s2, c1, prop_id, pf_id),
        };
        CTRL("10. NEG duplicate known name", r, 2, false);
    }
    /* 11. NEG: unauthorized parameter (missing sel-param) */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk5(C, P->c_adm_param, s0, s1, c1, t_set),
        };
        CTRL("11. NEG unauthorized parameter (no sel-param)", r, 1, false);
    }
    /* 12. NEG: unauthorized axiom (missing sel-known) */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk5(C, P->c_adm_axiom, s0, s1, c1, prop_id),
        };
        CTRL("12. NEG unauthorized axiom (no sel-known)", r, 1, false);
    }
    /* 13. NEG: direct cyclic realization (c1 := c1) */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_set),
            mk4(C, P->c_identity, c1, t_set, nm1),
            mk5(C, P->c_adm_param, s0, s1, c1, t_set),
            mk6(C, P->c_adm_realize, s1, s2, c1, t_set, nm1),
        };
        CTRL("13. NEG direct cyclic realization (c1 := c1)", r, 2, false);
    }
    /* 14. NEG: indirect cyclic realization (c2 := c1, then c1 := c2) */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_set),
            mk4(C, P->c_identity, c1, t_set, nm2),
            mk5(C, P->c_adm_param, s0, s1, c1, t_set),
            mk6(C, P->c_adm_def, s1, s2, c2, t_set, nm1),
            mk6(C, P->c_adm_realize, s2, s3, c1, t_set, nm2),
        };
        CTRL("14. NEG indirect cyclic realization (c2:=c1, c1:=c2)", r, 3, false);
    }
    /* 15. POS: acyclic realization (c1 : prop realized as prop_id, then proved by pf_id!) */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_prop),
            mk4(C, P->c_identity, c1, t_prop, prop_id),
            mk5(C, P->c_adm_param, s0, s1, c1, t_prop),
            mk6(C, P->c_adm_realize, s1, s2, c1, t_prop, prop_id),
            mk6(C, P->c_adm_thm, s2, s3, c2, nm1, pf_id),
        };
        CTRL("15. POS acyclic realization + theorem unfolding c1", r, 3, true);
    }
    /* 16. NEG: unprotected TypeApp mentioning enclosing term var */
    {
        /* Def c2 : set -> set := fun x:set => TypeApp (fun y:set => c1) set
         * Wait: c1 : Forall A. A -> A, and inside fun x:set => App (TypeApp (App (fun _ => c1) x) set) x:
         * Even simpler: TypeApp on a body containing term variable ^0!
         * Construct: Lam set (lam (App (TypeApp (App (Lam set (lam c1)) ^0) set) ^0))
         * Here f = App (Lam set (lam c1)) ^0 mentions term var ^0 inside TypeApp -> MUST fail stripm! */
        tr_term inner_f = enc_ap2(P, P->c_s_app, enc_ap2(P, P->c_s_lam, t_set, tr_lam(C, nm1)), b0);
        tr_term bad_tapp = enc_ap2(P, P->c_s_lam, t_set,
                                   tr_lam(C, enc_ap2(P, P->c_s_app, enc_ap2(P, P->c_s_tapp, inner_f, t_set), b0)));
        /* Check via adm-thm claim All set (lam (Imp (App (TypeApp (App ... ^0) prop) P) ...)) or tmcheck in def:
         * Use adm-axiom with prop = All prop (lam (App (TypeApp (App (Lam prop (lam c1)) ^0) prop) ^0)) — no nf check! */
        tr_term inner_f2 = enc_ap2(P, P->c_s_app, enc_ap2(P, P->c_s_lam, t_prop, tr_lam(C, nm1)), b0);
        tr_term bad_prop = enc_ap2(P, P->c_s_all, t_prop,
                                   tr_lam(C, enc_ap2(P, P->c_s_app, enc_ap2(P, P->c_s_tapp, inner_f2, t_prop), b0)));
        (void)bad_tapp;
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk3(C, P->c_sel_param, c1, t_poly),
            mk3(C, P->c_sel_known, c2, bad_prop),
            mk5(C, P->c_adm_param, s0, s1, c1, t_poly),
            mk5(C, P->c_adm_axiom, s1, s2, c2, bad_prop),
        };
        CTRL("16. NEG unprotected TypeApp mentioning term var (strip-m)", r, 2, false);
    }
    /* 17. NEG: Pf.typeLam inside non-pure-type context (under Pf.termLam) */
    {
        /* Claim: All prop (lam (TypeAll (lam (Imp ^1 ^1)))) — notice ^1 is P outside TypeAll -> ALSO unprotected TypeAll!
         * Even with closed TypeAll: All prop (lam (TypeAll (lam (All ^0 (lam (Imp ^0 ^0)))))) — valid prop? Wait:
         * TypeAll body has All ^0 (lam ...) where ^0 is type var; Imp expects prop, so use:
         * All prop (lam (TypeAll (lam (All prop (lam (Imp ^0 ^0)))))) -> valid prop (TypeAll body closed in term vars!),
         * and proof = TermLam prop (lam (TypeLam (lam (TermLam prop (lam (ProofLam ^0 (lam (Hyp ^0))))))))
         * Under TermLam, context has mbind, so pure-tctx MUST REFUSE Pf.typeLam! */
        tr_term inner_id = enc_ap2(P, P->c_s_all, t_prop, tr_lam(C, enc_ap2(P, P->c_s_imp, b0, b0)));
        tr_term claim17 = enc_ap2(P, P->c_s_all, t_prop,
                                  tr_lam(C, enc_ap1(P, P->c_s_tall, tr_lam(C, inner_id))));
        tr_term pf17 = mk4(C, P->c_pf, P->c_s_mlam, t_prop,
                           tr_lam(C, mk3(C, P->c_pf, P->c_s_tplam, tr_lam(C, pf_id))));
        (void)nm3; (void)c4; (void)b2;
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk6(C, P->c_adm_thm, s0, s1, c1, claim17, pf17),
        };
        CTRL("17. NEG Pf.typeLam under Pf.termLam (non-pure type ctx)", r, 1, false);
    }
    /* 18. POS: polymorphic TypeApp (TypeLam ...) proof redex via linear @text abstraction! */
    {
        /* Claim: forall x:set, forall P:set->prop, P x -> P x
         * Proof: (TypeApp (TypeLam (lam (TermLam ^0 (lam (TermLam (Arr ^1 prop) (lam (ProofLam (App ^0 ^1) (lam (Hyp ^0))))))))) set) */
        tr_term p_body = enc_ap2(P, P->c_s_all, t_set,
                                 tr_lam(C, enc_ap2(P, P->c_s_all, enc_ap2(P, P->c_s_arr, t_set, t_prop),
                                                   tr_lam(C, enc_ap2(P, P->c_s_imp,
                                                                     enc_ap2(P, P->c_s_app, b0, b1),
                                                                     enc_ap2(P, P->c_s_app, b0, b1))))));
        tr_term pf_tlam = mk3(C, P->c_pf, P->c_s_tplam,
                              tr_lam(C, mk4(C, P->c_pf, P->c_s_mlam, b0,
                                            tr_lam(C, mk4(C, P->c_pf, P->c_s_mlam, enc_ap2(P, P->c_s_arr, b1, t_prop),
                                                          tr_lam(C, mk4(C, P->c_pf, P->c_s_plam, enc_ap2(P, P->c_s_app, b0, b1),
                                                                        tr_lam(C, mk3(C, P->c_pf, P->c_s_hyp, b0)))))))));
        tr_term pf_redex = mk4(C, P->c_pf, P->c_s_tpap, pf_tlam, t_set);
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk6(C, P->c_adm_thm, s0, s1, c1, p_body, pf_redex),
        };
        CTRL("18. POS polymorphic TypeApp (TypeLam ...) proof redex", r, 1, true);
    }
    /* 19. NEG: ill-typed TermApp (TermLam ...) proof redex (body uses wrong hyp) */
    {
        /* Claim: forall P Q:prop, P -> Q
         * Proof: (TermApp (TermLam prop (lam (TermLam prop (lam (ProofLam ^1 (lam (Hyp ^0))))))) P) ... */
        tr_term pf_bad_redex = mk4(C, P->c_pf, P->c_s_mlam, t_prop,
                                   tr_lam(C, mk4(C, P->c_pf, P->c_s_tmap,
                                                 mk4(C, P->c_pf, P->c_s_mlam, t_prop,
                                                     tr_lam(C, mk4(C, P->c_pf, P->c_s_mlam, t_prop,
                                                                   tr_lam(C, mk4(C, P->c_pf, P->c_s_plam, b1,
                                                                                 tr_lam(C, mk3(C, P->c_pf, P->c_s_hyp, b0))))))),
                                                 b0)));
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk6(C, P->c_adm_thm, s0, s1, c1, prop_pq, pf_bad_redex),
        };
        CTRL("19. NEG ill-typed TermApp (TermLam ...) proof redex", r, 1, false);
    }

    /* 20-25: Engine-level tcalc/reference binder-soundness controls (reproducers from 2026-12-05 audits) */
    {
        tr_term l0 = tr_local(C, 0), l1 = tr_local(C, 1), l2 = tr_local(C, 2), l3 = tr_local(C, 3);
        tr_term sym_a = tr_const(C, "_ctrl_a");
        uint32_t s_pair = tr_symbol(C, "_ctrl_pair", 2);
        uint32_t s_abs  = tr_symbol(C, "_ctrl_abs", 1);
        tr_firing_ext ext0;
        memset(&ext0, 0, sizeof ext0);

        /* 20. Non-MGU (@apply $0 $1) = (@apply $2 $3) with EQ $1 | $3 => NO_VERDICT */
        {
            tr_term lhs = tr_apply(C, l0, &l1, 1);
            tr_term rhs = tr_apply(C, l2, &l3, 1);
            tr_eq tells[1] = {{lhs, rhs}};
            tr_guard gs[1] = {{.kind = TR_G_EQUAL, .a = l1, .b = l3}};
            tr_firing f;
            memset(&f, 0, sizeof f);
            f.locals = 4; f.tells = tells; f.ntells = 1; f.guards = gs; f.nguards = 1;
            total++;
            if (run_engine_binder_control(C, backend, "20. NEG engine non-MGU (@apply $0 $1)=(@apply $2 $3)", &f, &ext0, true)) pass++;
        }
        /* 21. Non-MGU (@text $0) head under lam => NO_VERDICT */
        {
            tr_term lhs = tr_lam(C, tr_apply(C, tr_text(C, l0), &l1, 1));
            tr_term rhs = tr_lam(C, tr_apply(C, tr_text(C, l2), &l3, 1));
            tr_eq tells[1] = {{lhs, rhs}};
            tr_guard gs[1] = {{.kind = TR_G_EQUAL, .a = l1, .b = l3}};
            tr_firing f;
            memset(&f, 0, sizeof f);
            f.locals = 4; f.tells = tells; f.ntells = 1; f.guards = gs; f.nguards = 1;
            total++;
            if (run_engine_binder_control(C, backend, "21. NEG engine non-MGU (@text $0) head under lam", &f, &ext0, true)) pass++;
        }
        /* 22. 3-arg beta-redex head routing (@apply (lam ^0) $0 $1) = (@apply (lam ^0) $2 $3) => NO_VERDICT */
        {
            tr_term a1[2] = {l0, l1}, a2[2] = {l2, l3};
            tr_term idlam = tr_lam(C, b0);
            tr_term lhs = tr_apply(C, idlam, a1, 2);
            tr_term rhs = tr_apply(C, idlam, a2, 2);
            tr_eq tells[1] = {{lhs, rhs}};
            tr_guard gs[1] = {{.kind = TR_G_EQUAL, .a = l1, .b = l3}};
            tr_firing f;
            memset(&f, 0, sizeof f);
            f.locals = 4; f.tells = tells; f.ntells = 1; f.guards = gs; f.nguards = 1;
            total++;
            if (run_engine_binder_control(C, backend, "22. NEG engine 3-arg beta-redex head routing", &f, &ext0, true)) pass++;
        }
        /* 23. nosol_clash DIFF with @text inside beta-redex => !ADMITTED */
        {
            tr_term tx0 = tr_text(C, l0);
            tr_eq tells[1] = {{tr_lam(C, tx0), tr_lam(C, b0)}};
            tr_term klam = tr_lam(C, tr_lam(C, b1));
            tr_term lhs = tr_lam(C, tr_apply(C, klam, &tx0, 1));
            tr_term rhs = tr_lam(C, tr_lam(C, b1));
            tr_guard gs[1] = {{.kind = TR_G_DIFFERENT, .a = lhs, .b = rhs}};
            tr_firing f;
            memset(&f, 0, sizeof f);
            f.locals = 1; f.tells = tells; f.ntells = 1; f.guards = gs; f.nguards = 1;
            total++;
            if (run_engine_binder_control(C, backend, "23. NEG engine DIFF @text inside beta-redex", &f, &ext0, false)) pass++;
        }
        /* 24. hoNoSolution loose-index DIFF (cut=before) with @text binding $0:=^0 => !ADMITTED */
        {
            tr_term p1a[2] = {tr_apply(C, l1, &sym_a, 1), l0};
            tr_term p2a[2] = {tr_app(C, s_abs, &l2), b0};
            tr_term lhs = tr_app(C, s_pair, p1a);
            tr_term rhs = tr_app(C, s_pair, p2a);
            tr_eq tells[2] = {
                {tr_lam(C, tr_text(C, l0)), tr_lam(C, b0)},
                {l1, tr_lam(C, tr_app(C, s_abs, &l2))}
            };
            tr_guard gs[1] = {{.kind = TR_G_DIFFERENT, .a = lhs, .b = rhs}};
            tr_firing f;
            memset(&f, 0, sizeof f);
            f.locals = 3; f.tells = tells; f.ntells = 2; f.guards = gs; f.nguards = 1;
            tr_firing_ext ext_before = ext0;
            ext_before.ask_cut = TR_ASK_BEFORE_TELLS;
            total++;
            if (run_engine_binder_control(C, backend, "24. NEG engine loose-index DIFF + @text binding", &f, &ext_before, false)) pass++;
        }
        /* 25. Divergent Omega DIFF (@apply (lam (@apply ^0 ^0)) (lam (@apply ^0 ^0))) /= a => !ADMITTED */
        {
            tr_term self_app = tr_lam(C, tr_apply(C, b0, &b0, 1));
            tr_term omega = tr_apply(C, self_app, &self_app, 1);
            tr_guard gs[1] = {{.kind = TR_G_DIFFERENT, .a = omega, .b = sym_a}};
            tr_firing f;
            memset(&f, 0, sizeof f);
            f.guards = gs; f.nguards = 1;
            total++;
            if (run_engine_binder_control(C, backend, "25. NEG engine divergent Omega DIFF", &f, &ext0, false)) pass++;
        }
    }

    /* 26. NEG: loose de Bruijn index ^0 injected into top-level definition body */
    {
        tr_term r[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk6(C, P->c_adm_def, s0, s1, c1, t_set, b0),
        };
        CTRL("26. NEG loose de Bruijn index ^0 in top-level def", r, 1, false);
    }

    /* 27-28: Capture-avoiding beta-conversion inside Megalodon kernel:
     *   forall P:(set->set)->prop, forall y:set, P ((fun x:set => fun z:set => x) y) -> ...
     *   27 NEG claims P (fun z:set => z) [captured!], 28 POS claims P (fun z:set => y) [capture-avoided!] */
    {
        tr_term t_pred = enc_ap2(P, P->c_s_arr, t_ss, t_prop);
        /* Inside forall P (b1) and forall y (b0):
         *   redex = App (Lam set (lam (Lam set (lam ^1)))) ^0  == (fun x => fun z => x) y */
        tr_term const_k = enc_ap2(P, P->c_s_lam, t_set, tr_lam(C, enc_ap2(P, P->c_s_lam, t_set, tr_lam(C, b1))));
        tr_term redex   = enc_ap2(P, P->c_s_app, const_k, b0);
        tr_term lam_id  = enc_ap2(P, P->c_s_lam, t_set, tr_lam(C, b0)); /* fun z => z (captured!) */
        tr_term lam_y   = enc_ap2(P, P->c_s_lam, t_set, tr_lam(C, b1)); /* fun z => y (capture-avoided!) */

        tr_term claim_captured = enc_ap2(P, P->c_s_all, t_pred,
                                         tr_lam(C, enc_ap2(P, P->c_s_all, t_set,
                                                           tr_lam(C, enc_ap2(P, P->c_s_imp,
                                                                             enc_ap2(P, P->c_s_app, b1, redex),
                                                                             enc_ap2(P, P->c_s_app, b1, lam_id))))));
        tr_term claim_avoided  = enc_ap2(P, P->c_s_all, t_pred,
                                         tr_lam(C, enc_ap2(P, P->c_s_all, t_set,
                                                           tr_lam(C, enc_ap2(P, P->c_s_imp,
                                                                             enc_ap2(P, P->c_s_app, b1, redex),
                                                                             enc_ap2(P, P->c_s_app, b1, lam_y))))));
        tr_term pf_cap = mk4(C, P->c_pf, P->c_s_mlam, t_pred,
                             tr_lam(C, mk4(C, P->c_pf, P->c_s_mlam, t_set,
                                           tr_lam(C, mk4(C, P->c_pf, P->c_s_plam, enc_ap2(P, P->c_s_app, b1, redex),
                                                         tr_lam(C, mk3(C, P->c_pf, P->c_s_hyp, b0)))))));
        tr_term r_neg[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk6(C, P->c_adm_thm, s0, s1, c1, claim_captured, pf_cap),
        };
        CTRL("27. NEG capture claimed: (fun x z => x) y = (fun z => z)", r_neg, 1, false);

        tr_term r_pos[] = {
            mk4(C, P->c_adm_state, s0, P->c_nil, P->c_nil),
            mk6(C, P->c_adm_thm, s0, s1, c1, claim_avoided, pf_cap),
        };
        CTRL("28. POS capture avoided: (fun x z => x) y = (fun z => y)", r_pos, 1, true);
    }
#undef CTRL
    printf("Controls summary: %d/%d PASSED\n", pass, total);
    return pass == total;
}

/* ── Main ────────────────────────────────────────────────────────────── */

static void print_prof_block(const BinderProg *P, const char *title, const ProfAcc *pr, double wall_ms) {
    double s_setup = (double)pr->ns_setup / 1e6;
    double s_disp  = (double)pr->ns_dispatch / 1e6;
    double s_jplan = (double)pr->ns_join_plan / 1e6;
    double s_jpm   = (double)pr->ns_join_pm / 1e6;
    double s_f_fo  = (double)pr->ns_fire_new[RCLS_FO] / 1e6;
    double s_f_ap  = (double)pr->ns_fire_new[RCLS_HO_APPLY] / 1e6;
    double s_f_tx  = (double)pr->ns_fire_new[RCLS_HO_TEXT] / 1e6;
    double s_f_nop = (double)pr->ns_fire_noop / 1e6;
    double s_f_ref = (double)pr->ns_fire_refused / 1e6;
    double s_dup   = (double)pr->ns_dup_drop / 1e6;
    double s_idx   = (double)pr->ns_index_add / 1e6;
    double sum_ms  = s_setup + s_disp + s_jplan + s_jpm + s_f_fo + s_f_ap + s_f_tx + s_f_nop + s_f_ref + s_dup + s_idx;
    double denom   = sum_ms > 0.0 ? sum_ms : 1.0;

    double search_ms = s_disp + s_jplan + s_jpm + s_f_ref + s_f_nop + s_dup + s_idx + s_setup;
    double admit_ms  = s_f_fo + s_f_ap + s_f_tx;
    uint64_t admit_n = pr->fire_new_cnt[0] + pr->fire_new_cnt[1] + pr->fire_new_cnt[2];

    printf("\n==================== PROFILE: %s ====================\n", title);
    printf("Measured wall=%.2f ms | Sum of mutually-exclusive phases=%.2f ms (overhead=%.2f ms)\n",
           wall_ms, sum_ms, sum_ms - wall_ms);
    printf("\n1. Additive Phase Breakdown (mutually exclusive):\n");
    printf("  %-42s %8s %6s  %s\n", "Phase", "ms", "%", "Counts / Rate");
    printf("  -----------------------------------------------------------------------------------------------------\n");
    printf("  %-42s %8.2f %5.1f%%  (initial row tr_fire + index)\n", "A0. Setup (initial rows)", s_setup, 100.0 * s_setup / denom);
    printf("  %-42s %8.2f %5.1f%%  wake=%" PRIu64 " (root pm ok=%" PRIu64 ", fail=%" PRIu64 " [%.1f%% fail])\n",
           "A1. Row dispatch + root pre_match", s_disp, 100.0 * s_disp / denom,
           pr->wake_total, pr->wake_pm_ok, pr->wake_pm_fail,
           pr->wake_total ? 100.0 * (double)pr->wake_pm_fail / (double)pr->wake_total : 0.0);
    printf("  %-42s %8.2f %5.1f%%  calls=%" PRIu64 " inst=%" PRIu64 " hidx=%" PRIu64 " (empty=%" PRIu64 ") scans=%" PRIu64 "\n",
           "A2. Join leg planning + inst_if_bound+hidx", s_jplan, 100.0 * s_jplan / denom,
           pr->join_calls, pr->inst_calls, pr->hidx_probes, pr->hidx_empty, pr->scan_fallbacks);
    printf("  %-42s %8.2f %5.1f%%  cands=%" PRIu64 " (dead=%" PRIu64 ", pm ok=%" PRIu64 ", fail=%" PRIu64 ")\n",
           "A3. Partner-leg candidate pre_match", s_jpm, 100.0 * s_jpm / denom,
           pr->join_cands, pr->join_dead_skips, pr->join_pm_ok, pr->join_pm_fail);
    printf("  %-42s %8.2f %5.1f%%  n=%" PRIu64 " (%.2f us/call; guard /= or lam mismatch)\n",
           "A4. tr_fire_ext REFUSED", s_f_ref, 100.0 * s_f_ref / denom,
           pr->fire_refused_cnt, pr->fire_refused_cnt ? 1e3 * s_f_ref / (double)pr->fire_refused_cnt : 0.0);
    printf("  %-42s %8.2f %5.1f%%  n=%" PRIu64 " (%.2f us/call; all made rows already in set)\n",
           "A5. tr_fire_ext ADMITTED NO-OP", s_f_nop, 100.0 * s_f_nop / denom,
           pr->fire_noop_cnt, pr->fire_noop_cnt ? 1e3 * s_f_nop / (double)pr->fire_noop_cnt : 0.0);
    printf("  %-42s %8.2f %5.1f%%  drops=%" PRIu64 " (extra tr_fire take on dup made rows)\n",
           "A6. Set-store duplicate drop (sc_drop_dup)", s_dup, 100.0 * s_dup / denom, pr->dup_drops);
    printf("  %-42s %8.2f %5.1f%%  added=%" PRIu64 " (3 hash indexes + worklist)\n",
           "A7. Hash-index insert (sc_add_row)", s_idx, 100.0 * s_idx / denom, pr->rows_added);
    printf("  -----------------------------------------------------------------------------------------------------\n");
    printf("  %-42s %8.2f %5.1f%%  [SEMI-NAIVE SEARCH + SET-STORE + WASTED FIRES]\n",
           "SUBTOTAL A (Semi-naive search + harness)", search_ms, 100.0 * search_ms / denom);
    printf("  -----------------------------------------------------------------------------------------------------\n");
    printf("  %-42s %8.2f %5.1f%%  n=%" PRIu64 " (%.2f us/firing)\n",
           "B1. tr_fire_ext ADMITTED NEW [First-Order]", s_f_fo, 100.0 * s_f_fo / denom,
           pr->fire_new_cnt[RCLS_FO], pr->fire_new_cnt[RCLS_FO] ? 1e3 * s_f_fo / (double)pr->fire_new_cnt[RCLS_FO] : 0.0);
    printf("  %-42s %8.2f %5.1f%%  n=%" PRIu64 " (%.2f us/firing)\n",
           "B2. tr_fire_ext ADMITTED NEW [Binder/@apply]", s_f_ap, 100.0 * s_f_ap / denom,
           pr->fire_new_cnt[RCLS_HO_APPLY], pr->fire_new_cnt[RCLS_HO_APPLY] ? 1e3 * s_f_ap / (double)pr->fire_new_cnt[RCLS_HO_APPLY] : 0.0);
    printf("  %-42s %8.2f %5.1f%%  n=%" PRIu64 " (%.2f us/firing)\n",
           "B3. tr_fire_ext ADMITTED NEW [@text/lift]", s_f_tx, 100.0 * s_f_tx / denom,
           pr->fire_new_cnt[RCLS_HO_TEXT], pr->fire_new_cnt[RCLS_HO_TEXT] ? 1e3 * s_f_tx / (double)pr->fire_new_cnt[RCLS_HO_TEXT] : 0.0);
    printf("  -----------------------------------------------------------------------------------------------------\n");
    printf("  %-42s %8.2f %5.1f%%  n=%" PRIu64 " (%.2f us/admitted firing)\n",
           "SUBTOTAL B (Useful tr_fire_ext steps)", admit_ms, 100.0 * admit_ms / denom,
           admit_n, admit_n ? 1e3 * admit_ms / (double)admit_n : 0.0);

    printf("\n2. Breakdown by Kernel Rule Category:\n");
    printf("  %-26s %5s %7s %7s %5s %8s %8s %6s %7s\n",
           "Category", "Rules", "Fired", "Refus", "Noop", "JoinCnd", "FireMs", "%Fire", "us/Fir");
    printf("  -----------------------------------------------------------------------------------------------------\n");
    double tot_cat_ms = 0;
    for (size_t ri = 0; ri < P->nrules; ri++) tot_cat_ms += (double)pr->r_fire_ns[ri] / 1e6;
    if (tot_cat_ms <= 0.0) tot_cat_ms = 1.0;
    for (int c = 0; c < RCAT_COUNT; c++) {
        size_t nr = 0;
        uint64_t cf = 0, cr = 0, cn = 0, cj = 0, cns = 0;
        for (size_t ri = 0; ri < P->nrules; ri++) {
            if (P->meta[ri].cat != c) continue;
            nr++;
            cf += pr->r_fired[ri];
            cr += pr->r_refused[ri];
            cn += pr->r_noop[ri];
            cj += pr->r_join_cands[ri];
            cns += pr->r_fire_ns[ri];
        }
        double cms = (double)cns / 1e6;
        printf("  %-26s %5zu %7" PRIu64 " %7" PRIu64 " %5" PRIu64 " %8" PRIu64 " %8.2f %5.1f%% %7.2f\n",
               RCAT_NAMES[c], nr, cf, cr, cn, cj, cms, 100.0 * cms / tot_cat_ms,
               cf ? 1e3 * cms / (double)cf : 0.0);
    }

    /* Top 12 hottest individual rules by fire_ns */
    size_t *ord = xrealloc(NULL, P->nrules * sizeof *ord);
    for (size_t i = 0; i < P->nrules; i++) ord[i] = i;
    for (size_t i = 0; i < P->nrules && i < 12; i++) {
        size_t best = i;
        for (size_t j = i + 1; j < P->nrules; j++)
            if (pr->r_fire_ns[ord[j]] > pr->r_fire_ns[ord[best]]) best = j;
        size_t tmp = ord[i]; ord[i] = ord[best]; ord[best] = tmp;
    }
    printf("\n3. Top 12 Individual Rules by tr_fire_ext Time:\n");
    printf("  %-26s %-6s %7s %7s %5s %8s %8s %7s\n",
           "Rule", "Class", "Fired", "Refus", "Noop", "JoinCnd", "FireMs", "us/Try");
    static const char *const CLS_S[3] = {"FO", "HO/ap", "HO/tx"};
    for (size_t i = 0; i < P->nrules && i < 12; i++) {
        size_t ri = ord[i];
        if (pr->r_fire_ns[ri] == 0) break;
        double ms = (double)pr->r_fire_ns[ri] / 1e6;
        printf("  %-26s %-6s %7" PRIu64 " %7" PRIu64 " %5" PRIu64 " %8" PRIu64 " %8.2f %7.2f\n",
               P->meta[ri].name, CLS_S[P->meta[ri].bclass],
               pr->r_fired[ri], pr->r_refused[ri], pr->r_noop[ri], pr->r_join_cands[ri],
               ms, pr->r_tried[ri] ? 1e3 * ms / (double)pr->r_tried[ri] : 0.0);
    }

    /* Top 10 individual rules by join_cands */
    for (size_t i = 0; i < P->nrules; i++) ord[i] = i;
    for (size_t i = 0; i < P->nrules && i < 10; i++) {
        size_t best = i;
        for (size_t j = i + 1; j < P->nrules; j++)
            if (pr->r_join_cands[ord[j]] > pr->r_join_cands[ord[best]]) best = j;
        size_t tmp = ord[i]; ord[i] = ord[best]; ord[best] = tmp;
    }
    printf("\n4. Top 10 Individual Rules by Partner-Leg Join Candidates:\n");
    for (size_t i = 0; i < P->nrules && i < 10; i++) {
        size_t ri = ord[i];
        if (pr->r_join_cands[ri] == 0) break;
        printf("  %-26s join_cands=%8" PRIu64 "  fired=%6" PRIu64 "  refused=%6" PRIu64 "  (%.1f cands/fire)\n",
               P->meta[ri].name, pr->r_join_cands[ri], pr->r_fired[ri], pr->r_refused[ri],
               pr->r_fired[ri] ? (double)pr->r_join_cands[ri] / (double)pr->r_fired[ri] : (double)pr->r_join_cands[ri]);
    }
    free(ord);
}

static const char *DEFAULT_FILES[] = {
    "examples/tcalc_hotg_checked_source.mg",
    "tests/megalodon/verdict/checked-identity.mg",
    "tests/megalodon/verdict/transitive.mg",
    "tests/megalodon/verdict/budget.mg",
    "tests/megalodon/elab/sections_ok.mg",
    "tests/megalodon/elab/binders_ok.mg",
    "tests/megalodon/elab/tac_basic_ok.mg",
    "tests/megalodon/elab/tac_type_megaauto_ok.mg",
};

int main(int argc, char **argv) {
    const char *native_path = getenv("MG_NATIVE_TCALC");
    if (!native_path || !*native_path)
        native_path = "../../Mettapedia/examples/transform-proofs/binders/megalodon-conversion/native.tcalc";
    const char *kernel_path = getenv("MG_BINDER_KERNEL");
    if (!kernel_path || !*kernel_path)
        kernel_path = "tests/megalodon/megalodon_binder_kernel.tcalc";

    tr_backend backend = TR_BACKEND_C;
    bool verify_ref_all = false;
    bool verbose = false;
    bool controls_only = false;
    bool do_profile = false;
    const char *cli_files[64];
    int ncli = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--native") == 0 && i + 1 < argc) native_path = argv[++i];
        else if (strcmp(argv[i], "--kernel") == 0 && i + 1 < argc) kernel_path = argv[++i];
        else if (strcmp(argv[i], "--verify-ref-all") == 0) verify_ref_all = true;
        else if (strcmp(argv[i], "--verbose") == 0) verbose = true;
        else if (strcmp(argv[i], "--controls-only") == 0) controls_only = true;
        else if (strcmp(argv[i], "--profile") == 0) do_profile = true;
        else if (strcmp(argv[i], "--backend") == 0 && i + 1 < argc) {
            const char *b = argv[++i];
            backend = strcmp(b, "c") == 0 ? TR_BACKEND_C : strcmp(b, "x86") == 0 ? TR_BACKEND_X86
                    : strcmp(b, "checked") == 0 ? TR_BACKEND_CHECKED : strcmp(b, "vericore") == 0 ? TR_BACKEND_VERICORE
                    : (tr_backend)-1;
            if ((int)backend < 0) die("cli", 0, "unknown backend", b);
        } else if (ncli < 64) {
            cli_files[ncli++] = argv[i];
        }
    }

    uint64_t lp0 = now_ns();
    BinderProg P;
    prog_init(&P, native_path, kernel_path);
    ProgIndex I;
    prog_index_build(&I, &P);
    uint64_t lp1 = now_ns();

    printf("Loaded binder-native Megalodon kernel in %.2f ms:\n", (double)(lp1 - lp0) / 1e6);
    printf("  native.tcalc (verbatim):        %zu rules + %zu initial rows\n", P.nrules_native, P.ninit_rows);
    printf("  megalodon_binder_kernel.tcalc:  %zu rules\n", P.nrules_kernel);
    printf("  TOTAL rules:                    %zu (vs 2,437 first-order = %.1fx fewer rules)\n",
           P.nrules, 2437.0 / (double)P.nrules);

    bool all_ok = true;
    if (!do_profile) all_ok = run_all_controls(&P, &I, backend);
    if (controls_only) return all_ok ? 0 : 1;

    const char **files = ncli ? cli_files : DEFAULT_FILES;
    int nfiles = ncli ? ncli : (int)(sizeof(DEFAULT_FILES) / sizeof(DEFAULT_FILES[0]));

    printf("\n=== 8 Real .mg Files: Live Session & Isolated Per-Theorem Parity ===\n");
    printf("%-36s %4s %4s | %5s %6s %6s %5s %5s %6s %6s | %5s %7s %7s %6s %6s | %s\n",
           "File", "Decl", "Thms",
           "Live", "Deriv", "Fires", "Conv", "Kern", "FireMs", "WallMs",
           "Iso", "IsoDer", "IsoFir", "IFirMs", "IWalMs", "RefChk");
    printf("------------------------------------------------------------------------------------------------------------------------------------------------------------\n");

    uint64_t tot_decls = 0, tot_live_fir = 0, tot_live_conv = 0, tot_live_kern = 0;
    uint64_t tot_route[8] = {0};
    uint64_t tot_iso_fir = 0, tot_iso_conv = 0, tot_iso_kern = 0;
    size_t tot_live_der = 0, tot_iso_der = 0;
    uint32_t tot_thms = 0, tot_live_deps = 0, tot_iso_ok = 0;
    int live_files_ok = 0, ref_ok = 0, ref_n = 0;
    double tot_comp_ms = 0, tot_live_fire = 0, tot_live_wall = 0, tot_iso_fire = 0, tot_iso_wall = 0;
    double tot_live_enc = 0, tot_iso_enc = 0;
    MgCkStats tot_comp_thm = {0}, tot_comp_elab = {0};

    ProfAcc live_prof_all, iso_prof_all;
    prof_init(&live_prof_all, P.nrules);
    prof_init(&iso_prof_all, P.nrules);
    tr_term *lam_pool = NULL;
    size_t nlam_pool = 0, cap_lam_pool = 0;

    for (int i = 0; i < nfiles; i++) {
        /* Run exact runner.c tc_find_matches cross-check on the 4 smaller files by default (skipped in --profile). */
        bool do_ref = !do_profile && (verify_ref_all || (i < 4 && ncli == 0));
        FileReport r = bench_file(&P, &I, files[i], backend, do_ref, verbose,
                                  do_profile ? &live_prof_all : NULL,
                                  do_profile ? &iso_prof_all : NULL,
                                  do_profile ? &lam_pool : NULL, &nlam_pool, &cap_lam_pool);
        const char *short_name = strrchr(files[i], '/');
        short_name = short_name ? short_name + 1 : files[i];
        char live_s[16], iso_s[16], ref_s[24];
        snprintf(live_s, sizeof live_s, "%s%u/%u", r.live_ok ? "" : "!", r.live_deps_ok, r.nthms);
        snprintf(iso_s, sizeof iso_s, "%u/%u", r.iso_ok, r.nthms);
        if (r.ref_checked)
            snprintf(ref_s, sizeof ref_s, "%s(%.1fms)", r.ref_exact_match ? "EXACT" : "DIFF!", r.ref_wall_ms);
        else
            snprintf(ref_s, sizeof ref_s, "-");

        printf("%-36s %4" PRIu64 " %4u | %5s %6zu %6" PRIu64 " %5" PRIu64 " %5" PRIu64 " %6.2f %6.2f | %5s %7zu %7" PRIu64 " %6.2f %6.2f | %s\n",
               short_name, r.decls, r.nthms,
               live_s, r.live_derived, r.live_firings, r.live_conv, r.live_kern, r.live_fire_ms, r.live_wall_ms,
               iso_s, r.iso_derived_sum, r.iso_firings_sum, r.iso_fire_ms, r.iso_wall_ms, ref_s);

        tot_decls += r.decls;
        tot_thms += r.nthms;
        tot_comp_ms += r.comp_thm_ms;
        tot_comp_thm.calls += r.comp_thm_ck.calls;
        tot_comp_thm.rule_apps += r.comp_thm_ck.rule_apps;
        tot_comp_thm.sync_ns += r.comp_thm_ck.sync_ns;
        tot_comp_thm.encode_ns += r.comp_thm_ck.encode_ns;
        tot_comp_thm.module_ns += r.comp_thm_ck.module_ns;
        tot_comp_thm.decode_ns += r.comp_thm_ck.decode_ns;
        tot_comp_elab.calls += r.comp_elab_ck.calls;
        tot_comp_elab.rule_apps += r.comp_elab_ck.rule_apps;
        tot_comp_elab.sync_ns += r.comp_elab_ck.sync_ns;
        tot_comp_elab.encode_ns += r.comp_elab_ck.encode_ns;
        tot_comp_elab.module_ns += r.comp_elab_ck.module_ns;
        tot_comp_elab.decode_ns += r.comp_elab_ck.decode_ns;
        if (r.live_ok && r.live_deps_ok == r.nthms) live_files_ok++;
        tot_live_deps += r.live_deps_ok;
        tot_live_der += r.live_derived;
        tot_live_fir += r.live_firings;
        tot_live_conv += r.live_conv;
        tot_live_kern += r.live_kern;
        for (int k = 0; k < 8; k++) tot_route[k] += r.live_by_route[k];
        tot_live_fire += r.live_fire_ms;
        tot_live_wall += r.live_wall_ms;
        tot_live_enc += r.live_enc_ms;
        tot_iso_ok += r.iso_ok;
        tot_iso_der += r.iso_derived_sum;
        tot_iso_fir += r.iso_firings_sum;
        tot_iso_conv += r.iso_conv_sum;
        tot_iso_kern += r.iso_kern_sum;
        tot_iso_fire += r.iso_fire_ms;
        tot_iso_wall += r.iso_wall_ms;
        tot_iso_enc += r.iso_enc_ms;
        if (r.ref_checked) { ref_n++; if (r.ref_exact_match) ref_ok++; }
        if (!r.live_ok || r.live_deps_ok != r.nthms || r.iso_ok != r.nthms || (r.ref_checked && !r.ref_exact_match))
            all_ok = false;
    }

    printf("------------------------------------------------------------------------------------------------------------------------------------------------------------\n");
    printf("%-36s %4" PRIu64 " %4u | %2u/%-2u %6zu %6" PRIu64 " %5" PRIu64 " %5" PRIu64 " %6.2f %6.2f | %2u/%-2u %7zu %7" PRIu64 " %6.2f %6.2f | %d/%d\n",
           "TOTAL", tot_decls, tot_thms,
           tot_live_deps, tot_thms, tot_live_der, tot_live_fir, tot_live_conv, tot_live_kern, tot_live_fire, tot_live_wall,
           tot_iso_ok, tot_thms, tot_iso_der, tot_iso_fir, tot_iso_fire, tot_iso_wall, ref_ok, ref_n);
    printf("\nCompiled rulec oracle theorem-check total: %.3f ms (%.4f ms/thm across %u thms)\n",
           tot_comp_ms, tot_thms ? tot_comp_ms / tot_thms : 0.0, tot_thms);
    printf("Binder-native live session avg: %.3f ms/thm wall (%.3f ms/thm tr_fire_ext, %.1f derived atoms/thm)\n",
           tot_thms ? tot_live_wall / tot_thms : 0.0,
           tot_thms ? tot_live_fire / tot_thms : 0.0,
           tot_thms ? (double)tot_live_der / tot_thms : 0.0);
    printf("Binder-native isolated avg:     %.3f ms/thm wall (%.3f ms/thm tr_fire_ext, %.1f derived atoms/thm)\n",
           tot_thms ? tot_iso_wall / tot_thms : 0.0,
           tot_thms ? tot_iso_fire / tot_thms : 0.0,
           tot_thms ? (double)tot_iso_der / tot_thms : 0.0);
    printf("Decision routes (live): c=%" PRIu64 " x86=%" PRIu64 " checked(c+x86)=%" PRIu64 " vericore=%" PRIu64 "\n",
           tot_route[TR_DECISION_HOST] + tot_route[TR_DECISION_HOST_RESUME],
           tot_route[TR_DECISION_X86], tot_route[TR_DECISION_CHECKED], tot_route[TR_DECISION_VERICORE]);

    if (do_profile) {
        printf("\n==================== COMPILED rulec BASELINE (RC_COUNT) ====================\n");
        printf("53 theorem checks: calls=%" PRIu64 " rule_apps=%" PRIu64 " wall=%.3f ms | sync=%.3f enc=%.3f module=%.3f dec=%.3f ms | %.1f ns/rule_app\n",
               tot_comp_thm.calls, tot_comp_thm.rule_apps, tot_comp_ms,
               (double)tot_comp_thm.sync_ns / 1e6, (double)tot_comp_thm.encode_ns / 1e6,
               (double)tot_comp_thm.module_ns / 1e6, (double)tot_comp_thm.decode_ns / 1e6,
               tot_comp_thm.rule_apps ? (double)tot_comp_thm.module_ns / (double)tot_comp_thm.rule_apps : 0.0);
        printf("Full elab (all decls+tactics): calls=%" PRIu64 " rule_apps=%" PRIu64 " | sync=%.3f enc=%.3f module=%.3f dec=%.3f ms | %.1f ns/rule_app\n",
               tot_comp_elab.calls, tot_comp_elab.rule_apps,
               (double)tot_comp_elab.sync_ns / 1e6, (double)tot_comp_elab.encode_ns / 1e6,
               (double)tot_comp_elab.module_ns / 1e6, (double)tot_comp_elab.decode_ns / 1e6,
               tot_comp_elab.rule_apps ? (double)tot_comp_elab.module_ns / (double)tot_comp_elab.rule_apps : 0.0);
        printf("Binder-native encoding time: live=%.3f ms (all 173 items), iso=%.3f ms (53 thms)\n",
               tot_live_enc, tot_iso_enc);

        print_prof_block(&P, "LIVE SESSION (8 files, 149 decls + 24 assoc, 53 thms)", &live_prof_all, tot_live_wall);
        print_prof_block(&P, "ISOLATED PER-THEOREM (53 thms)", &iso_prof_all, tot_iso_wall);

        /* Micro-benchmark raw tr_beta_reduce on real (lam ...) terms from our 8 .mg files! */
        if (nlam_pool > 0) {
            /* Cold pass: fresh Skolem arg per iteration (forces real hash-cons substitution, no cache hit) */
            tr_term args_fresh[10];
            for (int k = 0; k < 10; k++) {
                char buf[32];
                snprintf(buf, sizeof buf, "bench_sk_%d", k);
                args_fresh[k] = mk2(P.C, P.c_fv, tr_const(P.C, buf));
            }
            volatile tr_term sink = 0;
            uint64_t b0 = now_ns();
            uint64_t nops = 0;
            for (int k = 0; k < 10; k++) {
                for (size_t i = 0; i < nlam_pool; i++) {
                    sink ^= tr_beta_reduce(P.C, lam_pool[i], &args_fresh[k], 1);
                    nops++;
                }
            }
            uint64_t b1 = now_ns();
            /* Warm pass: same arg repeated 200x (hash-cons table hit) */
            uint64_t w0 = now_ns();
            uint64_t wops = 0;
            for (int k = 0; k < 200; k++) {
                for (size_t i = 0; i < nlam_pool; i++) {
                    sink ^= tr_beta_reduce(P.C, lam_pool[i], &args_fresh[0], 1);
                    wops++;
                }
            }
            uint64_t w1 = now_ns();
            (void)sink;
            printf("\n==================== RAW BINDER FLOOR (tr_beta_reduce, no tr_fire_ext) ====================\n");
            printf("Real (lam ...) terms collected from 8 .mg files: %zu\n", nlam_pool);
            printf("  Fresh-arg tr_beta_reduce (%" PRIu64 " ops): %.3f ms total -> %.1f ns/opening (%.3f us/opening)\n",
                   nops, (double)(b1 - b0) / 1e6, (double)(b1 - b0) / (double)nops, (double)(b1 - b0) / (double)nops / 1e3);
            printf("  Warm-arg  tr_beta_reduce (%" PRIu64 " ops): %.3f ms total -> %.1f ns/opening (%.3f us/opening)\n",
                   wops, (double)(w1 - w0) / 1e6, (double)(w1 - w0) / (double)wops, (double)(w1 - w0) / (double)wops / 1e3);
            uint64_t ho_openings_iso = iso_prof_all.fire_new_cnt[RCLS_HO_APPLY];
            printf("  Extrapolated raw tr_beta_reduce for all %" PRIu64 " iso binder/@apply firings: %.3f ms (fresh) / %.3f ms (warm)\n",
                   ho_openings_iso,
                   (double)ho_openings_iso * ((double)(b1 - b0) / (double)nops) / 1e6,
                   (double)ho_openings_iso * ((double)(w1 - w0) / (double)wops) / 1e6);
        }
    }

    prof_free(&live_prof_all);
    prof_free(&iso_prof_all);
    free(lam_pool);
    printf("OVERALL STATUS: %s (live files %d/%d, live thm deps %u/%u, iso thms %u/%u, ref cross-check %d/%d)\n",
           all_ok ? "ALL PASSED" : "FAILED",
           live_files_ok, nfiles, tot_live_deps, tot_thms, tot_iso_ok, tot_thms, ref_ok, ref_n);
    return all_ok ? 0 : 1;
}
