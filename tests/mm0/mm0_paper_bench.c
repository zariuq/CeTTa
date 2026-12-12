/* Parked with rulec (2026-12-09): this kernel's modes no longer say export, so rulec emits none of the entry points this harness calls. */
/*
 * mm0_paper_bench.c - Dual compiled C11 + interpreted tcalc/reference harness
 * for the single-file declarative MM0 proof kernel (tests/mm0/mm0_paper.tcalc).
 *
 * Strictly syntactic .mmu S-expression reader (zero object-logic decisions in C,
 * zero hardcoded mm0p_SYM_* enum constants — every symbol is interned by spelling).
 *
 * Build (dual compiled + interpreted C11/x86-64/CHECKED, omitting tcalc_x86_ho_v2.S):
 *   gcc -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -I. -Inative/rule_components \
 *       -Iruntime/mm0_paper -I<tcalc/reference> tests/mm0/mm0_paper_bench.c \
 *       runtime/mm0_paper/mm0_paper_gen.o <ref_objs> -o runtime/mm0_paper/mm0-paper-bench
 *
 * Build (compiled-only with independent naive binder checks):
 *   gcc -std=c11 -O2 -Wall -Wextra -Wpedantic -Werror -DMM0P_COMPILED_ONLY \
 *       -DRC_CHECK_BINDERS -I. -Inative/rule_components -Iruntime/mm0_paper \
 *       tests/mm0/mm0_paper_bench.c runtime/mm0_paper/mm0_paper_gen_chk.o \
 *       -o runtime/mm0_paper/mm0-paper-bench-chk
 */
#define _XOPEN_SOURCE 700
#include <ctype.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "mm0_paper_gen.h"
#include "mm0_spec_parse.h"

#ifndef MM0P_COMPILED_ONLY
#include "tcalc_engine.h"
#include "tcalc_ref.h"
#endif

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static void die(const char *msg) {
    fprintf(stderr, "FATAL: %s\n", msg);
    exit(2);
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1u);
    if (!p) die("out of memory");
    return p;
}

static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1u, sz ? sz : 1u);
    if (!p) die("out of memory");
    return p;
}

static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n ? n : 1u);
    if (!q) die("out of memory");
    return q;
}

#ifndef MM0P_COMPILED_ONLY
static char *xstrndup(const char *s, size_t n) {
    char *r = (char *)xmalloc(n + 1u);
    memcpy(r, s, n);
    r[n] = '\0';
    return r;
}

static char *xstrdup(const char *s) { return xstrndup(s, strlen(s)); }
#endif

static char *read_entire_file(const char *path, size_t *len_out) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return NULL; }
    rewind(f);
    char *buf = (char *)xmalloc((size_t)sz + 1u);
    size_t got = fread(buf, 1u, (size_t)sz, f);
    fclose(f);
    buf[got] = '\0';
    *len_out = got;
    return buf;
}

#ifndef MM0P_COMPILED_ONLY
static uint64_t mix64(uint64_t x) {
    x ^= x >> 30; x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27; x *= UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}
#endif

/* =========================================================================
 * Part A. Interpreted tcalc/reference Semi-Naive MRV Fixpoint Driver
 *         (supports C11, x86-64, lockstep CHECKED, and tc_find_matches audit)
 * ========================================================================= */
#ifndef MM0P_COMPILED_ONLY

typedef struct FSx FSx;
struct FSx {
    bool is_list;
    char *atom;
    FSx **items;
    uint32_t n, cap;
};

static void fsx_free(FSx *x) {
    if (!x) return;
    free(x->atom);
    for (uint32_t i = 0; i < x->n; i++) fsx_free(x->items[i]);
    free(x->items);
    free(x);
}

static FSx *fsx_parse_one(const char *s, size_t len, size_t *p) {
    while (*p < len) {
        char c = s[*p];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') { (*p)++; continue; }
        if (c == ';') { while (*p < len && s[*p] != '\n') (*p)++; continue; }
        break;
    }
    if (*p >= len) return NULL;
    if (s[*p] == '(') {
        (*p)++;
        FSx *L = (FSx *)xcalloc(1u, sizeof *L);
        L->is_list = true;
        for (;;) {
            while (*p < len) {
                char c = s[*p];
                if (c == ' ' || c == '\t' || c == '\r' || c == '\n') { (*p)++; continue; }
                if (c == ';') { while (*p < len && s[*p] != '\n') (*p)++; continue; }
                break;
            }
            if (*p >= len) die("unterminated flat tcalc list");
            if (s[*p] == ')') { (*p)++; return L; }
            FSx *ch = fsx_parse_one(s, len, p);
            if (!ch) die("unexpected EOF in flat tcalc");
            if (L->n == L->cap) {
                L->cap = L->cap ? L->cap * 2u : 8u;
                L->items = (FSx **)xrealloc(L->items, L->cap * sizeof(FSx *));
            }
            L->items[L->n++] = ch;
        }
    }
    size_t st = *p;
    while (*p < len) {
        char c = s[*p];
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '(' || c == ')' || c == ';') break;
        (*p)++;
    }
    FSx *A = (FSx *)xcalloc(1u, sizeof *A);
    A->atom = xstrndup(s + st, *p - st);
    return A;
}

#define IR_MAX_LOCALS 64u
#define IR_MAX_TAKES  4u
#define IR_MAX_READS  24u
#define IR_MAX_MAKES  32u
#define IR_MAX_GUARDS 8u

typedef struct {
    char *names[IR_MAX_LOCALS];
    uint32_t n;
} LocTab;

static uint32_t loctab_get(LocTab *T, const char *nm) {
    for (uint32_t i = 0; i < T->n; i++)
        if (strcmp(T->names[i], nm) == 0) return i;
    if (T->n >= IR_MAX_LOCALS) die("too many locals in flat rule");
    T->names[T->n] = xstrdup(nm);
    return T->n++;
}

static void loctab_free(LocTab *T) {
    for (uint32_t i = 0; i < T->n; i++) free(T->names[i]);
    T->n = 0;
}

static tr_term fsx_to_tr(tr_ctx *ctx, const FSx *x, LocTab *lt) {
    if (!x->is_list) {
        const char *a = x->atom;
        if (a[0] == '$' && lt) return tr_local(ctx, loctab_get(lt, a));
        if (a[0] == '^' && isdigit((unsigned char)a[1]))
            return tr_bvar(ctx, (uint64_t)strtoull(a + 1, NULL, 10));
        return tr_const(ctx, a);
    }
    if (x->n == 0 || x->items[0]->is_list) die("bad flat term head");
    const char *hd = x->items[0]->atom;
    if (strcmp(hd, "lam") == 0 && x->n == 2)
        return tr_lam(ctx, fsx_to_tr(ctx, x->items[1], lt));
    uint32_t ar = x->n - 1u;
    uint32_t sym = tr_symbol(ctx, hd, ar);
    tr_term st_args[16];
    tr_term *args = ar <= 16u ? st_args : (tr_term *)xmalloc(ar * sizeof(tr_term));
    for (uint32_t i = 0; i < ar; i++) args[i] = fsx_to_tr(ctx, x->items[1u + i], lt);
    tr_term r = tr_app(ctx, sym, args);
    if (ar > 16u) free(args);
    return r;
}

typedef struct {
    char *name;
    uint32_t nlocals;
    tr_term takes[IR_MAX_TAKES]; uint32_t take_syms[IR_MAX_TAKES]; uint32_t ntakes;
    tr_term reads[IR_MAX_READS]; uint32_t read_syms[IR_MAX_READS]; uint32_t nreads;
    tr_term makes[IR_MAX_MAKES]; uint32_t nmakes;
    tr_guard guards[IR_MAX_GUARDS];
    tr_guard_ext guard_exts[IR_MAX_GUARDS];
    uint32_t nguards;
    bool has_apply, has_text, has_absent;
    tc_pat tc_takes[IR_MAX_TAKES];
    tc_pat tc_reads[IR_MAX_READS];
    tc_make_pat tc_makes[IR_MAX_MAKES];
} IRule;

typedef struct {
    uint32_t *rule_idx, *leg_idx;
    uint32_t count, cap;
} ITrig;

typedef struct {
    IRule *rules; uint32_t nrules, cap;
    tr_term *init_rows; uint32_t ninit, init_cap;
    ITrig *triggers; uint32_t max_sym;
    tc_rule *tc_rules;
    tc_program tc_prog;
    uint32_t sym_apply, sym_text;
} IProg;

static void scan_ho(const tr_ctx *ctx, tr_term t, bool *ha, bool *ht) {
    tr_kind k = tr_term_kind(ctx, t);
    if (k == TR_APP) {
        uint32_t s = tr_term_symbol(ctx, t);
        const char *nm = tr_symbol_name(ctx, s);
        if (nm && strcmp(nm, "@apply") == 0) *ha = true;
        if (nm && strcmp(nm, "@text") == 0) *ht = true;
        uint32_t ar = tr_term_arity(ctx, t);
        for (uint32_t i = 0; i < ar; i++) scan_ho(ctx, tr_term_arg(ctx, t, i), ha, ht);
    } else if (k == TR_LAM) {
        scan_ho(ctx, tr_term_arg(ctx, t, 0), ha, ht);
    }
}

static void iprog_add_trig(IProg *P, uint32_t sym, uint32_t ridx, uint32_t leg) {
    if (sym >= P->max_sym) {
        uint32_t old = P->max_sym, nw = sym + 128u;
        P->triggers = (ITrig *)xrealloc(P->triggers, nw * sizeof(ITrig));
        memset(P->triggers + old, 0, (nw - old) * sizeof(ITrig));
        P->max_sym = nw;
    }
    ITrig *T = &P->triggers[sym];
    if (T->count == T->cap) {
        T->cap = T->cap ? T->cap * 2u : 8u;
        T->rule_idx = (uint32_t *)xrealloc(T->rule_idx, T->cap * sizeof(uint32_t));
        T->leg_idx = (uint32_t *)xrealloc(T->leg_idx, T->cap * sizeof(uint32_t));
    }
    T->rule_idx[T->count] = ridx;
    T->leg_idx[T->count] = leg;
    T->count++;
}

static void iprog_load(tr_ctx *ctx, const char *path, IProg *P) {
    memset(P, 0, sizeof *P);
    P->sym_apply = tr_symbol(ctx, "@apply", 2u);
    P->sym_text = tr_symbol(ctx, "@text", 1u);
    size_t len = 0;
    char *src = read_entire_file(path, &len);
    if (!src) { fprintf(stderr, "Cannot read %s\n", path); exit(2); }
    size_t pos = 0;
    for (;;) {
        FSx *x = fsx_parse_one(src, len, &pos);
        if (!x) break;
        if (x->is_list && x->n >= 3 && !x->items[0]->is_list && strcmp(x->items[0]->atom, "rule") == 0) {
            if (P->nrules == P->cap) {
                P->cap = P->cap ? P->cap * 2u : 64u;
                P->rules = (IRule *)xrealloc(P->rules, P->cap * sizeof(IRule));
            }
            IRule *R = &P->rules[P->nrules];
            memset(R, 0, sizeof *R);
            R->name = xstrdup(x->items[1]->atom);
            LocTab lt = {0};
            for (uint32_t c = 2; c < x->n; c++) {
                FSx *cl = x->items[c];
                if (!cl->is_list || cl->n < 1 || cl->items[0]->is_list) die("bad clause");
                const char *kw = cl->items[0]->atom;
                if (strcmp(kw, "take") == 0) {
                    for (uint32_t k = 1; k < cl->n; k++) {
                        if (R->ntakes >= IR_MAX_TAKES) die("IR_MAX_TAKES exceeded");
                        tr_term t = fsx_to_tr(ctx, cl->items[k], &lt);
                        R->takes[R->ntakes] = t;
                        R->take_syms[R->ntakes] = tr_term_symbol(ctx, t);
                        R->tc_takes[R->ntakes] = (tc_pat){t, 0};
                        scan_ho(ctx, t, &R->has_apply, &R->has_text);
                        R->ntakes++;
                    }
                } else if (strcmp(kw, "read") == 0) {
                    for (uint32_t k = 1; k < cl->n; k++) {
                        if (R->nreads >= IR_MAX_READS) die("IR_MAX_READS exceeded");
                        tr_term t = fsx_to_tr(ctx, cl->items[k], &lt);
                        R->reads[R->nreads] = t;
                        R->read_syms[R->nreads] = tr_term_symbol(ctx, t);
                        R->tc_reads[R->nreads] = (tc_pat){t, 0};
                        scan_ho(ctx, t, &R->has_apply, &R->has_text);
                        R->nreads++;
                    }
                } else if (strcmp(kw, "make") == 0) {
                    for (uint32_t k = 1; k < cl->n; k++) {
                        if (R->nmakes >= IR_MAX_MAKES) die("IR_MAX_MAKES exceeded");
                        tr_term t = fsx_to_tr(ctx, cl->items[k], &lt);
                        R->makes[R->nmakes] = t;
                        R->tc_makes[R->nmakes] = (tc_make_pat){t, 0, 0};
                        scan_ho(ctx, t, &R->has_apply, &R->has_text);
                        R->nmakes++;
                    }
                } else if (strcmp(kw, "check") == 0) {
                    for (uint32_t k = 1; k < cl->n; k++) {
                        FSx *g = cl->items[k];
                        if (R->nguards >= IR_MAX_GUARDS) die("IR_MAX_GUARDS exceeded");
                        if (!g->is_list || g->n != 3 || strcmp(g->items[0]->atom, "/=") != 0)
                            die("unsupported check guard");
                        tr_term a = fsx_to_tr(ctx, g->items[1], &lt);
                        tr_term b = fsx_to_tr(ctx, g->items[2], &lt);
                        R->guards[R->nguards] = (tr_guard){.kind = TR_G_DIFFERENT, .a = a, .b = b};
                        R->guard_exts[R->nguards] = (tr_guard_ext){0};
                        R->nguards++;
                    }
                } else if (strcmp(kw, "absent") == 0) {
                    for (uint32_t k = 1; k < cl->n; k++) {
                        if (R->nguards >= IR_MAX_GUARDS) die("IR_MAX_GUARDS exceeded");
                        tr_term p = fsx_to_tr(ctx, cl->items[k], &lt);
                        R->guards[R->nguards] = (tr_guard){.kind = TR_G_NONE, .a = p, .b = TR_NONE};
                        R->guard_exts[R->nguards] = (tr_guard_ext){0};
                        R->has_absent = true;
                        R->nguards++;
                    }
                } else {
                    die("unknown flat rule clause");
                }
            }
            R->nlocals = lt.n;
            loctab_free(&lt);
            uint32_t ridx = P->nrules++;
            for (uint32_t i = 0; i < R->ntakes; i++) iprog_add_trig(P, R->take_syms[i], ridx, i);
            for (uint32_t i = 0; i < R->nreads; i++) iprog_add_trig(P, R->read_syms[i], ridx, R->ntakes + i);
        } else {
            tr_term row = fsx_to_tr(ctx, x, NULL);
            if (P->ninit == P->init_cap) {
                P->init_cap = P->init_cap ? P->init_cap * 2u : 8u;
                P->init_rows = (tr_term *)xrealloc(P->init_rows, P->init_cap * sizeof(tr_term));
            }
            P->init_rows[P->ninit++] = row;
        }
        fsx_free(x);
    }
    free(src);

    P->tc_rules = (tc_rule *)xcalloc(P->nrules, sizeof(tc_rule));
    for (uint32_t i = 0; i < P->nrules; i++) {
        IRule *R = &P->rules[i];
        P->tc_rules[i] = (tc_rule){
            .name = R->name,
            .locals = R->nlocals,
            .takes = R->ntakes ? R->tc_takes : NULL, .ntakes = R->ntakes,
            .reads = R->nreads ? R->tc_reads : NULL, .nreads = R->nreads,
            .makes = R->nmakes ? R->tc_makes : NULL, .nmakes = R->nmakes,
            .guards = R->nguards ? R->guards : NULL,
            .guard_exts = R->nguards ? R->guard_exts : NULL,
            .nguards = R->nguards
        };
    }
    P->tc_prog = (tc_program){P->tc_rules, P->nrules};
}

static void iprog_free(IProg *P) {
    for (uint32_t i = 0; i < P->nrules; i++) free(P->rules[i].name);
    free(P->rules);
    free(P->init_rows);
    for (uint32_t i = 0; i < P->max_sym; i++) {
        free(P->triggers[i].rule_idx);
        free(P->triggers[i].leg_idx);
    }
    free(P->triggers);
    free(P->tc_rules);
    memset(P, 0, sizeof *P);
}

/* Dirty-list secondary (sym, pos, arg) hash index for fast per-command reset */
#define IARG_BUCKETS 4096u
#define IARG_MASK    (IARG_BUCKETS - 1u)

typedef struct {
    tr_term *terms; tr_occ *occs;
    uint32_t count, cap;
} IBucket;

typedef struct {
    uint64_t key;
    tr_term term;
    tr_occ occ;
    uint32_t next;
} IArgEnt;

typedef struct {
    tr_term *keys; tr_occ *vals; uint32_t cap, count;
    uint32_t *dirty_k; uint32_t ndirty_k, dcap_k;
    IBucket *buckets; uint32_t nbuckets;
    uint32_t *dirty_b; uint32_t ndirty_b, dcap_b;
    uint32_t arg_head[IARG_BUCKETS];
    uint32_t *dirty_a; uint32_t ndirty_a, dcap_a;
    IArgEnt *arg_pool; uint32_t arg_pool_len, arg_pool_cap;
    tr_term *q_terms; tr_occ *q_occs; uint32_t q_head, q_tail, q_cap;
} IStoreIdx;

static void isidx_init(IStoreIdx *I) {
    memset(I, 0, sizeof *I);
    I->cap = 16384u;
    I->keys = (tr_term *)xmalloc(I->cap * sizeof(tr_term));
    I->vals = (tr_occ *)xcalloc(I->cap, sizeof(tr_occ));
    for (uint32_t i = 0; i < I->cap; i++) I->keys[i] = TR_NONE;
    I->arg_pool_cap = 4096u;
    I->arg_pool = (IArgEnt *)xmalloc(I->arg_pool_cap * sizeof(IArgEnt));
    I->arg_pool_len = 1u;
    I->q_cap = 1024u;
    I->q_terms = (tr_term *)xmalloc(I->q_cap * sizeof(tr_term));
    I->q_occs = (tr_occ *)xmalloc(I->q_cap * sizeof(tr_occ));
}

static void isidx_free(IStoreIdx *I) {
    free(I->keys); free(I->vals); free(I->dirty_k);
    for (uint32_t i = 0; i < I->nbuckets; i++) { free(I->buckets[i].terms); free(I->buckets[i].occs); }
    free(I->buckets); free(I->dirty_b);
    free(I->dirty_a); free(I->arg_pool);
    free(I->q_terms); free(I->q_occs);
    memset(I, 0, sizeof *I);
}

static void isidx_reset(IStoreIdx *I) {
    if (I->ndirty_k * 2u < I->cap) {
        for (uint32_t i = 0; i < I->ndirty_k; i++) {
            uint32_t s = I->dirty_k[i];
            I->keys[s] = TR_NONE; I->vals[s] = 0;
        }
    } else {
        for (uint32_t i = 0; i < I->cap; i++) { I->keys[i] = TR_NONE; I->vals[i] = 0; }
    }
    I->ndirty_k = 0; I->count = 0;
    for (uint32_t i = 0; i < I->ndirty_b; i++) I->buckets[I->dirty_b[i]].count = 0;
    I->ndirty_b = 0;
    for (uint32_t i = 0; i < I->ndirty_a; i++) I->arg_head[I->dirty_a[i]] = 0;
    I->ndirty_a = 0; I->arg_pool_len = 1u;
    I->q_head = 0; I->q_tail = 0;
}

static void isidx_grow_keys(IStoreIdx *I) {
    uint32_t oc = I->cap, nc = oc * 2u;
    tr_term *ok = I->keys, *nk = (tr_term *)xmalloc(nc * sizeof(tr_term));
    tr_occ *ov = I->vals, *nv = (tr_occ *)xcalloc(nc, sizeof(tr_occ));
    for (uint32_t i = 0; i < nc; i++) nk[i] = TR_NONE;
    uint32_t mask = nc - 1u;
    I->ndirty_k = 0;
    for (uint32_t i = 0; i < oc; i++) {
        if (ok[i] != TR_NONE && ov[i] != 0) {
            uint32_t sl = (uint32_t)mix64((uint64_t)ok[i]) & mask;
            while (nk[sl] != TR_NONE) sl = (sl + 1u) & mask;
            nk[sl] = ok[i]; nv[sl] = ov[i];
            if (I->ndirty_k == I->dcap_k) {
                I->dcap_k = I->dcap_k ? I->dcap_k * 2u : 256u;
                I->dirty_k = (uint32_t *)xrealloc(I->dirty_k, I->dcap_k * sizeof(uint32_t));
            }
            I->dirty_k[I->ndirty_k++] = sl;
        }
    }
    free(ok); free(ov);
    I->keys = nk; I->vals = nv; I->cap = nc;
}

static tr_occ isidx_get(const IStoreIdx *I, tr_term t) {
    uint32_t mask = I->cap - 1u;
    uint32_t sl = (uint32_t)mix64((uint64_t)t) & mask;
    while (I->keys[sl] != TR_NONE) {
        if (I->keys[sl] == t) return I->vals[sl];
        sl = (sl + 1u) & mask;
    }
    return 0;
}

static uint64_t iarg_key(uint32_t sym, uint32_t pos, tr_term arg) {
    return ((uint64_t)sym << 36) ^ ((uint64_t)pos << 32) ^ (uint64_t)arg;
}

static uint32_t iarg_slot(uint64_t k) { return (uint32_t)mix64(k) & IARG_MASK; }

static bool isidx_add(IStoreIdx *I, const tr_ctx *ctx, tr_term t, tr_occ occ, bool enq) {
    if ((I->count + 1u) * 2u >= I->cap) isidx_grow_keys(I);
    uint32_t mask = I->cap - 1u;
    uint32_t sl = (uint32_t)mix64((uint64_t)t) & mask;
    while (I->keys[sl] != TR_NONE) {
        if (I->keys[sl] == t) {
            if (I->vals[sl] != 0) return false;
            I->vals[sl] = occ;
            goto index_it;
        }
        sl = (sl + 1u) & mask;
    }
    I->keys[sl] = t; I->vals[sl] = occ; I->count++;
    if (I->ndirty_k == I->dcap_k) {
        I->dcap_k = I->dcap_k ? I->dcap_k * 2u : 256u;
        I->dirty_k = (uint32_t *)xrealloc(I->dirty_k, I->dcap_k * sizeof(uint32_t));
    }
    I->dirty_k[I->ndirty_k++] = sl;
index_it:
    if (tr_term_kind(ctx, t) == TR_APP) {
        uint32_t sym = tr_term_symbol(ctx, t);
        if (sym >= I->nbuckets) {
            uint32_t old = I->nbuckets, nw = sym + 128u;
            I->buckets = (IBucket *)xrealloc(I->buckets, nw * sizeof(IBucket));
            memset(I->buckets + old, 0, (nw - old) * sizeof(IBucket));
            I->nbuckets = nw;
        }
        IBucket *B = &I->buckets[sym];
        if (B->count == 0) {
            if (I->ndirty_b == I->dcap_b) {
                I->dcap_b = I->dcap_b ? I->dcap_b * 2u : 128u;
                I->dirty_b = (uint32_t *)xrealloc(I->dirty_b, I->dcap_b * sizeof(uint32_t));
            }
            I->dirty_b[I->ndirty_b++] = sym;
        }
        if (B->count == B->cap) {
            B->cap = B->cap ? B->cap * 2u : 16u;
            B->terms = (tr_term *)xrealloc(B->terms, B->cap * sizeof(tr_term));
            B->occs = (tr_occ *)xrealloc(B->occs, B->cap * sizeof(tr_occ));
        }
        B->terms[B->count] = t; B->occs[B->count] = occ; B->count++;
        uint32_t ar = tr_term_arity(ctx, t);
        uint32_t mpos = ar < 4u ? ar : 4u;
        for (uint32_t pos = 0; pos < mpos; pos++) {
            uint64_t ak = iarg_key(sym, pos, tr_term_arg(ctx, t, pos));
            uint32_t as = iarg_slot(ak);
            if (I->arg_head[as] == 0) {
                if (I->ndirty_a == I->dcap_a) {
                    I->dcap_a = I->dcap_a ? I->dcap_a * 2u : 256u;
                    I->dirty_a = (uint32_t *)xrealloc(I->dirty_a, I->dcap_a * sizeof(uint32_t));
                }
                I->dirty_a[I->ndirty_a++] = as;
            }
            if (I->arg_pool_len == I->arg_pool_cap) {
                I->arg_pool_cap *= 2u;
                I->arg_pool = (IArgEnt *)xrealloc(I->arg_pool, I->arg_pool_cap * sizeof(IArgEnt));
            }
            uint32_t eid = I->arg_pool_len++;
            I->arg_pool[eid] = (IArgEnt){ak, t, occ, I->arg_head[as]};
            I->arg_head[as] = eid;
        }
    }
    if (enq) {
        if (I->q_tail == I->q_cap) {
            I->q_cap *= 2u;
            I->q_terms = (tr_term *)xrealloc(I->q_terms, I->q_cap * sizeof(tr_term));
            I->q_occs = (tr_occ *)xrealloc(I->q_occs, I->q_cap * sizeof(tr_occ));
        }
        I->q_terms[I->q_tail] = t; I->q_occs[I->q_tail] = occ; I->q_tail++;
    }
    return true;
}

typedef struct {
    uint64_t attempts, firings, firings_fo, firings_apply, firings_text, firings_absent;
    uint64_t derived_atoms, fire_ns, ref_checks, ref_skipped, ref_mismatches;
    bool budget_hit;
} IStats;

static void istats_add(IStats *dst, const IStats *src) {
    dst->attempts += src->attempts; dst->firings += src->firings;
    dst->firings_fo += src->firings_fo; dst->firings_apply += src->firings_apply;
    dst->firings_text += src->firings_text; dst->firings_absent += src->firings_absent;
    dst->derived_atoms += src->derived_atoms; dst->fire_ns += src->fire_ns;
    dst->ref_checks += src->ref_checks; dst->ref_skipped += src->ref_skipped;
    dst->ref_mismatches += src->ref_mismatches;
}

static bool ipat_match(const tr_ctx *ctx, const IProg *P, tr_term pat, tr_term val,
                       tr_term *env, bool *bound) {
    tr_kind pk = tr_term_kind(ctx, pat);
    if (pk == TR_LOCAL) {
        uint32_t id = tr_term_index(ctx, pat);
        if (!bound[id]) { bound[id] = true; env[id] = val; return true; }
        return env[id] == val;
    }
    if (pk == TR_LAM) {
        if (tr_term_kind(ctx, val) != TR_LAM) return false;
        tr_term pb = tr_term_arg(ctx, pat, 0);
        if (tr_term_kind(ctx, pb) == TR_APP) {
            uint32_t ps = tr_term_symbol(ctx, pb);
            if (ps == P->sym_text)
                return ipat_match(ctx, P, tr_term_arg(ctx, pb, 0), tr_term_arg(ctx, val, 0), env, bound);
            if (ps == P->sym_apply) return true;
        }
        return true;
    }
    if (pk == TR_BVAR)
        return tr_term_kind(ctx, val) == TR_BVAR && tr_term_index(ctx, val) == tr_term_index(ctx, pat);
    if (pk == TR_APP) {
        uint32_t s = tr_term_symbol(ctx, pat);
        if (s == P->sym_apply || s == P->sym_text) return true;
        if (tr_term_kind(ctx, val) != TR_APP || tr_term_symbol(ctx, val) != s) return false;
        uint32_t ar = tr_term_arity(ctx, pat);
        for (uint32_t i = 0; i < ar; i++)
            if (!ipat_match(ctx, P, tr_term_arg(ctx, pat, i), tr_term_arg(ctx, val, i), env, bound))
                return false;
        return true;
    }
    return pat == val;
}

static tr_term iinst_preview(tr_ctx *ctx, const IProg *P, tr_term pat,
                             const tr_term *env, const bool *bound) {
    tr_kind pk = tr_term_kind(ctx, pat);
    if (pk == TR_LOCAL) {
        uint32_t id = tr_term_index(ctx, pat);
        return bound[id] ? env[id] : TR_NONE;
    }
    if (pk == TR_LAM) return TR_NONE;
    if (pk == TR_APP) {
        uint32_t s = tr_term_symbol(ctx, pat);
        if (s == P->sym_apply || s == P->sym_text) return TR_NONE;
        uint32_t ar = tr_term_arity(ctx, pat);
        if (ar == 0) return pat;
        tr_term st_a[16];
        tr_term *a = ar <= 16u ? st_a : (tr_term *)xmalloc(ar * sizeof(tr_term));
        bool ok = true;
        for (uint32_t i = 0; i < ar; i++) {
            a[i] = iinst_preview(ctx, P, tr_term_arg(ctx, pat, i), env, bound);
            if (a[i] == TR_NONE) { ok = false; break; }
        }
        tr_term r = ok ? tr_app(ctx, s, a) : TR_NONE;
        if (ar > 16u) free(a);
        return r;
    }
    return pat;
}

typedef struct {
    tr_ctx *ctx;
    tr_state *st;
    const IProg *P;
    IStoreIdx *idx;
    IStats *stats;
    const IRule *R;
    uint32_t nlegs;
    tr_occ occs[IR_MAX_TAKES + IR_MAX_READS];
    uint64_t step_firings, step_limit;
} IJoin;

static void itry_fire(IJoin *J, const tr_term *env, const bool *bound) {
    if (J->step_limit && J->step_firings >= J->step_limit) { J->stats->budget_hit = true; return; }
    const IRule *R = J->R;
    for (uint32_t g = 0; g < R->nguards; g++) {
        const tr_guard *gd = &R->guards[g];
        if (gd->kind == TR_G_DIFFERENT) {
            tr_term a = iinst_preview(J->ctx, J->P, gd->a, env, bound);
            tr_term b = iinst_preview(J->ctx, J->P, gd->b, env, bound);
            if (a != TR_NONE && b != TR_NONE && a == b) return;
        } else if (gd->kind == TR_G_NONE) {
            tr_term a = iinst_preview(J->ctx, J->P, gd->a, env, bound);
            if (a != TR_NONE && isidx_get(J->idx, a) != 0) return;
        }
    }
    if (R->ntakes == 0) {
        bool all_in = true;
        for (uint32_t m = 0; m < R->nmakes; m++) {
            tr_term mt = iinst_preview(J->ctx, J->P, R->makes[m], env, bound);
            if (mt == TR_NONE || isidx_get(J->idx, mt) == 0) { all_in = false; break; }
        }
        if (all_in) return;
    }
    tr_use takes[IR_MAX_TAKES], reads[IR_MAX_READS];
    for (uint32_t i = 0; i < R->ntakes; i++) {
        tr_term tmp = TR_NONE;
        if (!tr_present(J->st, J->occs[i], &tmp)) return;
        takes[i] = (tr_use){R->takes[i], J->occs[i]};
    }
    for (uint32_t i = 0; i < R->nreads; i++) {
        tr_term tmp = TR_NONE;
        if (!tr_present(J->st, J->occs[R->ntakes + i], &tmp)) return;
        reads[i] = (tr_use){R->reads[i], J->occs[R->ntakes + i]};
    }
    tr_make makes[IR_MAX_MAKES];
    for (uint32_t i = 0; i < R->nmakes; i++) makes[i] = (tr_make){R->makes[i], 0, 0};

    tr_firing f; memset(&f, 0, sizeof f);
    f.locals = R->nlocals;
    f.takes = R->ntakes ? takes : NULL; f.ntakes = R->ntakes;
    f.reads = R->nreads ? reads : NULL; f.nreads = R->nreads;
    f.makes = R->nmakes ? makes : NULL; f.nmakes = R->nmakes;
    f.guards = R->nguards ? R->guards : NULL; f.nguards = R->nguards;
    tr_firing_ext ext; memset(&ext, 0, sizeof ext);
    ext.guards = R->nguards ? R->guard_exts : NULL;
    tr_occ made_o[IR_MAX_MAKES];
    tr_result res; memset(&res, 0, sizeof res); res.made = made_o;

    J->stats->attempts++;
    uint64_t t0 = now_ns();
    tr_verdict v = tr_fire_ext(J->st, &f, &ext, &res);
    J->stats->fire_ns += now_ns() - t0;

    if (v == TR_ADMITTED) {
        J->step_firings++;
        J->stats->firings++;
        if (R->has_text) J->stats->firings_text++;
        else if (R->has_apply) J->stats->firings_apply++;
        else J->stats->firings_fo++;
        if (R->has_absent) J->stats->firings_absent++;
        for (uint32_t m = 0; m < R->nmakes; m++) {
            tr_term lbl = TR_NONE;
            if (tr_present(J->st, made_o[m], &lbl)) {
                if (isidx_add(J->idx, J->ctx, lbl, made_o[m], true)) {
                    J->stats->derived_atoms++;
                } else {
                    tr_use du = {lbl, made_o[m]};
                    tr_firing df; memset(&df, 0, sizeof df);
                    df.takes = &du; df.ntakes = 1;
                    tr_firing_ext de; memset(&de, 0, sizeof de);
                    tr_result dr; memset(&dr, 0, sizeof dr);
                    (void)tr_fire_ext(J->st, &df, &de, &dr);
                }
            }
        }
    }
}

static void ijoin_rec(IJoin *J, uint64_t done_mask, const tr_term *env_in, const bool *bound_in) {
    if (J->step_limit && J->step_firings >= J->step_limit) { J->stats->budget_hit = true; return; }
    const IRule *R = J->R;
    int pick_leg = -1, pick_pos = -1;
    uint64_t pick_key = 0;
    uint32_t pick_cnt = UINT32_MAX;
    for (uint32_t leg = 0; leg < J->nlegs; leg++) {
        if (done_mask & (1ull << leg)) continue;
        tr_term pat = leg < R->ntakes ? R->takes[leg] : R->reads[leg - R->ntakes];
        uint32_t sym = leg < R->ntakes ? R->take_syms[leg] : R->read_syms[leg - R->ntakes];
        tr_term gp = iinst_preview(J->ctx, J->P, pat, env_in, bound_in);
        if (gp != TR_NONE) {
            tr_occ occ = isidx_get(J->idx, gp);
            if (occ == 0) return;
            J->occs[leg] = occ;
            done_mask |= (1ull << leg);
            continue;
        }
        if (sym >= J->idx->nbuckets || J->idx->buckets[sym].count == 0) return;
        uint32_t best_cnt = J->idx->buckets[sym].count;
        int best_pos = -1;
        uint64_t best_key = 0;
        uint32_t ar = tr_term_arity(J->ctx, pat);
        uint32_t mpos = ar < 4u ? ar : 4u;
        for (int pos = (int)mpos - 1; pos >= 0; pos--) {
            tr_term gv = iinst_preview(J->ctx, J->P, tr_term_arg(J->ctx, pat, (uint32_t)pos), env_in, bound_in);
            if (gv != TR_NONE) {
                uint64_t ak = iarg_key(sym, (uint32_t)pos, gv);
                uint32_t c = 0;
                uint32_t cap = best_cnt < pick_cnt ? best_cnt : pick_cnt;
                for (uint32_t eid = J->idx->arg_head[iarg_slot(ak)]; eid && c < cap; eid = J->idx->arg_pool[eid].next)
                    if (J->idx->arg_pool[eid].key == ak) c++;
                if (c < cap) { best_cnt = c; best_pos = pos; best_key = ak; if (c == 0u) return; if (c == 1u) break; }
            }
        }
        if (best_cnt == 0u) return;
        if (best_cnt < pick_cnt) {
            pick_cnt = best_cnt; pick_leg = (int)leg; pick_pos = best_pos; pick_key = best_key;
        }
    }
    if (pick_leg < 0) { itry_fire(J, env_in, bound_in); return; }
    uint32_t leg = (uint32_t)pick_leg;
    tr_term pat = leg < R->ntakes ? R->takes[leg] : R->reads[leg - R->ntakes];
    uint32_t sym = leg < R->ntakes ? R->take_syms[leg] : R->read_syms[leg - R->ntakes];
    uint32_t cnt = pick_cnt;
    tr_term st_t[64]; tr_occ st_o[64];
    tr_term *ts = cnt <= 64u ? st_t : (tr_term *)xmalloc(cnt * sizeof(tr_term));
    tr_occ *os = cnt <= 64u ? st_o : (tr_occ *)xmalloc(cnt * sizeof(tr_occ));
    if (pick_pos >= 0) {
        uint32_t wi = 0;
        for (uint32_t eid = J->idx->arg_head[iarg_slot(pick_key)]; eid; eid = J->idx->arg_pool[eid].next) {
            if (J->idx->arg_pool[eid].key == pick_key) {
                ts[wi] = J->idx->arg_pool[eid].term;
                os[wi] = J->idx->arg_pool[eid].occ;
                wi++;
            }
        }
        cnt = wi;
    } else {
        memcpy(ts, J->idx->buckets[sym].terms, cnt * sizeof(tr_term));
        memcpy(os, J->idx->buckets[sym].occs, cnt * sizeof(tr_occ));
    }
    uint64_t next_mask = done_mask | (1ull << leg);
    for (uint32_t i = 0; i < cnt; i++) {
        tr_term live = TR_NONE;
        if (!tr_present(J->st, os[i], &live)) continue;
        tr_term env[IR_MAX_LOCALS]; bool bnd[IR_MAX_LOCALS];
        memcpy(env, env_in, R->nlocals * sizeof(tr_term));
        memcpy(bnd, bound_in, R->nlocals * sizeof(bool));
        if (ipat_match(J->ctx, J->P, pat, ts[i], env, bnd)) {
            J->occs[leg] = os[i];
            ijoin_rec(J, next_mask, env, bnd);
        }
    }
    if (cnt > 64u) { free(ts); free(os); }
}

static void iseed_row(tr_state *st, IStoreIdx *idx, tr_term row, bool enq) {
    if (isidx_get(idx, row) != 0) return;
    tr_make mk = {row, 0, 0};
    tr_firing f; memset(&f, 0, sizeof f); f.makes = &mk; f.nmakes = 1;
    tr_firing_ext ext; memset(&ext, 0, sizeof ext);
    tr_occ mo = 0;
    tr_result res; memset(&res, 0, sizeof res); res.made = &mo;
    if (tr_fire_ext(st, &f, &ext, &res) != TR_ADMITTED) die("iseed_row failed");
    tr_term lbl = TR_NONE;
    if (tr_present(st, mo, &lbl)) isidx_add(idx, tr_state_ctx(st), lbl, mo, enq);
}

static void irun_fixpoint(tr_state *st, const IProg *P, IStoreIdx *idx, IStats *stats, uint64_t limit) {
    tr_ctx *ctx = tr_state_ctx(st);
    uint64_t sf = 0;
    while (idx->q_head < idx->q_tail) {
        if (limit && sf >= limit) { stats->budget_hit = true; break; }
        tr_term row = idx->q_terms[idx->q_head];
        tr_occ occ = idx->q_occs[idx->q_head];
        idx->q_head++;
        tr_term live = TR_NONE;
        if (!tr_present(st, occ, &live)) continue;
        if (tr_term_kind(ctx, row) != TR_APP) continue;
        uint32_t sym = tr_term_symbol(ctx, row);
        if (sym >= P->max_sym) continue;
        const ITrig *T = &P->triggers[sym];
        for (uint32_t t = 0; t < T->count; t++) {
            if (!tr_present(st, occ, &live)) break;
            const IRule *R = &P->rules[T->rule_idx[t]];
            uint32_t leg = T->leg_idx[t];
            tr_term pat = leg < R->ntakes ? R->takes[leg] : R->reads[leg - R->ntakes];
            tr_term env[IR_MAX_LOCALS]; bool bnd[IR_MAX_LOCALS];
            memset(bnd, 0, R->nlocals * sizeof(bool));
            if (!ipat_match(ctx, P, pat, row, env, bnd)) continue;
            IJoin J = {ctx, st, P, idx, stats, R, R->ntakes + R->nreads, {0}, sf, limit};
            if (J.nlegs > 64u) die("rule exceeds 64 legs");
            J.occs[leg] = occ;
            ijoin_rec(&J, 1ull << leg, env, bnd);
            sf = J.step_firings;
        }
    }
}

static void iverify_ref(const tr_state *st, const IProg *P, const IStoreIdx *idx,
                        uint32_t max_atoms, IStats *stats) {
    if (max_atoms > 0u) {
        uint32_t live = 0;
        tr_term lbl = TR_NONE;
        for (tr_occ o = tr_next_present(st, 0, &lbl); o; o = tr_next_present(st, o, &lbl))
            if (++live > max_atoms) { stats->ref_skipped++; return; }
    }
    stats->ref_checks++;
    tc_match_list ml = {0};
    tc_find_matches(st, &P->tc_prog, &ml);
    for (size_t i = 0; i < ml.count; i++) {
        const tc_match *m = &ml.items[i];
        const IRule *R = &P->rules[m->rule_idx];
        bool any_new = R->ntakes > 0;
        for (size_t k = 0; k < m->nmakes && !any_new; k++) {
            tr_term lbl = TR_NONE;
            if (tr_present(m->next, m->made_ids[k], &lbl) && isidx_get(idx, lbl) == 0)
                any_new = true;
        }
        if (any_new) {
            stats->ref_mismatches++;
            fprintf(stderr, "REF MISMATCH: un-fired rule %s\n", R->name);
            break;
        }
    }
    tc_match_list_free(&ml);
}

typedef struct {
    tr_ctx *ctx;
    const IProg *P;
    tr_backend backend;
    bool verify_ref;
    uint32_t verify_ref_max;
    uint64_t step_limit;
    IStoreIdx sidx;
    IStats stats;
    /* Persistent append-only sealed theory rows (zero take rules in mm0_paper.tcalc) */
    tr_term *rows; uint32_t nrows, rcap;
    /* Symbol cache */
    uint32_t s_cons, s_b_bound, s_b_reg, s_hbind, s_ret, s_dbody, s_tdecl, s_tbody;
    uint32_t s_Var, s_TApp, s_CRefl, s_CSym, s_CTrans, s_CCong, s_CUnfold;
    uint32_t s_PHyp, s_PLet, s_PConv, s_PThm;
    uint32_t s_sort_def, s_sort_pure, s_sort_strict, s_sort_prov, s_sort_free;
    uint32_t s_term_args, s_term_ret, s_term_vis, s_def_body, s_thm_decl, s_thm_vis;
    uint32_t s_lpair, s_pub_inited, s_pub_at, s_pub_past, s_pub_link, s_pub_item;
    uint32_t s_spec_at, s_spec_past, s_ask_spec_eof, s_ok_spec_eof;
    uint32_t s_step_out;
    uint32_t s_cmd_begin, s_cmd_sort, s_cmd_term, s_cmd_def, s_cmd_def_local;
    uint32_t s_cmd_axiom, s_cmd_theorem, s_cmd_thm_local;
    uint32_t s_cmd_sp_sort, s_cmd_sp_term, s_cmd_sp_def_abs, s_cmd_sp_def;
    uint32_t s_cmd_sp_axiom, s_cmd_sp_theorem;
    tr_term t_nil, t_tt, t_ff, t_hnil, t_p0, t_ok;
} ISess;

static void isess_init(ISess *I, tr_ctx *ctx, const IProg *P, tr_backend bk,
                       bool vref, uint32_t vref_max, uint64_t slim) {
    memset(I, 0, sizeof *I);
    I->ctx = ctx; I->P = P; I->backend = bk;
    I->verify_ref = vref; I->verify_ref_max = vref_max; I->step_limit = slim;
    isidx_init(&I->sidx);
    I->s_cons = tr_symbol(ctx, "cons", 2u);
    I->s_lpair = tr_symbol(ctx, "lpair", 2u);
    I->s_b_bound = tr_symbol(ctx, "b-bound", 2u);
    I->s_b_reg = tr_symbol(ctx, "b-reg", 3u);
    I->s_hbind = tr_symbol(ctx, "hbind", 3u);
    I->s_ret = tr_symbol(ctx, "ret", 2u);
    I->s_dbody = tr_symbol(ctx, "dbody", 2u);
    I->s_tdecl = tr_symbol(ctx, "tdecl", 3u);
    I->s_tbody = tr_symbol(ctx, "tbody", 2u);
    I->s_Var = tr_symbol(ctx, "Var", 1u);
    I->s_TApp = tr_symbol(ctx, "TApp", 2u);
    I->s_CRefl = tr_symbol(ctx, "CRefl", 1u);
    I->s_CSym = tr_symbol(ctx, "CSym", 1u);
    I->s_CTrans = tr_symbol(ctx, "CTrans", 2u);
    I->s_CCong = tr_symbol(ctx, "CCong", 2u);
    I->s_CUnfold = tr_symbol(ctx, "CUnfold", 3u);
    I->s_PHyp = tr_symbol(ctx, "PHyp", 1u);
    I->s_PLet = tr_symbol(ctx, "PLet", 2u);
    I->s_PConv = tr_symbol(ctx, "PConv", 3u);
    I->s_PThm = tr_symbol(ctx, "PThm", 3u);
    I->s_sort_def = tr_symbol(ctx, "sort-def", 2u);
    I->s_sort_pure = tr_symbol(ctx, "sort-pure", 2u);
    I->s_sort_strict = tr_symbol(ctx, "sort-strict", 2u);
    I->s_sort_prov = tr_symbol(ctx, "sort-prov", 2u);
    I->s_sort_free = tr_symbol(ctx, "sort-free", 2u);
    I->s_term_args = tr_symbol(ctx, "term-args", 2u);
    I->s_term_ret = tr_symbol(ctx, "term-ret", 2u);
    I->s_term_vis = tr_symbol(ctx, "term-vis", 2u);
    I->s_def_body = tr_symbol(ctx, "def-body", 2u);
    I->s_thm_decl = tr_symbol(ctx, "thm-decl", 2u);
    I->s_thm_vis = tr_symbol(ctx, "thm-vis", 2u);
    I->s_pub_inited = tr_symbol(ctx, "pub-inited", 2u);
    I->s_pub_at = tr_symbol(ctx, "pub-at", 2u);
    I->s_pub_past = tr_symbol(ctx, "pub-past", 2u);
    I->s_pub_link = tr_symbol(ctx, "pub-link", 2u);
    I->s_pub_item = tr_symbol(ctx, "pub-item", 2u);
    I->s_spec_at = tr_symbol(ctx, "spec-at", 2u);
    I->s_spec_past = tr_symbol(ctx, "spec-past", 2u);
    I->s_ask_spec_eof = tr_symbol(ctx, "ask-spec-eof", 1u);
    I->s_ok_spec_eof = tr_symbol(ctx, "ok-spec-eof", 1u);
    I->s_step_out = tr_symbol(ctx, "step-out", 2u);
    I->s_cmd_begin = tr_symbol(ctx, "cmd-mm0/begin", 1u);
    I->s_cmd_sort = tr_symbol(ctx, "cmd-mm0/sort", 3u);
    I->s_cmd_term = tr_symbol(ctx, "cmd-mm0/term", 4u);
    I->s_cmd_def = tr_symbol(ctx, "cmd-mm0/def", 5u);
    I->s_cmd_def_local = tr_symbol(ctx, "cmd-mm0/def-local", 4u);
    I->s_cmd_axiom = tr_symbol(ctx, "cmd-mm0/axiom", 3u);
    I->s_cmd_theorem = tr_symbol(ctx, "cmd-mm0/theorem", 4u);
    I->s_cmd_thm_local = tr_symbol(ctx, "cmd-mm0/thm-local", 3u);
    I->s_cmd_sp_sort = tr_symbol(ctx, "cmd-mm0/spec-sort", 3u);
    I->s_cmd_sp_term = tr_symbol(ctx, "cmd-mm0/spec-term", 4u);
    I->s_cmd_sp_def_abs = tr_symbol(ctx, "cmd-mm0/spec-def-abs", 4u);
    I->s_cmd_sp_def = tr_symbol(ctx, "cmd-mm0/spec-def", 5u);
    I->s_cmd_sp_axiom = tr_symbol(ctx, "cmd-mm0/spec-axiom", 3u);
    I->s_cmd_sp_theorem = tr_symbol(ctx, "cmd-mm0/spec-theorem", 3u);
    I->t_nil = tr_const(ctx, "nil");
    I->t_tt = tr_const(ctx, "tt");
    I->t_ff = tr_const(ctx, "ff");
    I->t_hnil = tr_const(ctx, "hnil");
    I->t_p0 = tr_const(ctx, "p0");
    I->t_ok = tr_const(ctx, "ok");
}

static void isess_free(ISess *I) {
    isidx_free(&I->sidx);
    free(I->rows);
}

static bool isess_is_store_sym(const ISess *I, uint32_t s) {
    return s == I->s_sort_def || s == I->s_sort_pure || s == I->s_sort_strict ||
           s == I->s_sort_prov || s == I->s_sort_free || s == I->s_term_args ||
           s == I->s_term_ret || s == I->s_term_vis || s == I->s_def_body ||
           s == I->s_thm_decl || s == I->s_thm_vis ||
           s == I->s_pub_inited || s == I->s_pub_at || s == I->s_pub_past ||
           s == I->s_pub_link || s == I->s_pub_item ||
           s == I->s_spec_at || s == I->s_spec_past;
}

static bool isess_query_eof(ISess *I, tr_term sp) {
    tr_state *st = tr_state_new(I->ctx);
    tr_state_set_backend(st, I->backend);
    isidx_reset(&I->sidx);
    for (uint32_t i = 0; i < I->P->ninit; i++) iseed_row(st, &I->sidx, I->P->init_rows[i], false);
    for (uint32_t i = 0; i < I->nrows; i++) iseed_row(st, &I->sidx, I->rows[i], false);
    tr_term ask = tr_app(I->ctx, I->s_ask_spec_eof, &sp);
    iseed_row(st, &I->sidx, ask, true);
    I->stats.budget_hit = false;
    irun_fixpoint(st, I->P, &I->sidx, &I->stats, I->step_limit);
    if (I->verify_ref && !I->stats.budget_hit)
        iverify_ref(st, I->P, &I->sidx, I->verify_ref_max, &I->stats);
    bool ok = (I->s_ok_spec_eof < I->sidx.nbuckets && I->sidx.buckets[I->s_ok_spec_eof].count > 0);
    tr_state_free(st);
    return ok;
}

static bool isess_run_cmd(ISess *I, tr_term cmd) {
    tr_state *st = tr_state_new(I->ctx);
    tr_state_set_backend(st, I->backend);
    isidx_reset(&I->sidx);
    for (uint32_t i = 0; i < I->P->ninit; i++) iseed_row(st, &I->sidx, I->P->init_rows[i], false);
    for (uint32_t i = 0; i < I->nrows; i++) iseed_row(st, &I->sidx, I->rows[i], false);
    iseed_row(st, &I->sidx, cmd, true);
    uint32_t q_start = I->sidx.q_tail;
    I->stats.budget_hit = false;
    irun_fixpoint(st, I->P, &I->sidx, &I->stats, I->step_limit);
    if (I->verify_ref && !I->stats.budget_hit)
        iverify_ref(st, I->P, &I->sidx, I->verify_ref_max, &I->stats);

    bool ok = (I->s_step_out < I->sidx.nbuckets && I->sidx.buckets[I->s_step_out].count > 0);
    if (ok) {
        /* Append newly-derived persistent store rows (all 11 store-maps are append-only). */
        for (uint32_t qi = q_start; qi < I->sidx.q_tail; qi++) {
            tr_term lbl = TR_NONE;
            if (tr_present(st, I->sidx.q_occs[qi], &lbl) &&
                tr_term_kind(I->ctx, lbl) == TR_APP &&
                isess_is_store_sym(I, tr_term_symbol(I->ctx, lbl))) {
                if (I->nrows == I->rcap) {
                    I->rcap = I->rcap ? I->rcap * 2u : 128u;
                    I->rows = (tr_term *)xrealloc(I->rows, I->rcap * sizeof(tr_term));
                }
                I->rows[I->nrows++] = lbl;
            }
        }
    }
    tr_state_free(st);
    return ok;
}
#endif /* !MM0P_COMPILED_ONLY */

/* =========================================================================
 * Part B. Dual Backend-Neutral Kernel Session (interns every symbol by name)
 * ========================================================================= */
typedef uint64_t MTerm;

typedef struct {
    bool is_interp, memo_off;
    uint64_t work_limit, step_count;
    uint64_t pub_idx, spec_idx;
    mm0p_Ctx C;
    TbTerm cs_nil, cs_tt, cs_ff, cs_hnil, cs_p0, cs_ok;
#ifndef MM0P_COMPILED_ONLY
    ISess I;
#endif
} Mm0Sess;

static void ms_init(Mm0Sess *S, bool is_interp, bool memo_off, uint64_t wl
#ifndef MM0P_COMPILED_ONLY
                    , tr_ctx *trc, const IProg *prog, tr_backend bk, bool vref, uint32_t vref_max
#endif
) {
    memset(S, 0, sizeof *S);
    S->is_interp = is_interp; S->memo_off = memo_off; S->work_limit = wl;
    if (!is_interp) {
        mm0p_init(&S->C, 8192u);
        if (memo_off) S->C.S.memo_mask = 0u;
        S->cs_nil = tb_sym_intern(&S->C.S, "nil");
        S->cs_tt = tb_sym_intern(&S->C.S, "tt");
        S->cs_ff = tb_sym_intern(&S->C.S, "ff");
        S->cs_hnil = tb_sym_intern(&S->C.S, "hnil");
        S->cs_p0 = tb_sym_intern(&S->C.S, "p0");
        S->cs_ok = tb_sym_intern(&S->C.S, "ok");
        if (!mm0p_act_cmd_mm0_begin(&S->C, S->cs_ok)) die("mm0/begin failed");
        S->C.S.work_limit = wl;
    } else {
#ifdef MM0P_COMPILED_ONLY
        die("built with -DMM0P_COMPILED_ONLY");
#else
        isess_init(&S->I, trc, prog, bk, vref, vref_max, 0u);
        tr_term a[1] = {S->I.t_ok};
        if (!isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_begin, a))) die("mm0/begin interp failed");
        S->I.step_limit = wl;
#endif
    }
}

static bool ms_budget_hit(const Mm0Sess *S) {
    if (!S->is_interp) return S->C.S.exhausted;
#ifndef MM0P_COMPILED_ONLY
    return S->I.stats.budget_hit;
#else
    return false;
#endif
}

static void ms_free(Mm0Sess *S) {
    if (!S->is_interp) mm0p_free(&S->C);
#ifndef MM0P_COMPILED_ONLY
    else isess_free(&S->I);
#endif
}

/* Prefix user symbols with "u_" so they can never collide with kernel constants. */
static MTerm m_usym(Mm0Sess *S, const char *raw) {
    char st_buf[128];
    size_t n = strlen(raw);
    char *buf = (n + 3u <= sizeof st_buf) ? st_buf : (char *)xmalloc(n + 3u);
    buf[0] = 'u'; buf[1] = '_';
    memcpy(buf + 2, raw, n + 1u);
    MTerm r;
    if (!S->is_interp) r = (MTerm)tb_sym_intern(&S->C.S, buf);
#ifndef MM0P_COMPILED_ONLY
    else r = (MTerm)tr_const(S->I.ctx, buf);
#else
    else r = 0;
#endif
    if (buf != st_buf) free(buf);
    return r;
}

static MTerm m_blank_sym(Mm0Sess *S, uint32_t id) {
    char buf[32];
    snprintf(buf, sizeof buf, "_#%u", id);
    if (!S->is_interp) return (MTerm)tb_sym_intern(&S->C.S, buf);
#ifndef MM0P_COMPILED_ONLY
    return (MTerm)tr_const(S->I.ctx, buf);
#else
    return 0;
#endif
}

static MTerm m_nil(Mm0Sess *S) {
#ifndef MM0P_COMPILED_ONLY
    return S->is_interp ? (MTerm)S->I.t_nil : (MTerm)S->cs_nil;
#else
    return (MTerm)S->cs_nil;
#endif
}
static MTerm m_hnil(Mm0Sess *S) {
#ifndef MM0P_COMPILED_ONLY
    return S->is_interp ? (MTerm)S->I.t_hnil : (MTerm)S->cs_hnil;
#else
    return (MTerm)S->cs_hnil;
#endif
}
static MTerm m_bool(Mm0Sess *S, bool b) {
#ifndef MM0P_COMPILED_ONLY
    return S->is_interp ? (MTerm)(b ? S->I.t_tt : S->I.t_ff) : (MTerm)(b ? S->cs_tt : S->cs_ff);
#else
    return (MTerm)(b ? S->cs_tt : S->cs_ff);
#endif
}
static MTerm m_pos(Mm0Sess *S, uint64_t idx) {
    if (idx == 0u) {
#ifndef MM0P_COMPILED_ONLY
        return S->is_interp ? (MTerm)S->I.t_p0 : (MTerm)S->cs_p0;
#else
        return (MTerm)S->cs_p0;
#endif
    }
    char buf[32];
    snprintf(buf, sizeof buf, "p_%" PRIu64, idx);
    if (!S->is_interp) return (MTerm)tb_sym_intern(&S->C.S, buf);
#ifndef MM0P_COMPILED_ONLY
    return (MTerm)tr_const(S->I.ctx, buf);
#else
    return 0;
#endif
}
static MTerm m_bvar(Mm0Sess *S, uint32_t db) {
#ifndef MM0P_COMPILED_ONLY
    return S->is_interp ? (MTerm)tr_bvar(S->I.ctx, (uint64_t)db) : (MTerm)TB_BVAR(db);
#else
    (void)S;
    return (MTerm)TB_BVAR(db);
#endif
}
static MTerm m_lam(Mm0Sess *S, MTerm body) {
#ifndef MM0P_COMPILED_ONLY
    return S->is_interp ? (MTerm)tr_lam(S->I.ctx, (tr_term)body) : (MTerm)tb_mk_lam(&S->C.S, (TbTerm)body);
#else
    return (MTerm)tb_mk_lam(&S->C.S, (TbTerm)body);
#endif
}

static MTerm m_mk1(Mm0Sess *S, uint16_t tag, uint32_t isym, MTerm a0) {
    (void)isym;
    if (!S->is_interp) return (MTerm)tb_mk1(&S->C.S, tag, (TbTerm)a0);
#ifndef MM0P_COMPILED_ONLY
    tr_term t0 = (tr_term)a0;
    return (MTerm)tr_app(S->I.ctx, isym, &t0);
#else
    return 0;
#endif
}
static MTerm m_mk2(Mm0Sess *S, uint16_t tag, uint32_t isym, MTerm a0, MTerm a1) {
    (void)isym;
    if (!S->is_interp) return (MTerm)tb_mk2(&S->C.S, tag, (TbTerm)a0, (TbTerm)a1);
#ifndef MM0P_COMPILED_ONLY
    tr_term ts[2] = {(tr_term)a0, (tr_term)a1};
    return (MTerm)tr_app(S->I.ctx, isym, ts);
#else
    return 0;
#endif
}
static MTerm m_mk3(Mm0Sess *S, uint16_t tag, uint32_t isym, MTerm a0, MTerm a1, MTerm a2) {
    (void)isym;
    if (!S->is_interp) return (MTerm)tb_mk3(&S->C.S, tag, (TbTerm)a0, (TbTerm)a1, (TbTerm)a2);
#ifndef MM0P_COMPILED_ONLY
    tr_term ts[3] = {(tr_term)a0, (tr_term)a1, (tr_term)a2};
    return (MTerm)tr_app(S->I.ctx, isym, ts);
#else
    return 0;
#endif
}

#ifndef MM0P_COMPILED_ONLY
#define ISYM(f) S->I.f
#else
#define ISYM(f) 0u
#endif

static MTerm m_cons(Mm0Sess *S, MTerm h, MTerm t) { return m_mk2(S, mm0p_TAG_cons_2, ISYM(s_cons), h, t); }
static MTerm m_lpair(Mm0Sess *S, MTerm a, MTerm b) { return m_mk2(S, mm0p_TAG_lpair_2, ISYM(s_lpair), a, b); }
static MTerm m_b_bound(Mm0Sess *S, MTerm v, MTerm s) { return m_mk2(S, mm0p_TAG_b_bound_2, ISYM(s_b_bound), v, s); }
static MTerm m_b_reg(Mm0Sess *S, MTerm v, MTerm s, MTerm ds) { return m_mk3(S, mm0p_TAG_b_reg_3, ISYM(s_b_reg), v, s, ds); }
static MTerm m_hbind(Mm0Sess *S, MTerm h, MTerm e, MTerm r) { return m_mk3(S, mm0p_TAG_hbind_3, ISYM(s_hbind), h, e, r); }
static MTerm m_ret(Mm0Sess *S, MTerm s, MTerm rd) { return m_mk2(S, mm0p_TAG_ret_2, ISYM(s_ret), s, rd); }
static MTerm m_dbody(Mm0Sess *S, MTerm dms, MTerm e) { return m_mk2(S, mm0p_TAG_dbody_2, ISYM(s_dbody), dms, e); }
static MTerm m_tdecl(Mm0Sess *S, MTerm bs, MTerm hs, MTerm c) { return m_mk3(S, mm0p_TAG_tdecl_3, ISYM(s_tdecl), bs, hs, c); }
static MTerm m_tbody(Mm0Sess *S, MTerm dms, MTerm pf) { return m_mk2(S, mm0p_TAG_tbody_2, ISYM(s_tbody), dms, pf); }
static MTerm m_Var(Mm0Sess *S, MTerm v) { return m_mk1(S, mm0p_TAG_Var_1, ISYM(s_Var), v); }
static MTerm m_TApp(Mm0Sess *S, MTerm c, MTerm as) { return m_mk2(S, mm0p_TAG_TApp_2, ISYM(s_TApp), c, as); }
static MTerm m_CRefl(Mm0Sess *S, MTerm e) { return m_mk1(S, mm0p_TAG_CRefl_1, ISYM(s_CRefl), e); }
static MTerm m_CSym(Mm0Sess *S, MTerm c) { return m_mk1(S, mm0p_TAG_CSym_1, ISYM(s_CSym), c); }
static MTerm m_CTrans(Mm0Sess *S, MTerm c1, MTerm c2) { return m_mk2(S, mm0p_TAG_CTrans_2, ISYM(s_CTrans), c1, c2); }
static MTerm m_CCong(Mm0Sess *S, MTerm c, MTerm cs) { return m_mk2(S, mm0p_TAG_CCong_2, ISYM(s_CCong), c, cs); }
static MTerm m_CUnfold(Mm0Sess *S, MTerm c, MTerm as, MTerm ds) { return m_mk3(S, mm0p_TAG_CUnfold_3, ISYM(s_CUnfold), c, as, ds); }
static MTerm m_PHyp(Mm0Sess *S, MTerm h) { return m_mk1(S, mm0p_TAG_PHyp_1, ISYM(s_PHyp), h); }
static MTerm m_PLet(Mm0Sess *S, MTerm p1, MTerm p2_lam) { return m_mk2(S, mm0p_TAG_PLet_2, ISYM(s_PLet), p1, p2_lam); }
static MTerm m_PConv(Mm0Sess *S, MTerm tgt, MTerm cw, MTerm p) { return m_mk3(S, mm0p_TAG_PConv_3, ISYM(s_PConv), tgt, cw, p); }
static MTerm m_PThm(Mm0Sess *S, MTerm t, MTerm as, MTerm ps) { return m_mk3(S, mm0p_TAG_PThm_3, ISYM(s_PThm), t, as, ps); }

static MTerm m_list(Mm0Sess *S, const MTerm *xs, uint32_t n) {
    MTerm r = m_nil(S);
    if (!xs || n == 0) return r;
    for (uint32_t i = n; i > 0; i--) r = m_cons(S, xs[i - 1u], r);
    return r;
}

static MTerm m_sflags(Mm0Sess *S, bool pure, bool strict, bool prov, bool is_free) {
    return m_lpair(S, m_lpair(S, m_bool(S, pure), m_bool(S, strict)),
                      m_lpair(S, m_bool(S, prov), m_bool(S, is_free)));
}

static bool ms_admit_sort(Mm0Sess *S, MTerm s, bool pure, bool strict, bool prov, bool is_free) {
    S->step_count++;
    MTerm step = m_lpair(S, m_pos(S, S->pub_idx), m_pos(S, S->pub_idx + 1u));
    MTerm fl = m_sflags(S, pure, strict, prov, is_free);
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_sort(&S->C, (TbTerm)step, (TbTerm)s, (TbTerm)fl);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[3] = {(tr_term)step, (tr_term)s, (tr_term)fl}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_sort, a)); }
#endif
    if (ok) S->pub_idx++;
    return ok;
}

static bool ms_admit_term(Mm0Sess *S, MTerm c, MTerm bs, MTerm ret_t) {
    S->step_count++;
    MTerm step = m_lpair(S, m_pos(S, S->pub_idx), m_pos(S, S->pub_idx + 1u));
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_term(&S->C, (TbTerm)step, (TbTerm)c, (TbTerm)bs, (TbTerm)ret_t);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[4] = {(tr_term)step, (tr_term)c, (tr_term)bs, (tr_term)ret_t}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_term, a)); }
#endif
    if (ok) S->pub_idx++;
    return ok;
}

static bool ms_admit_def(Mm0Sess *S, MTerm c, bool is_local, MTerm bs, MTerm ret_t, MTerm db) {
    S->step_count++;
    if (is_local) {
        if (!S->is_interp) return mm0p_act_cmd_mm0_def_local(&S->C, (TbTerm)c, (TbTerm)bs, (TbTerm)ret_t, (TbTerm)db);
#ifndef MM0P_COMPILED_ONLY
        tr_term a[4] = {(tr_term)c, (tr_term)bs, (tr_term)ret_t, (tr_term)db};
        return isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_def_local, a));
#else
        return false;
#endif
    }
    MTerm step = m_lpair(S, m_pos(S, S->pub_idx), m_pos(S, S->pub_idx + 1u));
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_def(&S->C, (TbTerm)step, (TbTerm)c, (TbTerm)bs, (TbTerm)ret_t, (TbTerm)db);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[5] = {(tr_term)step, (tr_term)c, (tr_term)bs, (tr_term)ret_t, (tr_term)db}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_def, a)); }
#endif
    if (ok) S->pub_idx++;
    return ok;
}

static bool ms_admit_axiom(Mm0Sess *S, MTerm t, MTerm td) {
    S->step_count++;
    MTerm step = m_lpair(S, m_pos(S, S->pub_idx), m_pos(S, S->pub_idx + 1u));
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_axiom(&S->C, (TbTerm)step, (TbTerm)t, (TbTerm)td);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[3] = {(tr_term)step, (tr_term)t, (tr_term)td}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_axiom, a)); }
#endif
    if (ok) S->pub_idx++;
    return ok;
}

static bool ms_admit_theorem(Mm0Sess *S, MTerm t, bool is_local, MTerm td, MTerm tb) {
    S->step_count++;
    if (is_local) {
        if (!S->is_interp) return mm0p_act_cmd_mm0_thm_local(&S->C, (TbTerm)t, (TbTerm)td, (TbTerm)tb);
#ifndef MM0P_COMPILED_ONLY
        tr_term a[3] = {(tr_term)t, (tr_term)td, (tr_term)tb};
        return isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_thm_local, a));
#else
        return false;
#endif
    }
    MTerm step = m_lpair(S, m_pos(S, S->pub_idx), m_pos(S, S->pub_idx + 1u));
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_theorem(&S->C, (TbTerm)step, (TbTerm)t, (TbTerm)td, (TbTerm)tb);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[4] = {(tr_term)step, (tr_term)t, (tr_term)td, (tr_term)tb}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_theorem, a)); }
#endif
    if (ok) S->pub_idx++;
    return ok;
}

static bool ms_spec_sort(Mm0Sess *S, MTerm s, bool pure, bool strict, bool prov, bool is_free) {
    S->step_count++;
    MTerm step = m_lpair(S, m_pos(S, S->spec_idx), m_pos(S, S->spec_idx + 1u));
    MTerm fl = m_sflags(S, pure, strict, prov, is_free);
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_spec_sort(&S->C, (TbTerm)step, (TbTerm)s, (TbTerm)fl);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[3] = {(tr_term)step, (tr_term)s, (tr_term)fl}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_sp_sort, a)); }
#endif
    if (ok) S->spec_idx++;
    return ok;
}
static bool ms_spec_term(Mm0Sess *S, MTerm c, MTerm bs, MTerm rt) {
    S->step_count++;
    MTerm step = m_lpair(S, m_pos(S, S->spec_idx), m_pos(S, S->spec_idx + 1u));
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_spec_term(&S->C, (TbTerm)step, (TbTerm)c, (TbTerm)bs, (TbTerm)rt);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[4] = {(tr_term)step, (tr_term)c, (tr_term)bs, (tr_term)rt}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_sp_term, a)); }
#endif
    if (ok) S->spec_idx++;
    return ok;
}
static bool ms_spec_def_abs(Mm0Sess *S, MTerm c, MTerm bs, MTerm rt) {
    S->step_count++;
    MTerm step = m_lpair(S, m_pos(S, S->spec_idx), m_pos(S, S->spec_idx + 1u));
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_spec_def_abs(&S->C, (TbTerm)step, (TbTerm)c, (TbTerm)bs, (TbTerm)rt);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[4] = {(tr_term)step, (tr_term)c, (tr_term)bs, (tr_term)rt}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_sp_def_abs, a)); }
#endif
    if (ok) S->spec_idx++;
    return ok;
}
static bool ms_spec_def(Mm0Sess *S, MTerm c, MTerm bs, MTerm rt, MTerm db) {
    S->step_count++;
    MTerm step = m_lpair(S, m_pos(S, S->spec_idx), m_pos(S, S->spec_idx + 1u));
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_spec_def(&S->C, (TbTerm)step, (TbTerm)c, (TbTerm)bs, (TbTerm)rt, (TbTerm)db);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[5] = {(tr_term)step, (tr_term)c, (tr_term)bs, (tr_term)rt, (tr_term)db}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_sp_def, a)); }
#endif
    if (ok) S->spec_idx++;
    return ok;
}
static bool ms_spec_axiom(Mm0Sess *S, MTerm t, MTerm td) {
    S->step_count++;
    MTerm step = m_lpair(S, m_pos(S, S->spec_idx), m_pos(S, S->spec_idx + 1u));
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_spec_axiom(&S->C, (TbTerm)step, (TbTerm)t, (TbTerm)td);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[3] = {(tr_term)step, (tr_term)t, (tr_term)td}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_sp_axiom, a)); }
#endif
    if (ok) S->spec_idx++;
    return ok;
}
static bool ms_spec_theorem(Mm0Sess *S, MTerm t, MTerm td) {
    S->step_count++;
    MTerm step = m_lpair(S, m_pos(S, S->spec_idx), m_pos(S, S->spec_idx + 1u));
    bool ok = false;
    if (!S->is_interp) ok = mm0p_act_cmd_mm0_spec_theorem(&S->C, (TbTerm)step, (TbTerm)t, (TbTerm)td);
#ifndef MM0P_COMPILED_ONLY
    else { tr_term a[3] = {(tr_term)step, (tr_term)t, (tr_term)td}; ok = isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_sp_theorem, a)); }
#endif
    if (ok) S->spec_idx++;
    return ok;
}
static bool ms_spec_eof(Mm0Sess *S) {
    S->step_count++;
    MTerm sp = m_pos(S, S->spec_idx);
    if (!S->is_interp) return mm0p_fn_ask_spec_eof(&S->C, (TbTerm)sp);
#ifndef MM0P_COMPILED_ONLY
    return isess_query_eof(&S->I, (tr_term)sp);
#else
    return false;
#endif
}

/* =========================================================================
 * Part C. Strictly Syntactic .mmu S-Expression Lexer, Parser & Scoper
 *         (Zero inference, typing, support, or FV decisions in C!)
 * ========================================================================= */
typedef enum { V_ACCEPT = 0, V_REFUSE = 1, V_PARSE = 2, V_INCOMPLETE = 3 } MVerdict;

static const char *verdict_str(MVerdict v) {
    switch (v) {
        case V_ACCEPT: return "accept";
        case V_REFUSE: return "refuse";
        case V_PARSE: return "parse";
        case V_INCOMPLETE: return "incomplete";
    }
    return "?";
}

/* Arena-allocated iterative S-expression tree (no stack overflow on deep inputs) */
typedef struct {
    bool is_list;
    bool is_kw;       /* starts with ':' */
    const char *ptr;  /* into source buffer */
    uint32_t len;
    uint32_t first;   /* index of first child, or 0 */
    uint32_t next;    /* index of next sibling, or 0 */
    uint32_t count;   /* number of children if is_list */
} SNode;

typedef struct {
    SNode *v;
    uint32_t n, cap;
} SArena;

static uint32_t sa_push(SArena *A, SNode nd) {
    if (A->n == A->cap) {
        A->cap = A->cap ? A->cap * 2u : 1024u;
        A->v = (SNode *)xrealloc(A->v, A->cap * sizeof(SNode));
    }
    A->v[A->n] = nd;
    return A->n++;
}

static bool is_id_start(unsigned char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}
static bool is_id_cont(unsigned char c) {
    return is_id_start(c) || (c >= '0' && c <= '9');
}

/* Strict MM0/MMU lexer: only 0x20 and 0x0a are whitespace; `--...\n` comments;
 * pure ASCII outside comments; identifiers [a-zA-Z_][a-zA-Z0-9_]*; keywords :[a-zA-Z]+. */
static bool mmu_parse_all(const char *src, size_t len, SArena *A,
                          uint32_t **roots_out, uint32_t *nroots_out,
                          char *err, size_t esz) {
    A->v = NULL; A->n = 0; A->cap = 0;
    sa_push(A, (SNode){0}); /* index 0 = null sentinel */

    uint32_t *roots = NULL, nroots = 0, rcap = 0;
    uint32_t *stk = NULL, *last_ch = NULL;
    uint32_t sp = 0, scap = 0;
    size_t p = 0;
    uint32_t line = 1u;

    while (p < len) {
        unsigned char c = (unsigned char)src[p];
        if (c == ' ') { p++; continue; }
        if (c == '\n') { line++; p++; continue; }
        if (c == '-' && p + 1u < len && src[p + 1u] == '-') {
            p += 2u;
            while (p < len && src[p] != '\n') p++;
            continue;
        }
        if (c == '(') {
            uint32_t idx = sa_push(A, (SNode){.is_list = true});
            if (sp == 0) {
                if (nroots == rcap) {
                    rcap = rcap ? rcap * 2u : 64u;
                    roots = (uint32_t *)xrealloc(roots, rcap * sizeof(uint32_t));
                }
                roots[nroots++] = idx;
            } else {
                uint32_t par = stk[sp - 1u];
                if (last_ch[sp - 1u] == 0) A->v[par].first = idx;
                else A->v[last_ch[sp - 1u]].next = idx;
                last_ch[sp - 1u] = idx;
                A->v[par].count++;
            }
            if (sp == scap) {
                scap = scap ? scap * 2u : 64u;
                stk = (uint32_t *)xrealloc(stk, scap * sizeof(uint32_t));
                last_ch = (uint32_t *)xrealloc(last_ch, scap * sizeof(uint32_t));
            }
            stk[sp] = idx; last_ch[sp] = 0; sp++;
            p++;
            continue;
        }
        if (c == ')') {
            if (sp == 0) {
                if (err) snprintf(err, esz, "unexpected ')' at line %u", line);
                goto fail;
            }
            sp--; p++;
            continue;
        }
        if (c == ':') {
            size_t st = p++;
            while (p < len && is_id_cont((unsigned char)src[p])) p++;
            if (p == st + 1u) {
                if (err) snprintf(err, esz, "bare ':' at line %u", line);
                goto fail;
            }
            if (p < len && src[p] != ' ' && src[p] != '\n' && src[p] != '(' && src[p] != ')' &&
                !(src[p] == '-' && p + 1u < len && src[p + 1u] == '-')) {
                if (err) snprintf(err, esz, "bad char after keyword at line %u", line);
                goto fail;
            }
            uint32_t idx = sa_push(A, (SNode){.is_list = false, .is_kw = true, .ptr = src + st, .len = (uint32_t)(p - st)});
            if (sp == 0) {
                if (err) snprintf(err, esz, "top-level atom at line %u", line);
                goto fail;
            }
            uint32_t par = stk[sp - 1u];
            if (last_ch[sp - 1u] == 0) A->v[par].first = idx;
            else A->v[last_ch[sp - 1u]].next = idx;
            last_ch[sp - 1u] = idx;
            A->v[par].count++;
            continue;
        }
        if (is_id_start(c)) {
            size_t st = p++;
            while (p < len && is_id_cont((unsigned char)src[p])) p++;
            if (p < len && src[p] != ' ' && src[p] != '\n' && src[p] != '(' && src[p] != ')' &&
                !(src[p] == '-' && p + 1u < len && src[p + 1u] == '-')) {
                if (err) snprintf(err, esz, "invalid identifier char 0x%02x at line %u", (unsigned char)src[p], line);
                goto fail;
            }
            uint32_t idx = sa_push(A, (SNode){.is_list = false, .is_kw = false, .ptr = src + st, .len = (uint32_t)(p - st)});
            if (sp == 0) {
                if (err) snprintf(err, esz, "top-level atom at line %u", line);
                goto fail;
            }
            uint32_t par = stk[sp - 1u];
            if (last_ch[sp - 1u] == 0) A->v[par].first = idx;
            else A->v[last_ch[sp - 1u]].next = idx;
            last_ch[sp - 1u] = idx;
            A->v[par].count++;
            continue;
        }
        if (err) snprintf(err, esz, "forbidden byte 0x%02x at line %u", c, line);
        goto fail;
    }
    if (sp != 0) {
        if (err) snprintf(err, esz, "unclosed '(' (%u open) at EOF", sp);
        goto fail;
    }
    free(stk); free(last_ch);
    *roots_out = roots; *nroots_out = nroots;
    return true;
fail:
    free(stk); free(last_ch); free(roots); free(A->v); A->v = NULL; A->n = 0;
    return false;
}

static bool sn_eq(const SNode *x, const char *lit) {
    size_t n = strlen(lit);
    return !x->is_list && x->len == n && memcmp(x->ptr, lit, n) == 0;
}

static bool sn_is_ident(const SNode *x) {
    return !x->is_list && !x->is_kw && !(x->len == 1u && x->ptr[0] == '_');
}

static bool sn_is_binder_name(const SNode *x) {
    return !x->is_list && !x->is_kw; /* allows single '_' */
}

static MTerm sn_ident_sym(Mm0Sess *S, const SNode *x) {
    char st_buf[128];
    char *b = x->len + 1u <= sizeof st_buf ? st_buf : (char *)xmalloc(x->len + 1u);
    memcpy(b, x->ptr, x->len); b[x->len] = '\0';
    MTerm r = m_usym(S, b);
    if (b != st_buf) free(b);
    return r;
}

static MTerm sn_binder_sym(Mm0Sess *S, const SNode *x, uint32_t *blank_id) {
    if (x->len == 1u && x->ptr[0] == '_') return m_blank_sym(S, (*blank_id)++);
    return sn_ident_sym(S, x);
}

static bool enc_ident_list(Mm0Sess *S, const SArena *A, uint32_t list_idx, MTerm *out) {
    const SNode *L = &A->v[list_idx];
    if (!L->is_list) return false;
    uint32_t n = L->count;
    MTerm st[16] = {0};
    MTerm *xs = n <= 16u ? st : (MTerm *)xcalloc(n, sizeof(MTerm));
    uint32_t i = 0;
    for (uint32_t ch = L->first; ch; ch = A->v[ch].next) {
        if (!sn_is_ident(&A->v[ch])) { if (xs != st) free(xs); return false; }
        xs[i++] = sn_ident_sym(S, &A->v[ch]);
    }
    *out = m_list(S, xs, i);
    if (xs != st) free(xs);
    return true;
}

static bool enc_binders(Mm0Sess *S, const SArena *A, uint32_t list_idx, uint32_t *blank_id, MTerm *out) {
    const SNode *L = &A->v[list_idx];
    if (!L->is_list) return false;
    uint32_t n = L->count;
    MTerm st[32] = {0};
    MTerm *xs = n <= 32u ? st : (MTerm *)xcalloc(n, sizeof(MTerm));
    uint32_t i = 0;
    for (uint32_t ch = L->first; ch; ch = A->v[ch].next) {
        const SNode *B = &A->v[ch];
        if (!B->is_list || (B->count != 2u && B->count != 3u)) { if (xs != st) free(xs); return false; }
        uint32_t c0 = B->first, c1 = A->v[c0].next, c2 = A->v[c1].next;
        if (!sn_is_binder_name(&A->v[c0]) || !sn_is_ident(&A->v[c1])) { if (xs != st) free(xs); return false; }
        MTerm vn = sn_binder_sym(S, &A->v[c0], blank_id);
        MTerm sn = sn_ident_sym(S, &A->v[c1]);
        if (B->count == 2u) {
            xs[i++] = m_b_bound(S, vn, sn);
        } else {
            MTerm deps = 0;
            if (!enc_ident_list(S, A, c2, &deps)) { if (xs != st) free(xs); return false; }
            xs[i++] = m_b_reg(S, vn, sn, deps);
        }
    }
    *out = m_list(S, xs, i);
    if (xs != st) free(xs);
    return true;
}

static bool enc_dummies(Mm0Sess *S, const SArena *A, uint32_t list_idx, uint32_t *blank_id, MTerm *out) {
    const SNode *L = &A->v[list_idx];
    if (!L->is_list) return false;
    uint32_t n = L->count;
    MTerm st[16] = {0};
    MTerm *xs = n <= 16u ? st : (MTerm *)xcalloc(n, sizeof(MTerm));
    uint32_t i = 0;
    for (uint32_t ch = L->first; ch; ch = A->v[ch].next) {
        const SNode *D = &A->v[ch];
        if (!D->is_list || D->count != 2u) { if (xs != st) free(xs); return false; }
        uint32_t c0 = D->first, c1 = A->v[c0].next;
        if (!sn_is_binder_name(&A->v[c0]) || !sn_is_ident(&A->v[c1])) { if (xs != st) free(xs); return false; }
        xs[i++] = m_b_bound(S, sn_binder_sym(S, &A->v[c0], blank_id), sn_ident_sym(S, &A->v[c1]));
    }
    *out = m_list(S, xs, i);
    if (xs != st) free(xs);
    return true;
}

static bool enc_ret(Mm0Sess *S, const SArena *A, uint32_t idx, MTerm *out) {
    const SNode *R = &A->v[idx];
    if (!R->is_list || R->count != 2u) return false;
    uint32_t c0 = R->first, c1 = A->v[c0].next;
    if (!sn_is_ident(&A->v[c0])) return false;
    MTerm rdeps = 0;
    if (!enc_ident_list(S, A, c1, &rdeps)) return false;
    *out = m_ret(S, sn_ident_sym(S, &A->v[c0]), rdeps);
    return true;
}

/* expr ::= var-name | (term-name expr*) */
static bool enc_expr(Mm0Sess *S, const SArena *A, uint32_t idx, MTerm *out) {
    const SNode *X = &A->v[idx];
    if (!X->is_list) {
        if (!sn_is_ident(X)) return false;
        *out = m_Var(S, sn_ident_sym(S, X));
        return true;
    }
    if (X->count == 0) return false;
    uint32_t hd = X->first;
    if (!sn_is_ident(&A->v[hd])) return false;
    uint32_t n = X->count - 1u;
    MTerm st[16] = {0};
    MTerm *as = n <= 16u ? st : (MTerm *)xcalloc(n, sizeof(MTerm));
    uint32_t i = 0;
    for (uint32_t ch = A->v[hd].next; ch; ch = A->v[ch].next) {
        if (!enc_expr(S, A, ch, &as[i++])) { if (as != st) free(as); return false; }
    }
    *out = m_TApp(S, sn_ident_sym(S, &A->v[hd]), m_list(S, as, n));
    if (as != st) free(as);
    return true;
}

static bool enc_expr_list(Mm0Sess *S, const SArena *A, uint32_t list_idx, MTerm *out) {
    const SNode *L = &A->v[list_idx];
    if (!L->is_list) return false;
    uint32_t n = L->count;
    MTerm st[16] = {0};
    MTerm *xs = n <= 16u ? st : (MTerm *)xcalloc(n, sizeof(MTerm));
    uint32_t i = 0;
    for (uint32_t ch = L->first; ch; ch = A->v[ch].next) {
        if (!enc_expr(S, A, ch, &xs[i++])) { if (xs != st) free(xs); return false; }
    }
    *out = m_list(S, xs, i);
    if (xs != st) free(xs);
    return true;
}

/* conv-expr ::= var-name | (:sym c) | (:unfold t (e*) (d*) c) | (term-name c*)
 * Note: (:unfold t args imgs c) desugars syntactically to (CTrans (CUnfold t args imgs) c). */
static bool enc_conv(Mm0Sess *S, const SArena *A, uint32_t idx, MTerm *out) {
    const SNode *X = &A->v[idx];
    if (!X->is_list) {
        if (!sn_is_ident(X)) return false;
        *out = m_CRefl(S, m_Var(S, sn_ident_sym(S, X)));
        return true;
    }
    if (X->count == 0) return false;
    uint32_t hd = X->first;
    const SNode *H = &A->v[hd];
    if (H->is_list) return false;
    if (H->is_kw) {
        if (sn_eq(H, ":sym")) {
            if (X->count != 2u) return false;
            MTerm c = 0;
            if (!enc_conv(S, A, A->v[hd].next, &c)) return false;
            *out = m_CSym(S, c);
            return true;
        }
        if (sn_eq(H, ":unfold")) {
            if (X->count != 5u) return false;
            uint32_t c_nm = A->v[hd].next;
            uint32_t c_as = A->v[c_nm].next;
            uint32_t c_ds = A->v[c_as].next;
            uint32_t c_cw = A->v[c_ds].next;
            if (!sn_is_ident(&A->v[c_nm])) return false;
            MTerm as = 0, ds = 0, cw = 0;
            if (!enc_expr_list(S, A, c_as, &as)) return false;
            if (!enc_ident_list(S, A, c_ds, &ds)) return false;
            if (!enc_conv(S, A, c_cw, &cw)) return false;
            MTerm unf = m_CUnfold(S, sn_ident_sym(S, &A->v[c_nm]), as, ds);
            *out = m_CTrans(S, unf, cw);
            return true;
        }
        return false;
    }
    if (!sn_is_ident(H)) return false;
    uint32_t n = X->count - 1u;
    MTerm st[16] = {0};
    MTerm *cs = n <= 16u ? st : (MTerm *)xcalloc(n, sizeof(MTerm));
    uint32_t i = 0;
    for (uint32_t ch = A->v[hd].next; ch; ch = A->v[ch].next) {
        if (!enc_conv(S, A, ch, &cs[i++])) { if (cs != st) free(cs); return false; }
    }
    *out = m_CCong(S, sn_ident_sym(S, H), m_list(S, cs, n));
    if (cs != st) free(cs);
    return true;
}

typedef struct {
    const char **ptrs;
    uint32_t *lens;
    uint32_t n, cap;
} LetEnv;

static void le_push(LetEnv *E, const char *p, uint32_t len) {
    if (E->n == E->cap) {
        E->cap = E->cap ? E->cap * 2u : 16u;
        E->ptrs = (const char **)xrealloc(E->ptrs, E->cap * sizeof(const char *));
        E->lens = (uint32_t *)xrealloc(E->lens, E->cap * sizeof(uint32_t));
    }
    E->ptrs[E->n] = p; E->lens[E->n] = len; E->n++;
}

static int le_find(const LetEnv *E, const char *p, uint32_t len) {
    for (uint32_t i = E->n; i > 0; i--) {
        uint32_t k = i - 1u;
        if (E->ptrs[k] && E->lens[k] == len && memcmp(E->ptrs[k], p, len) == 0)
            return (int)((E->n - 1u) - k);
    }
    return -1;
}

/* proof-expr ::= hyp-name | (:let h p1 p2) | (:conv e c p) | (thm (e*) p*) */
static bool enc_proof(Mm0Sess *S, const SArena *A, uint32_t idx, LetEnv *le, MTerm *out) {
    const SNode *X = &A->v[idx];
    if (!X->is_list) {
        if (!sn_is_ident(X)) return false;
        int db = le_find(le, X->ptr, X->len);
        if (db >= 0) *out = m_PHyp(S, m_bvar(S, (uint32_t)db));
        else *out = m_PHyp(S, sn_ident_sym(S, X));
        return true;
    }
    if (X->count == 0) return false;
    uint32_t hd = X->first;
    const SNode *H = &A->v[hd];
    if (H->is_list) return false;
    if (H->is_kw) {
        if (sn_eq(H, ":let")) {
            if (X->count != 4u) return false;
            uint32_t c_h = A->v[hd].next;
            uint32_t c_p1 = A->v[c_h].next;
            uint32_t c_p2 = A->v[c_p1].next;
            const SNode *HN = &A->v[c_h];
            if (!sn_is_binder_name(HN)) return false;
            MTerm p1 = 0, p2 = 0;
            if (!enc_proof(S, A, c_p1, le, &p1)) return false;
            if (HN->len == 1u && HN->ptr[0] == '_') le_push(le, NULL, 0u);
            else le_push(le, HN->ptr, HN->len);
            bool ok = enc_proof(S, A, c_p2, le, &p2);
            le->n--;
            if (!ok) return false;
            *out = m_PLet(S, p1, m_lam(S, p2));
            return true;
        }
        if (sn_eq(H, ":conv")) {
            if (X->count != 4u) return false;
            uint32_t c_e = A->v[hd].next;
            uint32_t c_c = A->v[c_e].next;
            uint32_t c_p = A->v[c_c].next;
            MTerm e = 0, c = 0, p = 0;
            if (!enc_expr(S, A, c_e, &e)) return false;
            if (!enc_conv(S, A, c_c, &c)) return false;
            if (!enc_proof(S, A, c_p, le, &p)) return false;
            *out = m_PConv(S, e, c, p);
            return true;
        }
        return false;
    }
    if (!sn_is_ident(H) || X->count < 2u) return false;
    uint32_t c_as = A->v[hd].next;
    MTerm as = 0;
    if (!enc_expr_list(S, A, c_as, &as)) return false;
    uint32_t np = X->count - 2u;
    MTerm st[16] = {0};
    MTerm *ps = np <= 16u ? st : (MTerm *)xcalloc(np, sizeof(MTerm));
    uint32_t i = 0;
    for (uint32_t ch = A->v[c_as].next; ch; ch = A->v[ch].next) {
        if (!enc_proof(S, A, ch, le, &ps[i++])) { if (ps != st) free(ps); return false; }
    }
    *out = m_PThm(S, sn_ident_sym(S, H), as, m_list(S, ps, np));
    if (ps != st) free(ps);
    return true;
}

typedef struct {
    uint32_t sorts, terms, defs, axioms, theorems, stmts;
} Mm0Counts;

static MVerdict exec_mmu_text(Mm0Sess *S, const char *src, size_t len,
                              uint32_t max_stmts, Mm0Counts *cnt_out,
                              char *err, size_t esz) {
    SArena A = {0};
    uint32_t *roots = NULL, nroots = 0;
    if (!mmu_parse_all(src, len, &A, &roots, &nroots, err, esz)) return V_PARSE;

    Mm0Counts cnt = {0};
    MVerdict v = V_ACCEPT;
    LetEnv le = {0};
    uint32_t limit = (max_stmts > 0 && max_stmts < nroots) ? max_stmts : nroots;

    for (uint32_t r = 0; r < limit; r++) {
        const SNode *D = &A.v[roots[r]];
        if (!D->is_list || D->count == 0) {
            if (err) snprintf(err, esz, "empty directive #%u", r);
            v = V_PARSE; break;
        }
        uint32_t cur = D->first;
        uint32_t rem = D->count;
        bool is_local = false;
        if (sn_eq(&A.v[cur], "local")) {
            is_local = true;
            cur = A.v[cur].next; rem--;
            if (rem == 0) { v = V_PARSE; break; }
        }
        const SNode *KW = &A.v[cur];
        uint32_t blank_id = 0;

        if (sn_eq(KW, "sort")) {
            if (is_local || rem < 2u || rem > 6u) {
                if (err) snprintf(err, esz, "bad sort arity at #%u", r);
                v = V_PARSE; break;
            }
            uint32_t c_nm = A.v[cur].next;
            if (!sn_is_ident(&A.v[c_nm])) {
                if (err) snprintf(err, esz, "bad sort name at #%u", r);
                v = V_PARSE; break;
            }
            bool pure = false, strict = false, prov = false, is_free = false;
            int stage = 0; /* strict order: pure(1) < strict(2) < provable(3) < free(4) */
            bool mok = true;
            for (uint32_t ch = A.v[c_nm].next; ch; ch = A.v[ch].next) {
                const SNode *M = &A.v[ch];
                int ns = 0;
                if (sn_eq(M, "pure")) { ns = 1; pure = true; }
                else if (sn_eq(M, "strict")) { ns = 2; strict = true; }
                else if (sn_eq(M, "provable")) { ns = 3; prov = true; }
                else if (sn_eq(M, "free")) { ns = 4; is_free = true; }
                if (ns <= stage) { mok = false; break; }
                stage = ns;
            }
            if (!mok) {
                if (err) snprintf(err, esz, "bad sort modifier order at #%u", r);
                v = V_PARSE; break;
            }
            if (!ms_admit_sort(S, sn_ident_sym(S, &A.v[c_nm]), pure, strict, prov, is_free)) {
                v = ms_budget_hit(S) ? V_INCOMPLETE : V_REFUSE;
                if (err) snprintf(err, esz, "sort %s at #%u", v == V_INCOMPLETE ? "budget-stopped" : "refused", r);
                break;
            }
            cnt.sorts++;
        } else if (sn_eq(KW, "term")) {
            if (is_local || rem != 4u) {
                if (err) snprintf(err, esz, "bad term arity at #%u", r);
                v = V_PARSE; break;
            }
            uint32_t c_nm = A.v[cur].next, c_bs = A.v[c_nm].next, c_rt = A.v[c_bs].next;
            if (!sn_is_ident(&A.v[c_nm])) { v = V_PARSE; break; }
            MTerm bs = 0, rt = 0;
            if (!enc_binders(S, &A, c_bs, &blank_id, &bs) || !enc_ret(S, &A, c_rt, &rt)) {
                if (err) snprintf(err, esz, "malformed term at #%u", r);
                v = V_PARSE; break;
            }
            if (!ms_admit_term(S, sn_ident_sym(S, &A.v[c_nm]), bs, rt)) {
                v = ms_budget_hit(S) ? V_INCOMPLETE : V_REFUSE;
                if (err) snprintf(err, esz, "term %s at #%u", v == V_INCOMPLETE ? "budget-stopped" : "refused", r);
                break;
            }
            cnt.terms++;
        } else if (sn_eq(KW, "def")) {
            if (rem != 6u) {
                if (err) snprintf(err, esz, "bad def arity at #%u", r);
                v = V_PARSE; break;
            }
            uint32_t c_nm = A.v[cur].next, c_bs = A.v[c_nm].next, c_rt = A.v[c_bs].next;
            uint32_t c_dm = A.v[c_rt].next, c_bd = A.v[c_dm].next;
            if (!sn_is_ident(&A.v[c_nm])) { v = V_PARSE; break; }
            MTerm bs = 0, rt = 0, dm = 0, bd = 0;
            if (!enc_binders(S, &A, c_bs, &blank_id, &bs) || !enc_ret(S, &A, c_rt, &rt) ||
                !enc_dummies(S, &A, c_dm, &blank_id, &dm) || !enc_expr(S, &A, c_bd, &bd)) {
                if (err) snprintf(err, esz, "malformed def at #%u", r);
                v = V_PARSE; break;
            }
            if (!ms_admit_def(S, sn_ident_sym(S, &A.v[c_nm]), is_local, bs, rt, m_dbody(S, dm, bd))) {
                v = ms_budget_hit(S) ? V_INCOMPLETE : V_REFUSE;
                if (err) snprintf(err, esz, "def %s at #%u", v == V_INCOMPLETE ? "budget-stopped" : "refused", r);
                break;
            }
            cnt.defs++;
        } else if (sn_eq(KW, "axiom")) {
            if (is_local || rem != 5u) {
                if (err) snprintf(err, esz, "bad axiom arity at #%u", r);
                v = V_PARSE; break;
            }
            uint32_t c_nm = A.v[cur].next, c_bs = A.v[c_nm].next, c_hs = A.v[c_bs].next, c_cl = A.v[c_hs].next;
            if (!sn_is_ident(&A.v[c_nm])) { v = V_PARSE; break; }
            MTerm bs = 0, hs = 0, cl = 0;
            if (!enc_binders(S, &A, c_bs, &blank_id, &bs) || !enc_expr_list(S, &A, c_hs, &hs) ||
                !enc_expr(S, &A, c_cl, &cl)) {
                if (err) snprintf(err, esz, "malformed axiom at #%u", r);
                v = V_PARSE; break;
            }
            if (!ms_admit_axiom(S, sn_ident_sym(S, &A.v[c_nm]), m_tdecl(S, bs, hs, cl))) {
                v = ms_budget_hit(S) ? V_INCOMPLETE : V_REFUSE;
                if (err) snprintf(err, esz, "axiom %s at #%u", v == V_INCOMPLETE ? "budget-stopped" : "refused", r);
                break;
            }
            cnt.axioms++;
        } else if (sn_eq(KW, "theorem")) {
            if (rem != 7u) {
                if (err) snprintf(err, esz, "bad theorem arity at #%u", r);
                v = V_PARSE; break;
            }
            uint32_t c_nm = A.v[cur].next, c_bs = A.v[c_nm].next, c_hs = A.v[c_bs].next;
            uint32_t c_cl = A.v[c_hs].next, c_dm = A.v[c_cl].next, c_pf = A.v[c_dm].next;
            if (!sn_is_ident(&A.v[c_nm]) || !A.v[c_hs].is_list) { v = V_PARSE; break; }
            MTerm bs = 0, cl = 0, dm = 0, pf = 0;
            if (!enc_binders(S, &A, c_bs, &blank_id, &bs)) { v = V_PARSE; break; }
            uint32_t nh = A.v[c_hs].count;
            MTerm st_hk[16] = {0}, st_he[16] = {0};
            MTerm *hks = nh <= 16u ? st_hk : (MTerm *)xcalloc(nh, sizeof(MTerm));
            MTerm *hes = nh <= 16u ? st_he : (MTerm *)xcalloc(nh, sizeof(MTerm));
            bool hok = true;
            uint32_t hi = 0;
            for (uint32_t ch = A.v[c_hs].first; ch; ch = A.v[ch].next) {
                const SNode *HB = &A.v[ch];
                if (!HB->is_list || HB->count != 2u || !sn_is_binder_name(&A.v[HB->first])) {
                    hok = false; break;
                }
                hks[hi] = sn_binder_sym(S, &A.v[HB->first], &blank_id);
                if (!enc_expr(S, &A, A.v[HB->first].next, &hes[hi])) { hok = false; break; }
                hi++;
            }
            MTerm hctx = m_hnil(S);
            if (hok) {
                for (uint32_t i = nh; i > 0; i--) hctx = m_hbind(S, hks[i - 1u], hes[i - 1u], hctx);
            }
            if (hks != st_hk) { free(hks); free(hes); }
            le.n = 0;
            if (!hok || !enc_expr(S, &A, c_cl, &cl) || !enc_dummies(S, &A, c_dm, &blank_id, &dm) ||
                !enc_proof(S, &A, c_pf, &le, &pf)) {
                if (err) snprintf(err, esz, "malformed theorem at #%u", r);
                v = V_PARSE; break;
            }
            if (!ms_admit_theorem(S, sn_ident_sym(S, &A.v[c_nm]), is_local,
                                  m_tdecl(S, bs, hctx, cl), m_tbody(S, dm, pf))) {
                v = ms_budget_hit(S) ? V_INCOMPLETE : V_REFUSE;
                if (err) snprintf(err, esz, "theorem %.*s %s at #%u",
                                  (int)A.v[c_nm].len, A.v[c_nm].ptr,
                                  v == V_INCOMPLETE ? "budget-stopped" : "refused", r);
                break;
            }
            cnt.theorems++;
        } else if (sn_eq(KW, "input") || sn_eq(KW, "output")) {
            if (err) snprintf(err, esz, "unsupported IO directive at #%u", r);
            v = V_INCOMPLETE; break;
        } else {
            if (err) snprintf(err, esz, "unknown directive at #%u", r);
            v = V_PARSE; break;
        }
        cnt.stmts++;
    }

    free(le.ptrs); free(le.lens);
    free(roots); free(A.v);
    if (cnt_out) *cnt_out = cnt;
    return v;
}

/* ---- Encode parsed .mm0 SpDoc and check pairing inside mm0_paper.tcalc ---- */
static MTerm sp_var_sym(Mm0Sess *S, const SpDecl *d, uint32_t vidx) {
    if (vidx < d->nbinders) {
        return d->binders[vidx].name ? m_usym(S, d->binders[vidx].name)
                                     : m_blank_sym(S, d->binders[vidx].blank_id);
    }
    uint32_t di = vidx - d->nbinders;
    return d->dummies[di].name ? m_usym(S, d->dummies[di].name)
                               : m_blank_sym(S, d->dummies[di].blank_id);
}

static MTerm sp_enc_expr(Mm0Sess *S, const SpDoc *doc, const SpDecl *d, uint32_t eid) {
    const SpExprNode *nd = &doc->pool.v[eid];
    if (nd->is_var) return m_Var(S, sp_var_sym(S, d, nd->var_idx));
    MTerm st[16] = {0};
    MTerm *as = nd->nargs <= 16u ? st : (MTerm *)xcalloc(nd->nargs, sizeof(MTerm));
    for (uint32_t i = 0; i < nd->nargs; i++) as[i] = sp_enc_expr(S, doc, d, nd->args[i]);
    MTerm r = m_TApp(S, m_usym(S, doc->term_names[nd->term_id]), m_list(S, as, nd->nargs));
    if (as != st) free(as);
    return r;
}

static MTerm sp_enc_dep_list(Mm0Sess *S, const SpDecl *d, const uint32_t *deps, uint32_t n) {
    MTerm st[16] = {0};
    MTerm *xs = n <= 16u ? st : (MTerm *)xcalloc(n, sizeof(MTerm));
    for (uint32_t i = 0; i < n; i++) xs[i] = sp_var_sym(S, d, deps[i]);
    MTerm r = m_list(S, xs, n);
    if (xs != st) free(xs);
    return r;
}

static MTerm sp_enc_binders(Mm0Sess *S, const SpDecl *d) {
    MTerm st[32] = {0};
    MTerm *xs = d->nbinders <= 32u ? st : (MTerm *)xcalloc(d->nbinders, sizeof(MTerm));
    for (uint32_t i = 0; i < d->nbinders; i++) {
        MTerm vn = sp_var_sym(S, d, i);
        MTerm sn = m_usym(S, d->binders[i].sort_name);
        xs[i] = d->binders[i].bound
            ? m_b_bound(S, vn, sn)
            : m_b_reg(S, vn, sn, sp_enc_dep_list(S, d, d->binders[i].deps, d->binders[i].ndeps));
    }
    MTerm r = m_list(S, xs, d->nbinders);
    if (xs != st) free(xs);
    return r;
}

static MTerm sp_enc_dummies(Mm0Sess *S, const SpDecl *d) {
    MTerm st[16] = {0};
    MTerm *xs = d->ndummies <= 16u ? st : (MTerm *)xcalloc(d->ndummies, sizeof(MTerm));
    for (uint32_t i = 0; i < d->ndummies; i++) {
        xs[i] = m_b_bound(S, sp_var_sym(S, d, d->nbinders + i), m_usym(S, d->dummies[i].sort_name));
    }
    MTerm r = m_list(S, xs, d->ndummies);
    if (xs != st) free(xs);
    return r;
}

static MVerdict exec_mm0_spec_bytes(Mm0Sess *S, const uint8_t *buf, size_t len,
                                    const char *base_path, uint32_t *spec_cnt_out,
                                    char *err, size_t esz) {
    SpDoc doc = {0};
    if (!mm0_spec_parse_bytes(buf, len, base_path, &doc, err, esz)) return V_PARSE;
    MVerdict v = V_ACCEPT;
    for (uint32_t i = 0; i < doc.ndecls; i++) {
        const SpDecl *d = &doc.decls[i];
        MTerm nm = m_usym(S, d->name);
        bool ok = false;
        if (d->kind == SPD_SORT) {
            ok = ms_spec_sort(S, nm, (d->sort_mods & SP_MOD_PURE) != 0,
                              (d->sort_mods & SP_MOD_STRICT) != 0,
                              (d->sort_mods & SP_MOD_PROV) != 0,
                              (d->sort_mods & SP_MOD_FREE) != 0);
        } else if (d->kind == SPD_TERM || d->kind == SPD_DEF_ABS || d->kind == SPD_DEF) {
            MTerm bs = sp_enc_binders(S, d);
            MTerm rt = m_ret(S, m_usym(S, d->ret_sort), sp_enc_dep_list(S, d, d->ret_deps, d->nret_deps));
            if (d->kind == SPD_TERM) ok = ms_spec_term(S, nm, bs, rt);
            else if (d->kind == SPD_DEF_ABS) ok = ms_spec_def_abs(S, nm, bs, rt);
            else ok = ms_spec_def(S, nm, bs, rt, m_dbody(S, sp_enc_dummies(S, d), sp_enc_expr(S, &doc, d, d->body)));
        } else {
            MTerm bs = sp_enc_binders(S, d);
            MTerm st[16] = {0};
            MTerm *hs = d->nhyps <= 16u ? st : (MTerm *)xcalloc(d->nhyps, sizeof(MTerm));
            for (uint32_t h = 0; h < d->nhyps; h++) hs[h] = sp_enc_expr(S, &doc, d, d->hyps[h]);
            MTerm td = m_tdecl(S, bs, m_list(S, hs, d->nhyps), sp_enc_expr(S, &doc, d, d->concl));
            if (hs != st) free(hs);
            ok = (d->kind == SPD_AXIOM) ? ms_spec_axiom(S, nm, td) : ms_spec_theorem(S, nm, td);
        }
        if (!ok) {
            v = ms_budget_hit(S) ? V_INCOMPLETE : V_REFUSE;
            if (err) snprintf(err, esz, "spec mismatch at #%u (%s)", i, d->name);
            break;
        }
    }
    if (v == V_ACCEPT && !ms_spec_eof(S)) {
        v = ms_budget_hit(S) ? V_INCOMPLETE : V_REFUSE;
        if (err) snprintf(err, esz, "extra public declarations in .mmu after .mm0 EOF");
    }
    if (spec_cnt_out) *spec_cnt_out = doc.ndecls;
    sp_doc_free(&doc);
    return v;
}

/* =========================================================================
 * Part D. 22 Kernel Soundness Controls (compiled + interpreted parity)
 * ========================================================================= */
typedef struct {
    bool is_interp, memo_off, verify_ref;
    uint32_t verify_ref_max, max_stmts;
    uint64_t work_limit;
    const char *flat_path;
#ifndef MM0P_COMPILED_ONLY
    tr_ctx *trc;
    const IProg *prog;
    tr_backend backend;
#endif
} RunCfg;

static void init_cfg_sess(Mm0Sess *S, const RunCfg *cfg, uint64_t wl) {
    ms_init(S, cfg->is_interp, cfg->memo_off, wl
#ifndef MM0P_COMPILED_ONLY
            , cfg->trc, cfg->prog, cfg->backend, cfg->verify_ref, cfg->verify_ref_max
#endif
    );
}

#define PRE "(sort wff strict provable) (sort nat) " \
            "(term wi ((a wff ()) (b wff ())) (wff ())) " \
            "(term al ((x nat) (a wff (x))) (wff ())) " \
            "(term z () (nat ())) " \
            "(term eq ((a nat ()) (b nat ())) (wff ())) " \
            "(axiom ax1 ((a wff ()) (b wff ())) () (wi a (wi b a))) " \
            "(axiom mp ((a wff ()) (b wff ())) ((wi a b) a) b) " \
            "(axiom ax5 ((x nat) (a wff ())) () (wi a (al x a))) " \
            "(axiom ax6 ((x nat) (y nat)) () (wi (eq x y) (eq y x))) " \
            "(axiom refl ((a nat ())) () (eq a a)) "

static bool run_controls(const RunCfg *cfg) {
    static const struct { const char *id, *desc, *src; MVerdict exp; } CTLS[] = {
        {"M1a", "POS cross-namespace same ident (sort/term/axiom)",
         "(sort s provable) (term s () (s ())) (axiom s () () (s))", V_ACCEPT},
        {"M1b", "NEG duplicate theorem/axiom name refused",
         PRE "(theorem ax1 ((a wff ())) () (wi a (wi a a)) () (ax1 (a a)))", V_REFUSE},
        {"M1c", "NEG duplicate sort name refused",
         "(sort wff) (sort wff)", V_REFUSE},
        {"M2a", "NEG pure sort cannot be term return sort",
         "(sort set pure) (term c () (set ()))", V_REFUSE},
        {"M2b", "POS pure sort allowed as bound & regular arg sort",
         "(sort wff provable) (sort set pure) (term al ((x set) (p wff (x))) (wff ()))", V_ACCEPT},
        {"M3",  "NEG strict sort refused as bound binder & dummy",
         "(sort wff strict provable) (term q ((p wff)) (wff ()))", V_REFUSE},
        {"M4a", "NEG free sort refused as theorem dummy",
         "(sort wff provable) (sort nat free) (term t () (wff ())) (axiom a () () (t)) "
         "(theorem bad () () (t) ((d nat)) (a ()))", V_REFUSE},
        {"M4b", "NEG free sort refused as def dummy",
         "(sort wff provable) (sort nat free) (term al ((x nat) (p wff (x))) (wff ())) "
         "(term eq ((a nat ()) (b nat ())) (wff ())) "
         "(def bad () (wff ()) ((d nat)) (al d (eq d d)))", V_REFUSE},
        {"M5a", "NEG regular var dep on later bound var refused",
         "(sort wff) (sort nat) (term bad ((a wff (x)) (x nat)) (wff ()))", V_REFUSE},
        {"M5b", "NEG regular var dep on regular var refused",
         "(sort wff) (term bad ((a wff ()) (b wff (a))) (wff ()))", V_REFUSE},
        {"M6",  "NEG non-provable sort in axiom conclusion refused",
         "(sort nat) (term z () (nat ())) (axiom bad () () (z))", V_REFUSE},
        {"M7a", "POS ax5 independent DV accepted",
         PRE "(theorem ok ((x nat) (y nat)) () (wi (eq y y) (al x (eq y y))) () (ax5 (x (eq y y))))", V_ACCEPT},
        {"M7b", "NEG ax5 bound var under binder refused (HasVar)",
         PRE "(theorem bad ((x nat) (y nat)) () (wi (al x (eq y y)) (al x (al x (eq y y)))) () "
         "(ax5 (x (al x (eq y y)))))", V_REFUSE},
        {"M7c", "NEG regular-before-bound DV violation refused",
         PRE "(axiom ax5r ((a wff ()) (x nat)) () (wi a (al x a))) "
         "(theorem bad ((x nat)) () (wi (eq x x) (al x (eq x x))) () (ax5r ((eq x x) x)))", V_REFUSE},
        {"M8a", "NEG aliasing two bound formals ax6 (x x) refused",
         PRE "(theorem bad ((x nat)) () (wi (eq x x) (eq x x)) () (ax6 (x x)))", V_REFUSE},
        {"M8b", "NEG non-var (z) in bound formal slot refused",
         PRE "(theorem bad ((a wff ())) () (wi a (al (z) a)) () (ax5 ((z) a)))", V_REFUSE},
        {"M9",  "NEG 33-bound-var DV violation (no 32-bit trunc)",
         PRE "(def isz ((x nat)) (wff (x)) () (eq x (z))) "
         "(theorem bad ((u0 nat) (u1 nat) (u2 nat) (u3 nat) (u4 nat) (u5 nat) (u6 nat) (u7 nat) "
         "(u8 nat) (u9 nat) (u10 nat) (u11 nat) (u12 nat) (u13 nat) (u14 nat) (u15 nat) "
         "(u16 nat) (u17 nat) (u18 nat) (u19 nat) (u20 nat) (u21 nat) (u22 nat) (u23 nat) "
         "(u24 nat) (u25 nat) (u26 nat) (u27 nat) (u28 nat) (u29 nat) (u30 nat) (u31 nat) (x nat)) "
         "() (wi (isz x) (al x (isz x))) () (ax5 (x (isz x))))", V_REFUSE},
        {"M10a","POS def body FV adjunction (bound dummy accepted)",
         PRE "(def all_eq () (wff ()) ((y nat)) (al y (eq y y)))", V_ACCEPT},
        {"M10b","NEG def body free var outside ret_deps refused",
         PRE "(def bad ((x nat)) (wff ()) () (eq x x))", V_REFUSE},
        {"M10c","NEG def ret_dep propagation on dummy refused",
         PRE "(def isz ((x nat)) (wff (x)) () (eq x (z))) (def bad () (wff ()) ((y nat)) (isz y))", V_REFUSE},
        {"M11a","POS unfold with distinct fresh dummy + :sym",
         PRE "(def ex1 ((x nat)) (wff (x)) ((y nat)) (al y (eq x y))) "
         "(axiom exax ((x nat)) () (ex1 x)) "
         "(theorem ok ((x nat) (z0 nat)) () (al z0 (eq x z0)) () "
         "(:conv (al z0 (eq x z0)) (:sym (:unfold ex1 (x) (z0) (al z0 (eq x z0)))) (exax (x))))", V_ACCEPT},
        {"M11b","NEG unfold dummy collapsing two dummies refused",
         PRE "(def td () (wff ()) ((d1 nat) (d2 nat)) (al d1 (al d2 (eq d1 d2)))) "
         "(axiom ax2 ((x nat)) () (al x (al x (eq x x)))) "
         "(theorem bad ((x nat)) () (td) () (:conv (td) (:unfold td () (x x) (al x (al x (eq x x)))) (ax2 (x))))", V_REFUSE},
        {"M11c","NEG unfold dummy capturing arg refused",
         PRE "(def exr ((a wff ())) (wff ()) ((d nat)) (al d a)) "
         "(axiom axa ((x nat)) () (al x (eq x x))) "
         "(theorem bad ((x nat)) () (exr (eq x x)) () (:conv (exr (eq x x)) (:unfold exr ((eq x x)) (x) (al x (eq x x))) (axa (x))))", V_REFUSE},
        {"M12", "NEG nested :let shadowed hyp ill-typed",
         PRE "(theorem ok ((a wff ()) (b wff ())) ((h a)) (wi b a) () "
         "(:let h (ax1 (a b)) (:let h (mp (a (wi b a)) h (mp (a a) (ax1 (a a)) (refl ((z))))) h)))", V_REFUSE},
        {"M12b","POS nested :let HOAS sharing & valid shadowing",
         PRE "(theorem ok ((a wff ()) (b wff ())) ((h a)) (wi b a) () "
         "(:let k h (:let h (ax1 (a b)) (mp (a (wi b a)) h k))))", V_ACCEPT},
        {"M13", "NEG extra subproof arg refused",
         PRE "(theorem bad ((a wff ())) () (wi a (wi a a)) () (ax1 (a a) (ax1 (a a))))", V_REFUSE},
        {"M14", "NEG duplicate binder & bad sort modifier order",
         "(sort wff provable pure)", V_PARSE},
        {"M15", "NEG theorem dummy used in conclusion refused",
         PRE "(theorem bad () () (eq d d) ((d nat)) (refl (d)))", V_REFUSE},
    };
    int n = (int)(sizeof CTLS / sizeof CTLS[0]);
    int pass = 0, total = n;
    uint64_t steps = 0, chks = 0;
#ifndef MM0P_COMPILED_ONLY
    IStats ist = {0};
#endif
    printf("=== MM0 Paper Kernel Soundness Controls (%s) ===\n",
           cfg->is_interp ? "interpreted" : "compiled");
    for (int i = 0; i < n; i++) {
        Mm0Sess S;
        init_cfg_sess(&S, cfg, cfg->work_limit);
        MVerdict got = exec_mmu_text(&S, CTLS[i].src, strlen(CTLS[i].src), 0, NULL, NULL, 0);
        steps += S.step_count;
        if (!S.is_interp) chks += S.C.S.checked_binder_steps;
#ifndef MM0P_COMPILED_ONLY
        if (S.is_interp) istats_add(&ist, &S.I.stats);
#endif
        ms_free(&S);
        bool ok = (got == CTLS[i].exp);
        if (ok) pass++;
        printf("  [%-4s] %-50s exp=%-6s got=%-6s %s\n",
               CTLS[i].id, CTLS[i].desc, verdict_str(CTLS[i].exp), verdict_str(got), ok ? "PASS" : "FAIL");
    }
    /* M16: direct API forged mm0/term returning pure sort & forged unproved theorem refused */
    {
        Mm0Sess S;
        init_cfg_sess(&S, cfg, cfg->work_limit);
        MTerm s_set = m_usym(&S, "set"), s_wff = m_usym(&S, "wff"), c_bad = m_usym(&S, "bad");
        bool ok = ms_admit_sort(&S, s_set, true, false, false, false) &&
                  ms_admit_sort(&S, s_wff, false, true, true, false) &&
                  !ms_admit_term(&S, c_bad, m_nil(&S), m_ret(&S, s_set, m_nil(&S))) &&
                  ms_admit_term(&S, m_usym(&S, "f"), m_nil(&S), m_ret(&S, s_wff, m_nil(&S))) &&
                  !ms_admit_theorem(&S, m_usym(&S, "lie"), false,
                      m_tdecl(&S, m_nil(&S), m_hnil(&S), m_TApp(&S, m_usym(&S, "f"), m_nil(&S))),
                      m_tbody(&S, m_nil(&S), m_PHyp(&S, m_usym(&S, "ghost"))));
        steps += S.step_count;
        if (!S.is_interp) chks += S.C.S.checked_binder_steps;
#ifndef MM0P_COMPILED_ONLY
        if (S.is_interp) istats_add(&ist, &S.I.stats);
#endif
        ms_free(&S);
        total++; if (ok) pass++;
        printf("  [M16 ] %-50s %s\n", "NEG direct API pure-return & ghost-hyp refused", ok ? "PASS" : "FAIL");
    }
    /* M17: work-budget exhaustion returns incomplete on tight limit and accept when lifted */
    {
        const char *bud = PRE
            "(theorem ok ((a wff ()) (b wff ())) ((h a)) (wi b a) () "
            "(:let k h (:let h (ax1 (a b)) (mp (a (wi b a)) h k))))";
        Mm0Sess St, Sl;
        init_cfg_sess(&St, cfg, cfg->is_interp ? 10u : 5u);
        MVerdict vt = exec_mmu_text(&St, bud, strlen(bud), 0, NULL, NULL, 0);
        ms_free(&St);
        init_cfg_sess(&Sl, cfg, cfg->work_limit);
        MVerdict vl = exec_mmu_text(&Sl, bud, strlen(bud), 0, NULL, NULL, 0);
        steps += Sl.step_count;
        if (!Sl.is_interp) chks += Sl.C.S.checked_binder_steps;
#ifndef MM0P_COMPILED_ONLY
        if (Sl.is_interp) istats_add(&ist, &Sl.I.stats);
#endif
        ms_free(&Sl);
        bool ok = (vt == V_INCOMPLETE && vl == V_ACCEPT);
        total++; if (ok) pass++;
        printf("  [M17 ] %-50s tight=%-10s full=%-6s %s\n",
               "POS/INC work budget incomplete then accept lifted",
               verdict_str(vt), verdict_str(vl), ok ? "PASS" : "FAIL");
    }
    /* M18a..f: paired .mm0 <-> .mmu specification matching controls (incl. issue #211) */
    {
        struct { const char *id, *desc, *mm0, *mmu; MVerdict exp; } PCTLS[] = {
            {"M18a", "POS paired .mm0 blank binder used honestly",
             "provable sort wff; term unit: wff; axiom u: $ unit $; "
             "axiom cast (_ b: wff): $ b $ > $ b $; theorem t: $ unit $;",
             "(sort wff provable) (term unit () (wff ())) (axiom u () () (unit)) "
             "(axiom cast ((a wff ()) (b wff ())) (b) b) "
             "(theorem t () () (unit) () (cast ((unit) (unit)) (u ())))", V_ACCEPT},
            {"M18b", "NEG paired .mm0 blank binder alias (#211) refused",
             "provable sort wff; term unit: wff; term empty: wff; axiom u: $ unit $; "
             "axiom cast (_ b: wff): $ b $ > $ b $; theorem t: $ empty $;",
             "(sort wff provable) (term unit () (wff ())) (term empty () (wff ())) "
             "(axiom u () () (unit)) (axiom cast ((a wff ()) (b wff ())) (a) b) "
             "(theorem t () () (empty) () (cast ((unit) (empty)) (u ())))", V_REFUSE},
            {"M18c", "NEG .mmu axiom cannot satisfy .mm0 theorem",
             "provable sort wff; term unit: wff; theorem u: $ unit $;",
             "(sort wff provable) (term unit () (wff ())) (axiom u () () (unit))", V_REFUSE},
            {"M18d", "NEG extra public .mmu decl after .mm0 EOF refused",
             "provable sort wff; term unit: wff;",
             "(sort wff provable) (term unit () (wff ())) (axiom sneaky () () (unit))", V_REFUSE},
            {"M18e", "NEG swapped public declaration order refused",
             "sort a; sort b;",
             "(sort b) (sort a)", V_REFUSE},
            {"M18f", "NEG .mm0 def distinct dummies collapsed refused",
             "sort nat; provable sort wff; term eq: nat > nat > wff; "
             "def d {.x .y: nat}: wff = $ eq x y $;",
             "(sort nat) (sort wff provable) (term eq ((a nat ()) (b nat ())) (wff ())) "
             "(def d () (wff ()) ((z nat)) (eq z z))", V_REFUSE},
        };
        for (size_t i = 0; i < sizeof PCTLS / sizeof PCTLS[0]; i++) {
            Mm0Sess S;
            init_cfg_sess(&S, cfg, cfg->work_limit);
            MVerdict got = exec_mmu_text(&S, PCTLS[i].mmu, strlen(PCTLS[i].mmu), 0, NULL, NULL, 0);
            if (got == V_ACCEPT)
                got = exec_mm0_spec_bytes(&S, (const uint8_t *)PCTLS[i].mm0, strlen(PCTLS[i].mm0),
                                          NULL, NULL, NULL, 0);
            steps += S.step_count;
            if (!S.is_interp) chks += S.C.S.checked_binder_steps;
#ifndef MM0P_COMPILED_ONLY
            if (S.is_interp) istats_add(&ist, &S.I.stats);
#endif
            ms_free(&S);
            bool ok = (got == PCTLS[i].exp);
            total++; if (ok) pass++;
            printf("  [%-4s] %-50s exp=%-6s got=%-6s %s\n",
                   PCTLS[i].id, PCTLS[i].desc, verdict_str(PCTLS[i].exp), verdict_str(got), ok ? "PASS" : "FAIL");
        }
    }
    printf("  Controls summary: %d / %d PASSED (steps=%" PRIu64, pass, total, steps);
    if (!cfg->is_interp && chks > 0) printf(", naive_chk=%" PRIu64, chks);
#ifndef MM0P_COMPILED_ONLY
    if (cfg->is_interp) {
        printf(", firings=%" PRIu64 " [fo=%" PRIu64 " ap=%" PRIu64 " tx=%" PRIu64 "], atoms=%" PRIu64 ", fire=%.2f ms",
               ist.firings, ist.firings_fo, ist.firings_apply, ist.firings_text,
               ist.derived_atoms, (double)ist.fire_ns * 1e-6);
        if (cfg->verify_ref) printf(", ref_chk=%" PRIu64 " (skip=%" PRIu64 ", mism=%" PRIu64 ")",
                                    ist.ref_checks, ist.ref_skipped, ist.ref_mismatches);
    }
#endif
    printf(")\n\n");
#ifndef MM0P_COMPILED_ONLY
    if (cfg->is_interp && cfg->verify_ref && ist.ref_mismatches != 0) return false;
#endif
    return pass == total;
}

static bool run_mmu_pair(const RunCfg *cfg, const char *spec_path, const char *mmu_path, int iters, bool quiet) {
    size_t len = 0, slen = 0;
    char *raw = mmu_path ? read_entire_file(mmu_path, &len) : NULL;
    char *sraw = spec_path ? read_entire_file(spec_path, &slen) : NULL;
    if ((mmu_path && !raw) || (spec_path && !sraw)) {
        free(raw); free(sraw);
        fprintf(stderr, "Cannot read %s\n", mmu_path ? mmu_path : spec_path);
        return false;
    }
    const char *disp = mmu_path ? mmu_path : spec_path;
    const char *sl = strrchr(disp, '/');
    const char *bn = sl ? sl + 1 : disp;
    int nrun = iters > 0 ? iters : 1;
    double *times = (double *)xcalloc((size_t)nrun, sizeof(double));
    MVerdict v = V_ACCEPT;
    Mm0Counts cnt = {0};
    uint32_t scnt = 0, nodes = 0;
    uint64_t chks = 0, steps = 0;
    char err[256] = {0};
#ifndef MM0P_COMPILED_ONLY
    IStats last_ist = {0};
#endif
    for (int it = 0; it < nrun; it++) {
        err[0] = '\0';
        uint64_t t0 = now_ns();
        if (!mmu_path) {
            SpDoc doc = {0};
            v = mm0_spec_parse_bytes((const uint8_t *)sraw, slen, spec_path, &doc, err, sizeof err) ? V_ACCEPT : V_PARSE;
            scnt = doc.ndecls;
            sp_doc_free(&doc);
            times[it] = (double)(now_ns() - t0) * 1e-6;
        } else {
            Mm0Sess S;
            init_cfg_sess(&S, cfg, cfg->work_limit);
            v = exec_mmu_text(&S, raw, len, cfg->max_stmts, &cnt, err, sizeof err);
            if (v == V_ACCEPT && spec_path && cfg->max_stmts == 0u)
                v = exec_mm0_spec_bytes(&S, (const uint8_t *)sraw, slen, spec_path, &scnt, err, sizeof err);
            times[it] = (double)(now_ns() - t0) * 1e-6;
            steps = S.step_count;
            if (!S.is_interp) { nodes = S.C.S.nnodes; chks = S.C.S.checked_binder_steps; }
#ifndef MM0P_COMPILED_ONLY
            else last_ist = S.I.stats;
#endif
            ms_free(&S);
        }
    }
    for (int i = 0; i < nrun; i++)
        for (int j = i + 1; j < nrun; j++)
            if (times[j] < times[i]) { double t = times[i]; times[i] = times[j]; times[j] = t; }
    double med = times[nrun / 2];

    if (quiet) {
        printf("%s\t%s\t%.3f\t%s\n", bn, verdict_str(v), med, err);
    } else {
        printf("  %-28s %-10s s=%u t=%u d=%u a=%u th=%u",
               bn, verdict_str(v), cnt.sorts, cnt.terms, cnt.defs, cnt.axioms, cnt.theorems);
        if (spec_path) printf(" spec=%u", scnt);
        printf(" (steps=%" PRIu64 ") %.3f ms", steps, med);
        if (!cfg->is_interp) {
            printf(" nodes=%u", nodes);
            if (chks > 0) printf(" naive_chk=%" PRIu64, chks);
        }
#ifndef MM0P_COMPILED_ONLY
        else if (mmu_path) {
            printf(" firings=%" PRIu64 " [fo=%" PRIu64 " ap=%" PRIu64 " tx=%" PRIu64 "] atoms=%" PRIu64 " fire=%.2f ms",
                   last_ist.firings, last_ist.firings_fo, last_ist.firings_apply, last_ist.firings_text,
                   last_ist.derived_atoms, (double)last_ist.fire_ns * 1e-6);
            if (cfg->verify_ref) printf(" ref=%" PRIu64 "/skip=%" PRIu64 "/mism=%" PRIu64,
                                        last_ist.ref_checks, last_ist.ref_skipped, last_ist.ref_mismatches);
        }
#endif
        if (err[0]) printf("  (%s)", err);
        putchar('\n');
    }
    free(times); free(raw); free(sraw);
#ifndef MM0P_COMPILED_ONLY
    if (mmu_path && cfg->is_interp && cfg->verify_ref && last_ist.ref_mismatches != 0) return false;
#endif
    return v == V_ACCEPT;
}

int main(int argc, char **argv) {
    RunCfg cfg = {0};
    cfg.flat_path = "runtime/mm0_paper/mm0_paper.flat.tcalc";
    bool do_controls = false, quiet = false;
    int iters = 1;
    const char *specs[512] = {0}, *files[512] = {0}; int nfiles = 0;
#ifndef MM0P_COMPILED_ONLY
    cfg.backend = TR_BACKEND_C;
#endif
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--mode") && i + 1 < argc) {
            const char *m = argv[++i];
            if (!strcmp(m, "compiled")) cfg.is_interp = false;
            else if (!strcmp(m, "interp")) cfg.is_interp = true;
            else die("--mode expects compiled|interp");
        } else if (!strcmp(argv[i], "--flat") && i + 1 < argc) cfg.flat_path = argv[++i];
        else if (!strcmp(argv[i], "--memo-off")) cfg.memo_off = true;
        else if (!strcmp(argv[i], "--controls")) do_controls = true;
        else if (!strcmp(argv[i], "--quiet-verdict")) quiet = true;
        else if (!strcmp(argv[i], "--iters") && i + 1 < argc) iters = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--limit") && i + 1 < argc) cfg.work_limit = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--max-stmts") && i + 1 < argc) cfg.max_stmts = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if ((!strcmp(argv[i], "--file") || !strcmp(argv[i], "--proof-only")) && i + 1 < argc && nfiles < 512) {
            specs[nfiles] = NULL; files[nfiles] = argv[++i]; nfiles++;
        } else if (!strcmp(argv[i], "--pair") && i + 2 < argc && nfiles < 512) {
            specs[nfiles] = argv[++i]; files[nfiles] = argv[++i]; nfiles++;
        } else if (!strcmp(argv[i], "--spec-only") && i + 1 < argc && nfiles < 512) {
            specs[nfiles] = argv[++i]; files[nfiles] = NULL; nfiles++;
        }
#ifndef MM0P_COMPILED_ONLY
        else if (!strcmp(argv[i], "--verify-ref")) cfg.verify_ref = true;
        else if (!strcmp(argv[i], "--verify-ref-max") && i + 1 < argc) cfg.verify_ref_max = (uint32_t)strtoul(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--ref-backend") && i + 1 < argc) {
            const char *b = argv[++i];
            if (!strcmp(b, "c")) cfg.backend = TR_BACKEND_C;
            else if (!strcmp(b, "x86")) cfg.backend = TR_BACKEND_X86;
            else if (!strcmp(b, "checked")) cfg.backend = TR_BACKEND_CHECKED;
            else die("--ref-backend expects c|x86|checked");
        }
#endif
        else { fprintf(stderr, "Unknown option: %s\n", argv[i]); return 2; }
    }

#ifndef MM0P_COMPILED_ONLY
    IProg prog = {0};
    if (cfg.is_interp) {
        cfg.trc = tr_ctx_new();
        iprog_load(cfg.trc, cfg.flat_path, &prog);
        cfg.prog = &prog;
        if (!quiet) printf("Loaded %s: %u flat rules, %u init rows\n\n", cfg.flat_path, prog.nrules, prog.ninit);
    }
#endif
    bool ok = true;
    if (do_controls) ok &= run_controls(&cfg);
    for (int i = 0; i < nfiles; i++) ok &= run_mmu_pair(&cfg, specs[i], files[i], iters, quiet);
#ifndef MM0P_COMPILED_ONLY
    if (cfg.is_interp) { iprog_free(&prog); tr_ctx_free(cfg.trc); }
#endif
    return (quiet || ok) ? 0 : 1;
}
