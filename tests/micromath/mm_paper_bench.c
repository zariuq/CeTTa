/* Parked with rulec (2026-12-09): this kernel's modes no longer say export, so rulec emits none of the entry points this harness calls. */
/*
 * mm_paper_bench.c — Dual compiled C11 + interpreted tcalc/reference harness
 * for the Micromath declarative paper kernel (tests/micromath/micromath_paper.tcalc).
 *
 * Strictly syntactic snapshot v4 and proof v1 LEB128 stream decoder
 * (zero object-logic decisions in C; zero hardcoded mmp_SYM_* enum constants —
 * every symbol is interned by spelling; all slot version & step hints are
 * untrusted and verified inside the kernel).
 *
 * Interpreted mode uses a persistent tr_state with O(step) undo-tail retraction
 * of ephemeral atoms (cmd-*, ask-*, ret-*, step-out), producing a world
 * identical to fresh-per-step seeding (verifiable via --fresh-state).
 */
#define _POSIX_C_SOURCE 200809L
#include <ctype.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "micromath_paper_gen.h"

#ifndef MMP_COMPILED_ONLY
#include "tcalc_engine.h"
#endif

#ifdef MMP_WITH_STOCK_KERNEL
#include "kernel.h"
#endif

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
}

static void die(const char *msg) {
    fprintf(stderr, "mm_paper_bench: %s\n", msg);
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

static uint64_t mix64(uint64_t x) {
    x ^= x >> 30; x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27; x *= UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static uint8_t *read_entire_file(const char *path, size_t *len_out) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return NULL; }
    rewind(f);
    uint8_t *buf = (uint8_t *)xmalloc((size_t)sz + 1u);
    size_t got = fread(buf, 1u, (size_t)sz, f);
    fclose(f);
    if (got != (size_t)sz) { free(buf); return NULL; }
    buf[got] = 0;
    *len_out = got;
    return buf;
}

#ifndef MMP_COMPILED_ONLY
static char *xstrndup(const char *s, size_t n) {
    char *r = (char *)xmalloc(n + 1u);
    memcpy(r, s, n);
    r[n] = '\0';
    return r;
}
static char *xstrdup(const char *s) { return xstrndup(s, strlen(s)); }

/* =========================================================================
 * Part A. Interpreted tcalc/reference Semi-Naive MRV Fixpoint Driver
 *         (supports C11, x86-64, lockstep CHECKED, tc_find_matches audit,
 *          and O(step) undo-tail ephemeral retraction vs --fresh-state)
 * ========================================================================= */
typedef struct FSx {
    bool is_list;
    char *atom;
    struct FSx **items;
    uint32_t n, cap;
} FSx;

static void fsx_free(FSx *x) {
    if (!x) return;
    free(x->atom);
    for (uint32_t i = 0; i < x->n; i++) fsx_free(x->items[i]);
    free(x->items);
    free(x);
}

static void fsx_skip(const char *s, size_t len, size_t *p) {
    while (*p < len) {
        unsigned char c = (unsigned char)s[*p];
        if (c == ';') {
            while (*p < len && s[*p] != '\n') (*p)++;
        } else if (isspace(c)) {
            (*p)++;
        } else break;
    }
}

static FSx *fsx_parse_one(const char *s, size_t len, size_t *p) {
    fsx_skip(s, len, p);
    if (*p >= len) return NULL;
    if (s[*p] == '(') {
        (*p)++;
        FSx *L = (FSx *)xcalloc(1u, sizeof(FSx));
        L->is_list = true;
        for (;;) {
            fsx_skip(s, len, p);
            if (*p >= len) die("unterminated flat s-expr");
            if (s[*p] == ')') { (*p)++; return L; }
            FSx *ch = fsx_parse_one(s, len, p);
            if (L->n == L->cap) {
                L->cap = L->cap ? L->cap * 2u : 8u;
                L->items = (FSx **)xrealloc(L->items, L->cap * sizeof(FSx *));
            }
            L->items[L->n++] = ch;
        }
    }
    if (s[*p] == ')') die("unexpected ')' in flat s-expr");
    size_t st = *p;
    while (*p < len && !isspace((unsigned char)s[*p]) && s[*p] != '(' && s[*p] != ')' && s[*p] != ';')
        (*p)++;
    FSx *A = (FSx *)xcalloc(1u, sizeof(FSx));
    A->atom = xstrndup(s + st, *p - st);
    return A;
}

typedef struct { char **names; uint32_t n, cap; } LocTab;
static uint32_t loctab_get(LocTab *T, const char *name) {
    for (uint32_t i = 0; i < T->n; i++) if (strcmp(T->names[i], name) == 0) return i;
    if (T->n == T->cap) {
        T->cap = T->cap ? T->cap * 2u : 16u;
        T->names = (char **)xrealloc(T->names, T->cap * sizeof(char *));
    }
    T->names[T->n] = xstrdup(name);
    return T->n++;
}
static void loctab_free(LocTab *T) {
    for (uint32_t i = 0; i < T->n; i++) free(T->names[i]);
    free(T->names);
}

static tr_term fsx_to_tr(tr_ctx *ctx, const FSx *x, LocTab *lt) {
    if (!x->is_list) {
        if (x->atom[0] == '$') {
            if (!lt) die("variable outside rule");
            return tr_local(ctx, loctab_get(lt, x->atom));
        }
        if (x->atom[0] == '^' && isdigit((unsigned char)x->atom[1])) {
            return tr_bvar(ctx, (uint64_t)strtoull(x->atom + 1, NULL, 10));
        }
        return tr_const(ctx, x->atom);
    }
    if (x->n == 0 || x->items[0]->is_list) die("bad app in flat rule");
    const char *hd = x->items[0]->atom;
    if (strcmp(hd, "lam") == 0 && x->n == 2)
        return tr_lam(ctx, fsx_to_tr(ctx, x->items[1], lt));
    uint32_t ar = x->n - 1u;
    tr_term st_args[16] = {0};
    tr_term *args = ar <= 16u ? st_args : (tr_term *)xcalloc(ar, sizeof(tr_term));
    for (uint32_t i = 0; i < ar; i++) args[i] = fsx_to_tr(ctx, x->items[i + 1u], lt);
    uint32_t sym = tr_symbol(ctx, hd, ar);
    tr_term r = tr_app(ctx, sym, args);
    if (args != st_args) free(args);
    return r;
}

#define IR_MAX_TAKES  8u
#define IR_MAX_READS  32u
#define IR_MAX_MAKES  16u
#define IR_MAX_GUARDS 16u
#define IR_MAX_LOCALS 64u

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

typedef struct { uint32_t *rule_idx, *leg_idx; uint32_t count, cap; } ITrig;

typedef struct {
    IRule *rules; uint32_t nrules, cap;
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
    char *src = (char *)read_entire_file(path, &len);
    if (!src) { fprintf(stderr, "Cannot read %s\n", path); exit(2); }
    size_t pos = 0;
    for (;;) {
        FSx *x = fsx_parse_one(src, len, &pos);
        if (!x) break;
        if (x->is_list && x->n >= 1 && !x->items[0]->is_list &&
            (strcmp(x->items[0]->atom, "store") == 0 ||
             strcmp(x->items[0]->atom, "native-binder") == 0)) {
            fsx_free(x);
            continue;
        }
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
                } else die("unknown flat rule clause");
            }
            if (lt.n > IR_MAX_LOCALS) die("IR_MAX_LOCALS exceeded");
            R->nlocals = lt.n;
            loctab_free(&lt);
            uint32_t ridx = P->nrules++;
            for (uint32_t i = 0; i < R->ntakes; i++) iprog_add_trig(P, R->take_syms[i], ridx, i);
            for (uint32_t i = 0; i < R->nreads; i++) iprog_add_trig(P, R->read_syms[i], ridx, R->ntakes + i);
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
            .guards = R->nguards ? R->guards : NULL, .nguards = R->nguards,
            .guard_exts = R->nguards ? R->guard_exts : NULL,
        };
    }
    P->tc_prog = (tc_program){.rules = P->tc_rules, .nrules = P->nrules};
}

static void iprog_free(IProg *P) {
    for (uint32_t i = 0; i < P->nrules; i++) free(P->rules[i].name);
    free(P->rules);
    for (uint32_t i = 0; i < P->max_sym; i++) {
        free(P->triggers[i].rule_idx);
        free(P->triggers[i].leg_idx);
    }
    free(P->triggers);
    free(P->tc_rules);
    memset(P, 0, sizeof *P);
}

#define IARG_BITS 18u
#define IARG_SZ   (1u << IARG_BITS)
#define IARG_MASK (IARG_SZ - 1u)

typedef struct {
    uint64_t key;
    tr_term term;
    tr_occ occ;
    uint32_t next;
    uint32_t hslot;
} IArgEnt;

typedef struct { tr_term *terms; tr_occ *occs; uint32_t count, cap; } IBucket;

typedef struct {
    tr_term *keys; tr_occ *vals; uint32_t cap, slots_used, live_count;
    IBucket *buckets; uint32_t nbuckets;
    uint32_t *arg_head;
    IArgEnt *arg_pool; uint32_t arg_pool_len, arg_pool_cap;
    tr_term *q_terms; tr_occ *q_occs; uint32_t q_head, q_tail, q_cap;
    /* Undo log for O(step) rollback of non-persistent rows */
    tr_term *log_terms; uint32_t *log_syms; uint32_t log_len, log_cap;
} IStoreIdx;

static void isidx_init(IStoreIdx *I) {
    memset(I, 0, sizeof *I);
    I->cap = 4096u;
    I->keys = (tr_term *)xmalloc(I->cap * sizeof(tr_term));
    I->vals = (tr_occ *)xcalloc(I->cap, sizeof(tr_occ));
    for (uint32_t i = 0; i < I->cap; i++) I->keys[i] = TR_NONE;
    I->arg_head = (uint32_t *)xcalloc(IARG_SZ, sizeof(uint32_t));
    I->arg_pool_cap = 8192u;
    I->arg_pool = (IArgEnt *)xmalloc(I->arg_pool_cap * sizeof(IArgEnt));
    I->arg_pool_len = 1u;
    I->q_cap = 2048u;
    I->q_terms = (tr_term *)xmalloc(I->q_cap * sizeof(tr_term));
    I->q_occs = (tr_occ *)xmalloc(I->q_cap * sizeof(tr_occ));
    I->log_cap = 2048u;
    I->log_terms = (tr_term *)xmalloc(I->log_cap * sizeof(tr_term));
    I->log_syms = (uint32_t *)xmalloc(I->log_cap * sizeof(uint32_t));
}

static void isidx_free(IStoreIdx *I) {
    free(I->keys); free(I->vals);
    for (uint32_t i = 0; i < I->nbuckets; i++) { free(I->buckets[i].terms); free(I->buckets[i].occs); }
    free(I->buckets);
    free(I->arg_head); free(I->arg_pool);
    free(I->q_terms); free(I->q_occs);
    free(I->log_terms); free(I->log_syms);
    memset(I, 0, sizeof *I);
}

static void isidx_rehash(IStoreIdx *I) {
    uint32_t nc = (I->live_count * 4u >= I->cap) ? I->cap * 2u : I->cap;
    tr_term *nk = (tr_term *)xmalloc(nc * sizeof(tr_term));
    tr_occ *nv = (tr_occ *)xcalloc(nc, sizeof(tr_occ));
    for (uint32_t i = 0; i < nc; i++) nk[i] = TR_NONE;
    uint32_t mask = nc - 1u, used = 0;
    for (uint32_t i = 0; i < I->cap; i++) {
        if (I->keys[i] != TR_NONE && I->vals[i] != 0) {
            uint32_t sl = (uint32_t)mix64((uint64_t)I->keys[i]) & mask;
            while (nk[sl] != TR_NONE) sl = (sl + 1u) & mask;
            nk[sl] = I->keys[i]; nv[sl] = I->vals[i]; used++;
        }
    }
    free(I->keys); free(I->vals);
    I->keys = nk; I->vals = nv; I->cap = nc;
    I->slots_used = used; I->live_count = used;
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

static void isidx_del_key(IStoreIdx *I, tr_term t) {
    uint32_t mask = I->cap - 1u;
    uint32_t sl = (uint32_t)mix64((uint64_t)t) & mask;
    while (I->keys[sl] != TR_NONE) {
        if (I->keys[sl] == t) {
            if (I->vals[sl] != 0) { I->vals[sl] = 0; I->live_count--; }
            return;
        }
        sl = (sl + 1u) & mask;
    }
}

static uint64_t iarg_key(uint32_t sym, uint32_t pos, tr_term arg) {
    return ((uint64_t)sym << 36) ^ ((uint64_t)pos << 32) ^ (uint64_t)arg;
}
static uint32_t iarg_slot(uint64_t k) { return (uint32_t)mix64(k) & IARG_MASK; }

static bool isidx_add(IStoreIdx *I, const tr_ctx *ctx, tr_term t, tr_occ occ, bool enq, bool record_log) {
    if ((I->slots_used + 1u) * 2u >= I->cap) isidx_rehash(I);
    uint32_t mask = I->cap - 1u;
    uint32_t sl = (uint32_t)mix64((uint64_t)t) & mask;
    while (I->keys[sl] != TR_NONE) {
        if (I->keys[sl] == t) {
            if (I->vals[sl] != 0) return false;
            I->vals[sl] = occ; I->live_count++;
            goto index_it;
        }
        sl = (sl + 1u) & mask;
    }
    I->keys[sl] = t; I->vals[sl] = occ; I->slots_used++; I->live_count++;
index_it:;
    uint32_t bsym = UINT32_MAX;
    if (tr_term_kind(ctx, t) == TR_APP) {
        uint32_t sym = tr_term_symbol(ctx, t);
        bsym = sym;
        if (sym >= I->nbuckets) {
            uint32_t old = I->nbuckets, nw = sym + 128u;
            I->buckets = (IBucket *)xrealloc(I->buckets, nw * sizeof(IBucket));
            memset(I->buckets + old, 0, (nw - old) * sizeof(IBucket));
            I->nbuckets = nw;
        }
        IBucket *B = &I->buckets[sym];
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
            if (I->arg_pool_len == I->arg_pool_cap) {
                I->arg_pool_cap *= 2u;
                I->arg_pool = (IArgEnt *)xrealloc(I->arg_pool, I->arg_pool_cap * sizeof(IArgEnt));
            }
            uint32_t eid = I->arg_pool_len++;
            I->arg_pool[eid] = (IArgEnt){ak, t, occ, I->arg_head[as], as};
            I->arg_head[as] = eid;
        }
    }
    if (record_log) {
        if (I->log_len == I->log_cap) {
            I->log_cap *= 2u;
            I->log_terms = (tr_term *)xrealloc(I->log_terms, I->log_cap * sizeof(tr_term));
            I->log_syms = (uint32_t *)xrealloc(I->log_syms, I->log_cap * sizeof(uint32_t));
        }
        I->log_terms[I->log_len] = t;
        I->log_syms[I->log_len] = bsym;
        I->log_len++;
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

static void isidx_rollback(IStoreIdx *I, uint32_t arg_mark, uint32_t log_mark) {
    while (I->arg_pool_len > arg_mark) {
        const IArgEnt *E = &I->arg_pool[--I->arg_pool_len];
        I->arg_head[E->hslot] = E->next;
    }
    while (I->log_len > log_mark) {
        I->log_len--;
        uint32_t sym = I->log_syms[I->log_len];
        if (sym != UINT32_MAX) I->buckets[sym].count--;
        isidx_del_key(I, I->log_terms[I->log_len]);
    }
    I->q_head = 0; I->q_tail = 0;
}

static void isidx_remove_persistent(IStoreIdx *I, const tr_ctx *ctx, tr_term t, tr_occ occ) {
    if (isidx_get(I, t) == occ) isidx_del_key(I, t);
    if (tr_term_kind(ctx, t) != TR_APP) return;
    uint32_t sym = tr_term_symbol(ctx, t);
    if (sym < I->nbuckets) {
        IBucket *B = &I->buckets[sym];
        for (uint32_t i = B->count; i > 0u; i--) {
            if (B->occs[i - 1u] == occ) {
                B->count--;
                B->terms[i - 1u] = B->terms[B->count];
                B->occs[i - 1u] = B->occs[B->count];
                break;
            }
        }
    }
    uint32_t ar = tr_term_arity(ctx, t);
    uint32_t mpos = ar < 4u ? ar : 4u;
    for (uint32_t pos = 0; pos < mpos; pos++) {
        uint64_t ak = iarg_key(sym, pos, tr_term_arg(ctx, t, pos));
        uint32_t *pp = &I->arg_head[iarg_slot(ak)];
        while (*pp) {
            IArgEnt *E = &I->arg_pool[*pp];
            if (E->occ == occ && E->key == ak) { *pp = E->next; break; }
            pp = &E->next;
        }
    }
}

typedef struct {
    uint64_t attempts, firings, firings_fo, firings_apply, firings_text, firings_absent;
    uint64_t derived_atoms, fire_ns, ref_checks, ref_skipped, ref_mismatches;
    bool budget_hit;
} IStats;

static void istats_add(IStats *d, const IStats *s) {
    d->attempts += s->attempts; d->firings += s->firings;
    d->firings_fo += s->firings_fo; d->firings_apply += s->firings_apply;
    d->firings_text += s->firings_text; d->firings_absent += s->firings_absent;
    d->derived_atoms += s->derived_atoms; d->fire_ns += s->fire_ns;
    d->ref_checks += s->ref_checks; d->ref_skipped += s->ref_skipped;
    d->ref_mismatches += s->ref_mismatches;
}

static bool ipat_match(const tr_ctx *ctx, const IProg *P, tr_term pat, tr_term val,
                       tr_term *env, bool *bnd) {
    tr_kind pk = tr_term_kind(ctx, pat);
    if (pk == TR_LOCAL) {
        uint32_t id = tr_term_index(ctx, pat);
        if (!bnd[id]) { bnd[id] = true; env[id] = val; return true; }
        return env[id] == val;
    }
    if (pk == TR_APP) {
        uint32_t s = tr_term_symbol(ctx, pat);
        if (s == P->sym_apply || s == P->sym_text) return true;
        if (tr_term_kind(ctx, val) != TR_APP || tr_term_symbol(ctx, val) != s) return false;
        uint32_t ar = tr_term_arity(ctx, pat);
        for (uint32_t i = 0; i < ar; i++)
            if (!ipat_match(ctx, P, tr_term_arg(ctx, pat, i), tr_term_arg(ctx, val, i), env, bnd))
                return false;
        return true;
    }
    return pat == val;
}

static tr_term iinst_preview(tr_ctx *ctx, const IProg *P, tr_term pat,
                             const tr_term *env, const bool *bnd) {
    tr_kind pk = tr_term_kind(ctx, pat);
    if (pk == TR_LOCAL) {
        uint32_t id = tr_term_index(ctx, pat);
        return bnd[id] ? env[id] : TR_NONE;
    }
    if (pk == TR_APP) {
        uint32_t s = tr_term_symbol(ctx, pat);
        if (s == P->sym_apply || s == P->sym_text) return TR_NONE;
        uint32_t ar = tr_term_arity(ctx, pat);
        tr_term st_a[16] = {0};
        tr_term *a = ar <= 16u ? st_a : (tr_term *)xcalloc(ar, sizeof(tr_term));
        for (uint32_t i = 0; i < ar; i++) {
            a[i] = iinst_preview(ctx, P, tr_term_arg(ctx, pat, i), env, bnd);
            if (a[i] == TR_NONE) { if (a != st_a) free(a); return TR_NONE; }
        }
        tr_term r = tr_app(ctx, s, a);
        if (a != st_a) free(a);
        return r;
    }
    return pat;
}

static bool iabsent_ok(tr_ctx *ctx, const IProg *P, const IStoreIdx *idx,
                       tr_term pat, const tr_term *env, const bool *bnd) {
    tr_term gp = iinst_preview(ctx, P, pat, env, bnd);
    if (gp != TR_NONE) return isidx_get(idx, gp) == 0;
    if (tr_term_kind(ctx, pat) != TR_APP) return true;
    uint32_t sym = tr_term_symbol(ctx, pat);
    if (sym >= idx->nbuckets || idx->buckets[sym].count == 0) return true;
    uint32_t ar = tr_term_arity(ctx, pat);
    if (ar >= 1u) {
        tr_term k0 = iinst_preview(ctx, P, tr_term_arg(ctx, pat, 0), env, bnd);
        if (k0 != TR_NONE) {
            uint64_t ak = iarg_key(sym, 0u, k0);
            for (uint32_t eid = idx->arg_head[iarg_slot(ak)]; eid; eid = idx->arg_pool[eid].next) {
                if (idx->arg_pool[eid].key != ak) continue;
                if (isidx_get(idx, idx->arg_pool[eid].term) != idx->arg_pool[eid].occ) continue;
                tr_term e2[IR_MAX_LOCALS]; bool b2[IR_MAX_LOCALS];
                memcpy(e2, env, sizeof e2); memcpy(b2, bnd, sizeof b2);
                if (ipat_match(ctx, P, pat, idx->arg_pool[eid].term, e2, b2)) return false;
            }
            return true;
        }
    }
    const IBucket *B = &idx->buckets[sym];
    for (uint32_t i = 0; i < B->count; i++) {
        if (isidx_get(idx, B->terms[i]) != B->occs[i]) continue;
        tr_term e2[IR_MAX_LOCALS]; bool b2[IR_MAX_LOCALS];
        memcpy(e2, env, sizeof e2); memcpy(b2, bnd, sizeof b2);
        if (ipat_match(ctx, P, pat, B->terms[i], e2, b2)) return false;
    }
    return true;
}

static void iretract_occ(tr_state *st, tr_occ occ) {
    tr_term lbl = TR_NONE;
    if (!tr_present(st, occ, &lbl)) return;
    tr_use du = {lbl, occ};
    tr_firing df; memset(&df, 0, sizeof df); df.takes = &du; df.ntakes = 1;
    tr_firing_ext de; memset(&de, 0, sizeof de);
    tr_result dr; memset(&dr, 0, sizeof dr);
    if (tr_fire_ext(st, &df, &de, &dr) != TR_ADMITTED) die("iretract_occ failed");
}

typedef struct {
    tr_ctx *ctx; tr_state *st; const IProg *P; IStoreIdx *idx; IStats *stats;
    const IRule *R; uint32_t nlegs; tr_occ occs[64];
    uint64_t step_firings, step_limit;
    uint32_t step_out_sym;
    tr_term cmd_term; tr_occ cmd_occ;
    bool committed;
    tr_term *taken_t; tr_occ *taken_o; uint32_t *ntaken; uint32_t max_taken;
} IJoin;

static void ifire_match(IJoin *J, const tr_term *env, const bool *bnd) {
    const IRule *R = J->R;
    if (J->step_limit && J->step_firings >= J->step_limit) { J->stats->budget_hit = true; return; }
    for (uint32_t g = 0; g < R->nguards; g++) {
        if (R->guards[g].kind == TR_G_DIFFERENT) {
            tr_term a = iinst_preview(J->ctx, J->P, R->guards[g].a, env, bnd);
            tr_term b = iinst_preview(J->ctx, J->P, R->guards[g].b, env, bnd);
            if (a != TR_NONE && b != TR_NONE && a == b) return;
        } else if (R->guards[g].kind == TR_G_NONE) {
            if (!iabsent_ok(J->ctx, J->P, J->idx, R->guards[g].a, env, bnd)) return;
        }
    }
    if (R->ntakes == 0) {
        bool all_in = true;
        for (uint32_t m = 0; m < R->nmakes; m++) {
            tr_term mt = iinst_preview(J->ctx, J->P, R->makes[m], env, bnd);
            if (mt == TR_NONE || isidx_get(J->idx, mt) == 0) { all_in = false; break; }
        }
        if (all_in) return;
    }
    tr_use takes[IR_MAX_TAKES], reads[IR_MAX_READS];
    tr_term taken_lbls[IR_MAX_TAKES];
    for (uint32_t i = 0; i < R->ntakes; i++) {
        tr_term tmp = TR_NONE;
        if (!tr_present(J->st, J->occs[i], &tmp)) return;
        for (uint32_t p = 0; p < i; p++) if (J->occs[p] == J->occs[i]) return;
        taken_lbls[i] = tmp;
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
        for (uint32_t i = 0; i < R->ntakes; i++) {
            isidx_del_key(J->idx, taken_lbls[i]);
            if (J->ntaken) {
                if (*J->ntaken >= J->max_taken) die("too many taken atoms in single step");
                J->taken_t[*J->ntaken] = taken_lbls[i];
                J->taken_o[*J->ntaken] = J->occs[i];
                (*J->ntaken)++;
            }
        }
        bool saw_step_out = false;
        for (uint32_t m = 0; m < R->nmakes; m++) {
            tr_term lbl = TR_NONE;
            if (tr_present(J->st, made_o[m], &lbl)) {
                if (J->step_out_sym != UINT32_MAX && tr_term_kind(J->ctx, lbl) == TR_APP &&
                    tr_term_symbol(J->ctx, lbl) == J->step_out_sym)
                    saw_step_out = true;
                if (isidx_add(J->idx, J->ctx, lbl, made_o[m], true, true))
                    J->stats->derived_atoms++;
                else
                    iretract_occ(J->st, made_o[m]);
            }
        }
        if (saw_step_out && J->cmd_occ != 0) {
            /* Consume linear command trigger after atomic admission commit so
             * in-place take-and-republish rules cannot re-trigger on their own output. */
            iretract_occ(J->st, J->cmd_occ);
            isidx_del_key(J->idx, J->cmd_term);
            J->committed = true;
        }
    }
}

static void ijoin_rec(IJoin *J, uint64_t done_mask, const tr_term *env_in, const bool *bnd_in) {
    if (J->step_limit && J->step_firings >= J->step_limit) { J->stats->budget_hit = true; return; }
    const IRule *R = J->R;
    int pick_leg = -1, pick_pos = -1;
    uint64_t pick_key = 0;
    uint32_t pick_cnt = UINT32_MAX;
    for (uint32_t leg = 0; leg < J->nlegs; leg++) {
        if (done_mask & (1ull << leg)) continue;
        tr_term pat = leg < R->ntakes ? R->takes[leg] : R->reads[leg - R->ntakes];
        uint32_t sym = leg < R->ntakes ? R->take_syms[leg] : R->read_syms[leg - R->ntakes];
        tr_term gp = iinst_preview(J->ctx, J->P, pat, env_in, bnd_in);
        if (gp != TR_NONE) {
            tr_occ occ = isidx_get(J->idx, gp);
            if (occ == 0) return;
            J->occs[leg] = occ;
            done_mask |= (1ull << leg);
            continue;
        }
        if (sym >= J->idx->nbuckets || J->idx->buckets[sym].count == 0) return;
        uint32_t best_cnt = J->idx->buckets[sym].count;
        int best_pos = -1; uint64_t best_key = 0;
        uint32_t ar = tr_term_arity(J->ctx, pat);
        uint32_t mpos = ar < 4u ? ar : 4u;
        for (int pos = (int)mpos - 1; pos >= 0; pos--) {
            tr_term gv = iinst_preview(J->ctx, J->P, tr_term_arg(J->ctx, pat, (uint32_t)pos), env_in, bnd_in);
            if (gv != TR_NONE) {
                uint64_t ak = iarg_key(sym, (uint32_t)pos, gv);
                uint32_t c = 0, cap = best_cnt < pick_cnt ? best_cnt : pick_cnt;
                for (uint32_t eid = J->idx->arg_head[iarg_slot(ak)]; eid && c < cap; eid = J->idx->arg_pool[eid].next)
                    if (J->idx->arg_pool[eid].key == ak &&
                        isidx_get(J->idx, J->idx->arg_pool[eid].term) == J->idx->arg_pool[eid].occ) c++;
                if (c < cap) { best_cnt = c; best_pos = pos; best_key = ak; if (c == 0u) return; if (c == 1u) break; }
            }
        }
        if (best_cnt == 0u) return;
        if (best_cnt < pick_cnt) { pick_cnt = best_cnt; pick_leg = (int)leg; pick_pos = best_pos; pick_key = best_key; if (pick_cnt == 1u) break; }
    }
    if (pick_leg < 0) { ifire_match(J, env_in, bnd_in); return; }

    tr_term pat = (uint32_t)pick_leg < R->ntakes ? R->takes[pick_leg] : R->reads[(uint32_t)pick_leg - R->ntakes];
    uint32_t sym = (uint32_t)pick_leg < R->ntakes ? R->take_syms[pick_leg] : R->read_syms[(uint32_t)pick_leg - R->ntakes];
    tr_term st_t[64] = {0}; tr_occ st_o[64] = {0};
    uint32_t cnt = pick_cnt;
    tr_term *ts = cnt <= 64u ? st_t : (tr_term *)xcalloc(cnt, sizeof(tr_term));
    tr_occ *os = cnt <= 64u ? st_o : (tr_occ *)xcalloc(cnt, sizeof(tr_occ));
    uint32_t got = 0;
    if (pick_pos >= 0) {
        for (uint32_t eid = J->idx->arg_head[iarg_slot(pick_key)]; eid && got < cnt; eid = J->idx->arg_pool[eid].next)
            if (J->idx->arg_pool[eid].key == pick_key &&
                isidx_get(J->idx, J->idx->arg_pool[eid].term) == J->idx->arg_pool[eid].occ) {
                ts[got] = J->idx->arg_pool[eid].term; os[got] = J->idx->arg_pool[eid].occ; got++;
            }
    } else {
        const IBucket *B = &J->idx->buckets[sym];
        for (uint32_t i = 0; i < B->count && got < cnt; i++) {
            if (isidx_get(J->idx, B->terms[i]) != B->occs[i]) continue;
            ts[got] = B->terms[i]; os[got] = B->occs[i]; got++;
        }
    }
    uint64_t next_mask = done_mask | (1ull << (uint32_t)pick_leg);
    for (uint32_t i = 0; i < got; i++) {
        tr_term env[IR_MAX_LOCALS]; bool bnd[IR_MAX_LOCALS];
        memcpy(env, env_in, R->nlocals * sizeof(tr_term));
        memcpy(bnd, bnd_in, R->nlocals * sizeof(bool));
        if (ipat_match(J->ctx, J->P, pat, ts[i], env, bnd)) {
            J->occs[pick_leg] = os[i];
            ijoin_rec(J, next_mask, env, bnd);
        }
    }
    if (cnt > 64u) { free(ts); free(os); }
}

static tr_occ iseed_row(tr_state *st, IStoreIdx *idx, tr_term row, bool enq, bool record_log) {
    tr_occ ex = isidx_get(idx, row);
    if (ex != 0) return ex;
    tr_make mk = {row, 0, 0};
    tr_firing f; memset(&f, 0, sizeof f); f.makes = &mk; f.nmakes = 1;
    tr_firing_ext ext; memset(&ext, 0, sizeof ext);
    tr_occ mo = 0;
    tr_result res; memset(&res, 0, sizeof res); res.made = &mo;
    if (tr_fire_ext(st, &f, &ext, &res) != TR_ADMITTED) die("iseed_row failed");
    tr_term lbl = TR_NONE;
    if (tr_present(st, mo, &lbl)) isidx_add(idx, tr_state_ctx(st), lbl, mo, enq, record_log);
    return mo;
}

static void irun_fixpoint(tr_state *st, const IProg *P, IStoreIdx *idx, IStats *stats,
                          uint64_t limit, uint32_t step_out_sym, tr_term cmd_term, tr_occ cmd_occ,
                          bool stop_on_commit, tr_term *taken_t, tr_occ *taken_o,
                          uint32_t *ntaken, uint32_t max_taken) {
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
            IJoin J = {ctx, st, P, idx, stats, R, R->ntakes + R->nreads, {0}, sf, limit,
                       step_out_sym, cmd_term, cmd_occ, false, taken_t, taken_o, ntaken, max_taken};
            if (J.nlegs > 64u) die("rule exceeds 64 legs");
            J.occs[leg] = occ;
            ijoin_rec(&J, 1ull << leg, env, bnd);
            sf = J.step_firings;
            if (stop_on_commit && J.committed) return;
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
            fprintf(stderr, "VERIFY-REF MISMATCH: unexhausted rule %s\n", R->name);
            stats->ref_mismatches++;
        }
    }
    tc_match_list_free(&ml);
}

typedef struct {
    tr_ctx *ctx; const IProg *P; tr_backend backend;
    bool verify_ref, fresh_state;
    uint32_t verify_ref_max;
    uint64_t step_limit;
    tr_state *st;
    IStoreIdx sidx;
    tr_term *rows; uint32_t nrows, rcap; /* used only if fresh_state */
    IStats stats;
    /* Interned symbol ids */
    tr_term t_bz, t_none, t_ff, t_tt, t_ok, t_v_inc, t_v_prv, t_v_dis;
    uint32_t s_b0, s_b1, s_app, s_eq, s_pair, s_some, s_roles;
    uint32_t s_op_proj1, s_op_proj2, s_op_refl, s_op_sub1, s_op_sub2;
    uint32_t s_cmd_init, s_cmd_load, s_cmd_lock, s_cmd_opaque;
    uint32_t s_cmd_def_first, s_cmd_def_over, s_cmd_inf_first, s_cmd_inf_over;
    uint32_t s_ask_verdict, s_ret_verdict, s_ask_sread, s_ret_sread, s_step_out;
    uint32_t store_syms[6];
} ISess;

static void isess_init(ISess *I, tr_ctx *ctx, const IProg *P, tr_backend bk,
                       bool vref, uint32_t vref_max, bool fresh, uint64_t limit) {
    memset(I, 0, sizeof *I);
    I->ctx = ctx; I->P = P; I->backend = bk;
    I->verify_ref = vref; I->verify_ref_max = vref_max;
    I->fresh_state = fresh; I->step_limit = limit;
    isidx_init(&I->sidx);
    if (!fresh) {
        I->st = tr_state_new(ctx);
        tr_state_set_backend(I->st, bk);
    }
    I->t_bz = tr_const(ctx, "bz");
    I->t_none = tr_const(ctx, "none");
    I->t_ff = tr_const(ctx, "ff");
    I->t_tt = tr_const(ctx, "tt");
    I->t_ok = tr_const(ctx, "ok");
    I->t_v_inc = tr_const(ctx, "v-inc");
    I->t_v_prv = tr_const(ctx, "v-prv");
    I->t_v_dis = tr_const(ctx, "v-dis");
    I->s_b0 = tr_symbol(ctx, "b0", 1u);
    I->s_b1 = tr_symbol(ctx, "b1", 1u);
    I->s_app = tr_symbol(ctx, "app", 3u);
    I->s_eq = tr_symbol(ctx, "eq", 2u);
    I->s_pair = tr_symbol(ctx, "pair", 2u);
    I->s_some = tr_symbol(ctx, "some", 1u);
    I->s_roles = tr_symbol(ctx, "roles", 3u);
    I->s_op_proj1 = tr_symbol(ctx, "op-proj1", 2u);
    I->s_op_proj2 = tr_symbol(ctx, "op-proj2", 2u);
    I->s_op_refl = tr_symbol(ctx, "op-refl", 1u);
    I->s_op_sub1 = tr_symbol(ctx, "op-sub1", 2u);
    I->s_op_sub2 = tr_symbol(ctx, "op-sub2", 2u);
    I->s_cmd_init = tr_symbol(ctx, "cmd-mm/init-world", 1u);
    I->s_cmd_load = tr_symbol(ctx, "cmd-mm/load-axiom", 2u);
    I->s_cmd_lock = tr_symbol(ctx, "cmd-mm/lock-snapshot", 2u);
    I->s_cmd_opaque = tr_symbol(ctx, "cmd-mm/opaque", 1u);
    I->s_cmd_def_first = tr_symbol(ctx, "cmd-mm/define-first", 3u);
    I->s_cmd_def_over = tr_symbol(ctx, "cmd-mm/define-over", 3u);
    I->s_cmd_inf_first = tr_symbol(ctx, "cmd-mm/infer-first", 2u);
    I->s_cmd_inf_over = tr_symbol(ctx, "cmd-mm/infer-over", 2u);
    I->s_ask_verdict = tr_symbol(ctx, "ask-check-verdict", 1u);
    I->s_ret_verdict = tr_symbol(ctx, "val-check-verdict", 2u);
    I->s_ask_sread = tr_symbol(ctx, "ask-slot-read", 1u);
    I->s_ret_sread = tr_symbol(ctx, "val-slot-read", 2u);
    I->s_step_out = tr_symbol(ctx, "step-out", 2u);
    static const char *const SN[6] = {
        "frontier", "snapshot-locked", "snap-roles", "challenge-def",
        "slot-val", "last-thm"
    };
    for (int i = 0; i < 6; i++) I->store_syms[i] = tr_symbol(ctx, SN[i], 2u);
}

static void isess_free(ISess *I) {
    if (I->st) tr_state_free(I->st);
    isidx_free(&I->sidx);
    free(I->rows);
}

static bool isess_is_store(const ISess *I, uint32_t sym) {
    for (int i = 0; i < 6; i++) if (I->store_syms[i] == sym) return true;
    return false;
}

static bool isess_run_cmd(ISess *I, tr_term cmd) {
    tr_term taken_t[16]; tr_occ taken_o[16]; uint32_t ntaken = 0;
    if (I->fresh_state) {
        tr_state *st = tr_state_new(I->ctx);
        tr_state_set_backend(st, I->backend);
        isidx_rollback(&I->sidx, 1u, 0u);
        for (uint32_t i = 0; i < I->nrows; i++) iseed_row(st, &I->sidx, I->rows[i], false, true);
        tr_occ cmd_occ = iseed_row(st, &I->sidx, cmd, true, true);
        I->stats.budget_hit = false;
        irun_fixpoint(st, I->P, &I->sidx, &I->stats, I->step_limit,
                      I->s_step_out, cmd, cmd_occ, !I->verify_ref,
                      taken_t, taken_o, &ntaken, 16u);
        if (I->verify_ref && !I->stats.budget_hit)
            iverify_ref(st, I->P, &I->sidx, I->verify_ref_max, &I->stats);
        bool ok = (I->s_step_out < I->sidx.nbuckets && I->sidx.buckets[I->s_step_out].count > 0);
        if (ok) {
            for (uint32_t ti = 0; ti < ntaken; ti++) {
                for (uint32_t ri = 0; ri < I->nrows; ri++) {
                    if (I->rows[ri] == taken_t[ti]) {
                        I->rows[ri] = I->rows[--I->nrows];
                        break;
                    }
                }
            }
            for (uint32_t qi = 0; qi < I->sidx.q_tail; qi++) {
                tr_term lbl = TR_NONE;
                if (tr_present(st, I->sidx.q_occs[qi], &lbl) &&
                    tr_term_kind(I->ctx, lbl) == TR_APP &&
                    isess_is_store(I, tr_term_symbol(I->ctx, lbl))) {
                    if (I->nrows == I->rcap) {
                        I->rcap = I->rcap ? I->rcap * 2u : 256u;
                        I->rows = (tr_term *)xrealloc(I->rows, I->rcap * sizeof(tr_term));
                    }
                    I->rows[I->nrows++] = lbl;
                }
            }
        }
        tr_state_free(st);
        return ok;
    }

    uint32_t arg_mark = I->sidx.arg_pool_len;
    uint32_t log_mark = I->sidx.log_len;
    I->sidx.q_head = 0; I->sidx.q_tail = 0;
    tr_occ cmd_occ = iseed_row(I->st, &I->sidx, cmd, true, true);
    I->stats.budget_hit = false;
    irun_fixpoint(I->st, I->P, &I->sidx, &I->stats, I->step_limit,
                  I->s_step_out, cmd, cmd_occ, !I->verify_ref,
                  taken_t, taken_o, &ntaken, 16u);
    if (I->verify_ref && !I->stats.budget_hit)
        iverify_ref(I->st, I->P, &I->sidx, I->verify_ref_max, &I->stats);
    bool ok = (I->s_step_out < I->sidx.nbuckets && I->sidx.buckets[I->s_step_out].count > 0);
    if (!ok && ntaken != 0u) die("refused step mutated store via take");

    tr_term kept_t[16]; tr_occ kept_o[16]; uint32_t nkept = 0;
    for (uint32_t qi = 0; qi < I->sidx.q_tail; qi++) {
        tr_term lbl = I->sidx.q_terms[qi];
        tr_occ occ = I->sidx.q_occs[qi];
        tr_term cur = TR_NONE;
        if (!tr_present(I->st, occ, &cur)) continue;
        if (ok && tr_term_kind(I->ctx, lbl) == TR_APP && isess_is_store(I, tr_term_symbol(I->ctx, lbl))) {
            if (nkept >= 16u) die("too many kept store rows in single step");
            kept_t[nkept] = lbl; kept_o[nkept] = occ; nkept++;
        } else {
            iretract_occ(I->st, occ);
        }
    }
    isidx_rollback(&I->sidx, arg_mark, log_mark);
    for (uint32_t ti = 0; ti < ntaken; ti++)
        isidx_remove_persistent(&I->sidx, I->ctx, taken_t[ti], taken_o[ti]);
    for (uint32_t k = 0; k < nkept; k++)
        isidx_add(&I->sidx, I->ctx, kept_t[k], kept_o[k], false, false);
    return ok;
}

static tr_term isess_query_unary(ISess *I, uint32_t ask_sym, uint32_t ret_sym, tr_term arg) {
    tr_term ask = tr_app(I->ctx, ask_sym, &arg);
    if (I->fresh_state) {
        tr_state *st = tr_state_new(I->ctx);
        tr_state_set_backend(st, I->backend);
        isidx_rollback(&I->sidx, 1u, 0u);
        for (uint32_t i = 0; i < I->nrows; i++) iseed_row(st, &I->sidx, I->rows[i], false, true);
        iseed_row(st, &I->sidx, ask, true, true);
        I->stats.budget_hit = false;
        irun_fixpoint(st, I->P, &I->sidx, &I->stats, I->step_limit,
                      UINT32_MAX, TR_NONE, 0, false, NULL, NULL, NULL, 0u);
        if (I->verify_ref && !I->stats.budget_hit)
            iverify_ref(st, I->P, &I->sidx, I->verify_ref_max, &I->stats);
        tr_term out = TR_NONE;
        if (ret_sym < I->sidx.nbuckets && I->sidx.buckets[ret_sym].count > 0)
            out = tr_term_arg(I->ctx, I->sidx.buckets[ret_sym].terms[0], 1u);
        tr_state_free(st);
        return out;
    }
    uint32_t arg_mark = I->sidx.arg_pool_len;
    uint32_t log_mark = I->sidx.log_len;
    I->sidx.q_head = 0; I->sidx.q_tail = 0;
    iseed_row(I->st, &I->sidx, ask, true, true);
    I->stats.budget_hit = false;
    irun_fixpoint(I->st, I->P, &I->sidx, &I->stats, I->step_limit,
                  UINT32_MAX, TR_NONE, 0, false, NULL, NULL, NULL, 0u);
    if (I->verify_ref && !I->stats.budget_hit)
        iverify_ref(I->st, I->P, &I->sidx, I->verify_ref_max, &I->stats);
    tr_term out = TR_NONE;
    if (ret_sym < I->sidx.nbuckets && I->sidx.buckets[ret_sym].count > 0)
        out = tr_term_arg(I->ctx, I->sidx.buckets[ret_sym].terms[0], 1u);
    for (uint32_t qi = 0; qi < I->sidx.q_tail; qi++) iretract_occ(I->st, I->sidx.q_occs[qi]);
    isidx_rollback(&I->sidx, arg_mark, log_mark);
    return out;
}
#endif /* !MMP_COMPILED_ONLY */

/* =========================================================================
 * Part B. Dual Backend-Neutral Kernel Session (interns every symbol by name)
 * ========================================================================= */
typedef uint64_t UTerm;

#define BIN_CACHE_SZ 16384u

typedef struct {
    bool is_interp, memo_off;
    uint64_t work_limit, step_count;
    mmp_Ctx C;
    TbTerm cs_bz, cs_none, cs_ff, cs_tt, cs_ok, cs_v_inc, cs_v_prv, cs_v_dis;
#ifndef MMP_COMPILED_ONLY
    ISess I;
#endif
    UTerm *bin_cache;
    bool *bin_has;
} MmSess;

static void us_init(MmSess *S, bool is_interp, bool memo_off, uint64_t wl
#ifndef MMP_COMPILED_ONLY
                    , tr_ctx *trc, const IProg *prog, tr_backend bk,
                    bool vref, uint32_t vref_max, bool fresh
#endif
) {
    memset(S, 0, sizeof *S);
    S->is_interp = is_interp; S->memo_off = memo_off; S->work_limit = wl;
    S->bin_cache = (UTerm *)xcalloc(BIN_CACHE_SZ, sizeof(UTerm));
    S->bin_has = (bool *)xcalloc(BIN_CACHE_SZ, sizeof(bool));
    if (!is_interp) {
        mmp_init(&S->C, 8192u);
#ifdef MMP_INDEX_SLOTS
        if (!tb_map_index_small_keys(&S->C.map_slot_val, 8192u)) die("slot index needs an empty map");
#endif
        if (memo_off) S->C.S.memo_mask = 0u;
        S->C.S.work_limit = wl;
        S->cs_bz = tb_sym_intern(&S->C.S, "bz");
        S->cs_none = tb_sym_intern(&S->C.S, "none");
        S->cs_ff = tb_sym_intern(&S->C.S, "ff");
        S->cs_tt = tb_sym_intern(&S->C.S, "tt");
        S->cs_ok = tb_sym_intern(&S->C.S, "ok");
        S->cs_v_inc = tb_sym_intern(&S->C.S, "v-inc");
        S->cs_v_prv = tb_sym_intern(&S->C.S, "v-prv");
        S->cs_v_dis = tb_sym_intern(&S->C.S, "v-dis");
    } else {
#ifdef MMP_COMPILED_ONLY
        die("built with -DMMP_COMPILED_ONLY");
#else
        isess_init(&S->I, trc, prog, bk, vref, vref_max, fresh, wl);
#endif
    }
}

static void us_free(MmSess *S) {
    free(S->bin_cache); free(S->bin_has);
    if (!S->is_interp) mmp_free(&S->C);
#ifndef MMP_COMPILED_ONLY
    else isess_free(&S->I);
#endif
}

static bool us_budget_hit(const MmSess *S) {
    if (!S->is_interp) return S->C.S.exhausted;
#ifndef MMP_COMPILED_ONLY
    return S->I.stats.budget_hit;
#else
    return false;
#endif
}

static UTerm u_sym(MmSess *S, const char *name) {
    if (!S->is_interp) return (UTerm)tb_sym_intern(&S->C.S, name);
#ifndef MMP_COMPILED_ONLY
    return (UTerm)tr_const(S->I.ctx, name);
#else
    return 0;
#endif
}

static UTerm u_tagged_u64(MmSess *S, char pfx, uint64_t n) {
    char buf[32];
    snprintf(buf, sizeof buf, "%c_%" PRIu64, pfx, n);
    return u_sym(S, buf);
}

/* Direct immediate integer slot key in compiled mode (TB_INT tag is disjoint
 * from TB_SYM fallback for slots > TB_IMM_PAY such as UINT64_MAX). */
static inline UTerm u_slot(MmSess *S, uint64_t slot) {
    if (!S->is_interp && slot <= (uint64_t)TB_IMM_PAY)
        return (UTerm)TB_INT((uint32_t)slot);
    return u_tagged_u64(S, 't', slot);
}

static inline UTerm u_ok(MmSess *S) {
#ifndef MMP_COMPILED_ONLY
    return S->is_interp ? (UTerm)S->I.t_ok : (UTerm)S->cs_ok;
#else
    return (UTerm)S->cs_ok;
#endif
}

static UTerm u_bz(MmSess *S) {
#ifndef MMP_COMPILED_ONLY
    return S->is_interp ? (UTerm)S->I.t_bz : (UTerm)S->cs_bz;
#else
    return (UTerm)S->cs_bz;
#endif
}
static UTerm u_none(MmSess *S) {
#ifndef MMP_COMPILED_ONLY
    return S->is_interp ? (UTerm)S->I.t_none : (UTerm)S->cs_none;
#else
    return (UTerm)S->cs_none;
#endif
}

static UTerm u_app1(MmSess *S, uint16_t tag, uint32_t isym, UTerm a0) {
    if (!S->is_interp) return (UTerm)tb_mk1(&S->C.S, tag, (TbTerm)a0);
#ifndef MMP_COMPILED_ONLY
    tr_term a[1] = {(tr_term)a0};
    return (UTerm)tr_app(S->I.ctx, isym, a);
#else
    (void)isym; return 0;
#endif
}
static UTerm u_app2(MmSess *S, uint16_t tag, uint32_t isym, UTerm a0, UTerm a1) {
    if (!S->is_interp) return (UTerm)tb_mk2(&S->C.S, tag, (TbTerm)a0, (TbTerm)a1);
#ifndef MMP_COMPILED_ONLY
    tr_term a[2] = {(tr_term)a0, (tr_term)a1};
    return (UTerm)tr_app(S->I.ctx, isym, a);
#else
    (void)isym; return 0;
#endif
}
static UTerm u_app3(MmSess *S, uint16_t tag, uint32_t isym, UTerm a0, UTerm a1, UTerm a2) {
    if (!S->is_interp) return (UTerm)tb_mk3(&S->C.S, tag, (TbTerm)a0, (TbTerm)a1, (TbTerm)a2);
#ifndef MMP_COMPILED_ONLY
    tr_term a[3] = {(tr_term)a0, (tr_term)a1, (tr_term)a2};
    return (UTerm)tr_app(S->I.ctx, isym, a);
#else
    (void)isym; return 0;
#endif
}

#ifndef MMP_COMPILED_ONLY
#define IS(f) (S->I.f)
#else
#define IS(f) 0u
#endif

static UTerm u_b0(MmSess *S, UTerm n) { return u_app1(S, mmp_TAG_b0_1, IS(s_b0), n); }
static UTerm u_b1(MmSess *S, UTerm n) { return u_app1(S, mmp_TAG_b1_1, IS(s_b1), n); }
static UTerm u_some(MmSess *S, UTerm x) { return u_app1(S, mmp_TAG_some_1, IS(s_some), x); }
static UTerm u_pair(MmSess *S, UTerm a, UTerm b) { return u_app2(S, mmp_TAG_pair_2, IS(s_pair), a, b); }
static UTerm u_app(MmSess *S, UTerm f, UTerm x, UTerm y) { return u_app3(S, mmp_TAG_app_3, IS(s_app), f, x, y); }
static UTerm u_eq(MmSess *S, UTerm o, UTerm f, UTerm x, UTerm y) {
    return u_app2(S, mmp_TAG_eq_2, IS(s_eq), o, u_app(S, f, x, y));
}
static UTerm u_roles(MmSess *S, UTerm tr, UTerm fa, UTerm ch) {
    return u_app3(S, mmp_TAG_roles_3, IS(s_roles), tr, fa, ch);
}
static UTerm u_op_proj1(MmSess *S, UTerm x, UTerm y) { return u_app2(S, mmp_TAG_op_proj1_2, IS(s_op_proj1), x, y); }
static UTerm u_op_proj2(MmSess *S, UTerm x, UTerm y) { return u_app2(S, mmp_TAG_op_proj2_2, IS(s_op_proj2), x, y); }
static UTerm u_op_refl(MmSess *S, UTerm a) { return u_app1(S, mmp_TAG_op_refl_1, IS(s_op_refl), a); }
static UTerm u_op_sub1(MmSess *S, UTerm rm, UTerm ru, UTerm rv, UTerm rx) {
    return u_app2(S, mmp_TAG_op_sub1_2, IS(s_op_sub1), u_pair(S, rm, ru), u_pair(S, rv, rx));
}
static UTerm u_op_sub2(MmSess *S, UTerm rm, UTerm ru, UTerm rv, UTerm rx) {
    return u_app2(S, mmp_TAG_op_sub2_2, IS(s_op_sub2), u_pair(S, rm, ru), u_pair(S, rv, rx));
}

static UTerm u_bin(MmSess *S, uint64_t n) {
    if (n == 0u) return u_bz(S);
    if (n < BIN_CACHE_SZ && S->bin_has[n]) return S->bin_cache[n];
    UTerm hi = u_bin(S, n >> 1);
    UTerm r = (n & 1u) ? u_b1(S, hi) : u_b0(S, hi);
    if (n < BIN_CACHE_SZ) { S->bin_cache[n] = r; S->bin_has[n] = true; }
    return r;
}

static bool act_init_world(MmSess *S, UTerm last) {
    S->step_count++;
    if (!S->is_interp) return mmp_act_cmd_mm_init_world(&S->C, (TbTerm)last);
#ifndef MMP_COMPILED_ONLY
    tr_term a[1] = {(tr_term)last};
    return isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_init, a));
#else
    return false;
#endif
}
static bool act_load_axiom(MmSess *S, UTerm slot, UTerm claim) {
    S->step_count++;
    if (!S->is_interp) return mmp_act_cmd_mm_load_axiom(&S->C, (TbTerm)slot, (TbTerm)claim);
#ifndef MMP_COMPILED_ONLY
    tr_term a[2] = {(tr_term)slot, (tr_term)claim};
    return isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_load, a));
#else
    return false;
#endif
}
static bool act_lock_snapshot(MmSess *S, UTerm rs, UTerm wslot) {
    S->step_count++;
    if (!S->is_interp) return mmp_act_cmd_mm_lock_snapshot(&S->C, (TbTerm)rs, (TbTerm)wslot);
#ifndef MMP_COMPILED_ONLY
    tr_term a[2] = {(tr_term)rs, (tr_term)wslot};
    return isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_lock, a));
#else
    return false;
#endif
}
static bool act_opaque(MmSess *S, UTerm s) {
    S->step_count++;
    if (!S->is_interp) return mmp_act_cmd_mm_opaque(&S->C, (TbTerm)s);
#ifndef MMP_COMPILED_ONLY
    tr_term a[1] = {(tr_term)s};
    return isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_opaque, a));
#else
    return false;
#endif
}
static bool act_define_first(MmSess *S, UTerm s, UTerm rhs, UTerm dest) {
    S->step_count++;
    if (!S->is_interp) return mmp_act_cmd_mm_define_first(&S->C, (TbTerm)s, (TbTerm)rhs, (TbTerm)dest);
#ifndef MMP_COMPILED_ONLY
    tr_term a[3] = {(tr_term)s, (tr_term)rhs, (tr_term)dest};
    return isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_def_first, a));
#else
    return false;
#endif
}
static bool act_define_over(MmSess *S, UTerm s, UTerm rhs, UTerm dest) {
    S->step_count++;
    if (!S->is_interp) return mmp_act_cmd_mm_define_over(&S->C, (TbTerm)s, (TbTerm)rhs, (TbTerm)dest);
#ifndef MMP_COMPILED_ONLY
    tr_term a[3] = {(tr_term)s, (tr_term)rhs, (tr_term)dest};
    return isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_def_over, a));
#else
    return false;
#endif
}
static bool act_infer_first(MmSess *S, UTerm op, UTerm dest) {
    S->step_count++;
    if (!S->is_interp) return mmp_act_cmd_mm_infer_first(&S->C, (TbTerm)op, (TbTerm)dest);
#ifndef MMP_COMPILED_ONLY
    tr_term a[2] = {(tr_term)op, (tr_term)dest};
    return isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_inf_first, a));
#else
    return false;
#endif
}
static bool act_infer_over(MmSess *S, UTerm op, UTerm dest) {
    S->step_count++;
    if (!S->is_interp) return mmp_act_cmd_mm_infer_over(&S->C, (TbTerm)op, (TbTerm)dest);
#ifndef MMP_COMPILED_ONLY
    tr_term a[2] = {(tr_term)op, (tr_term)dest};
    return isess_run_cmd(&S->I, tr_app(S->I.ctx, S->I.s_cmd_inf_over, a));
#else
    return false;
#endif
}

typedef enum { MV_INVALID = 0, MV_PROVEN, MV_DISPROVEN, MV_INCONSISTENT, MV_INCOMPLETE } MmVerdict;

static const char *mv_str(MmVerdict v) {
    switch (v) {
        case MV_PROVEN: return "challenge proven";
        case MV_DISPROVEN: return "challenge disproven";
        case MV_INCONSISTENT: return "Inconsistency proven!";
        case MV_INCOMPLETE: return "incomplete";
        default: return "invalid solution";
    }
}

static MmVerdict query_verdict(MmSess *S, UTerm lp) {
    if (!S->is_interp) {
        TbTerm r = mmp_fn_ask_check_verdict(&S->C, (TbTerm)lp);
        if (S->C.S.exhausted) return MV_INCOMPLETE;
        if (r == TB_NONE) return MV_INVALID;
        if (r == S->cs_v_inc) return MV_INCONSISTENT;
        if (r == S->cs_v_prv) return MV_PROVEN;
        if (r == S->cs_v_dis) return MV_DISPROVEN;
        return MV_INVALID;
    }
#ifndef MMP_COMPILED_ONLY
    tr_term r = isess_query_unary(&S->I, S->I.s_ask_verdict, S->I.s_ret_verdict, (tr_term)lp);
    if (S->I.stats.budget_hit) return MV_INCOMPLETE;
    if (r == TR_NONE) return MV_INVALID;
    if (r == S->I.t_v_inc) return MV_INCONSISTENT;
    if (r == S->I.t_v_prv) return MV_PROVEN;
    if (r == S->I.t_v_dis) return MV_DISPROVEN;
#endif
    return MV_INVALID;
}

static bool query_slot_read(MmSess *S, UTerm ref, UTerm *out) {
    if (!S->is_interp) {
        TbTerm r = mmp_fn_ask_slot_read(&S->C, (TbTerm)ref);
        if (r == TB_NONE) return false;
        *out = (UTerm)r;
        return true;
    }
#ifndef MMP_COMPILED_ONLY
    tr_term r = isess_query_unary(&S->I, S->I.s_ask_sread, S->I.s_ret_sread, (tr_term)ref);
    if (r == TR_NONE) return false;
    *out = (UTerm)r;
    return true;
#else
    (void)ref; (void)out; return false;
#endif
}

/* =========================================================================
 * Part C. Untrusted Slot-Version Hint Table (supports arbitrary uint64_t)
 * ========================================================================= */
typedef struct {
    uint64_t *keys;
    uint32_t *vers; /* 0 = empty/never written, 1 = written at bz, k>=2 = v_{k-1} */
    uint8_t  *used;
    uint32_t cap, count;
} SlotHints;

static void sh_init(SlotHints *H, uint32_t cap) {
    memset(H, 0, sizeof *H);
    H->cap = cap < 64u ? 64u : cap;
    H->keys = (uint64_t *)xcalloc(H->cap, sizeof(uint64_t));
    H->vers = (uint32_t *)xcalloc(H->cap, sizeof(uint32_t));
    H->used = (uint8_t *)xcalloc(H->cap, 1u);
}
static void sh_free(SlotHints *H) { free(H->keys); free(H->vers); free(H->used); memset(H, 0, sizeof *H); }

static void sh_grow(SlotHints *H) {
    uint32_t nc = H->cap * 2u;
    uint64_t *nk = (uint64_t *)xcalloc(nc, sizeof(uint64_t));
    uint32_t *nv = (uint32_t *)xcalloc(nc, sizeof(uint32_t));
    uint8_t  *nu = (uint8_t *)xcalloc(nc, 1u);
    uint32_t mask = nc - 1u;
    for (uint32_t i = 0; i < H->cap; i++) {
        if (H->used[i]) {
            uint32_t sl = (uint32_t)mix64(H->keys[i]) & mask;
            while (nu[sl]) sl = (sl + 1u) & mask;
            nk[sl] = H->keys[i]; nv[sl] = H->vers[i]; nu[sl] = 1u;
        }
    }
    free(H->keys); free(H->vers); free(H->used);
    H->keys = nk; H->vers = nv; H->used = nu; H->cap = nc;
}

static uint32_t sh_get(const SlotHints *H, uint64_t slot) {
    uint32_t mask = H->cap - 1u;
    uint32_t sl = (uint32_t)mix64(slot) & mask;
    while (H->used[sl]) {
        if (H->keys[sl] == slot) return H->vers[sl];
        sl = (sl + 1u) & mask;
    }
    return 0u;
}

static void sh_set(SlotHints *H, uint64_t slot, uint32_t ver) {
    if ((H->count + 1u) * 2u >= H->cap) sh_grow(H);
    uint32_t mask = H->cap - 1u;
    uint32_t sl = (uint32_t)mix64(slot) & mask;
    while (H->used[sl]) {
        if (H->keys[sl] == slot) { H->vers[sl] = ver; return; }
        sl = (sl + 1u) & mask;
    }
    H->used[sl] = 1u; H->keys[sl] = slot; H->vers[sl] = ver; H->count++;
}

static bool slot_written(const MmSess *S, const SlotHints *H, uint64_t slot, UTerm key) {
    if (!S->is_interp) return tb_map_get(&S->C.map_slot_val, (TbTerm)key) != TB_NONE;
    return sh_get(H, slot) != 0u;
}

/* =========================================================================
 * Part D. Syntactic MLMETA v4 Snapshot & MLPROOF v1 LEB128 Stream Replay
 * ========================================================================= */
static bool rd_u64_le(const uint8_t *buf, size_t len, size_t *pos, uint64_t *out) {
    if (*pos + 8u > len) return false;
    uint64_t v = 0;
    for (unsigned i = 0; i < 8u; i++) v |= (uint64_t)buf[*pos + i] << (8u * i);
    *pos += 8u;
    *out = v;
    return true;
}

static bool rd_leb128(const uint8_t *buf, size_t len, size_t *pos, uint64_t *out) {
    uint64_t v = 0;
    for (unsigned sh = 0; sh < 70u; sh += 7u) {
        if (*pos >= len) return false;
        uint8_t b = buf[(*pos)++];
        if (sh == 63u && b > 1u) return false;
        v |= (uint64_t)(b & 127u) << sh;
        if (!(b & 128u)) { *out = v; return true; }
    }
    return false;
}

enum { OP_END = 0, OP_OPAQUE = 1, OP_DEFINE = 2, OP_PROJ1 = 3, OP_PROJ2 = 4,
       OP_REFL = 5, OP_SUB1 = 6, OP_SUB2 = 7 };

static bool act_wire_infer(MmSess *S, uint8_t op, const uint64_t *a, UTerm dest, bool overwrite) {
#ifdef MMP_SPLIT_COMMAND_INPUT
    if (!S->is_interp) {
        /* These entries are generated from the constructor arms of eval-op. */
        S->step_count++;
        TbTerm dest_term = (TbTerm)dest;
#define ADMIT(arm, ...) \
        (overwrite ? mmp_act_cmd_mm_infer_over_##arm(&S->C, __VA_ARGS__, dest_term) \
                   : mmp_act_cmd_mm_infer_first_##arm(&S->C, __VA_ARGS__, dest_term))
        if (op == OP_SUB1 || op == OP_SUB2) {
            TbTerm main = (TbTerm)u_slot(S, a[0]);
            TbTerm left = (TbTerm)u_slot(S, a[1]);
            TbTerm right = (TbTerm)u_slot(S, a[2]);
            TbTerm last = (TbTerm)u_slot(S, a[3]);
            return op == OP_SUB1 ? ADMIT(op_sub1, main, left, right, last)
                                 : ADMIT(op_sub2, main, left, right, last);
        }
        TbTerm x = (TbTerm)u_bin(S, a[0]);
        if (op == OP_REFL) return ADMIT(op_refl, x);
        TbTerm y = (TbTerm)u_bin(S, a[1]);
        return op == OP_PROJ1 ? ADMIT(op_proj1, x, y) : ADMIT(op_proj2, x, y);
#undef ADMIT
    }
#endif
    UTerm wrapped;
    if (op == OP_PROJ1) wrapped = u_op_proj1(S, u_bin(S, a[0]), u_bin(S, a[1]));
    else if (op == OP_PROJ2) wrapped = u_op_proj2(S, u_bin(S, a[0]), u_bin(S, a[1]));
    else if (op == OP_REFL) wrapped = u_op_refl(S, u_bin(S, a[0]));
    else if (op == OP_SUB1) wrapped = u_op_sub1(S, u_slot(S, a[0]), u_slot(S, a[1]),
                                               u_slot(S, a[2]), u_slot(S, a[3]));
    else wrapped = u_op_sub2(S, u_slot(S, a[0]), u_slot(S, a[1]), u_slot(S, a[2]), u_slot(S, a[3]));
    return overwrite ? act_infer_over(S, wrapped, dest) : act_infer_first(S, wrapped, dest);
}

typedef struct {
    uint64_t axioms_loaded, op_opaque, op_define, op_proj1, op_proj2, op_refl, op_sub1, op_sub2;
    uint64_t total_ops;
} ReplayCounts;

static MmVerdict replay_pair(MmSess *S,
                             const uint8_t *snap, size_t snap_len,
                             const uint8_t *prf, size_t prf_len,
                             uint64_t max_steps, ReplayCounts *cnt_out,
                             char *err, size_t esz) {
    if (err && esz) err[0] = '\0';
    ReplayCounts cnt = {0};
    static const uint8_t SMAG[8] = {'M','L','M','E','T','A',0,4};
    static const uint8_t MI_SNAPSHOT[8] = {'M','i','M','A','T','H',0,4};
    bool current_wire = snap_len >= 8u && memcmp(snap, MI_SNAPSHOT, 8u) == 0;
    if (snap_len < 8u || (!current_wire && memcmp(snap, SMAG, 8u) != 0)) {
        if (err) snprintf(err, esz, "bad snapshot header");
        return MV_INVALID;
    }
    size_t sp = 8u;
    uint64_t last_const = 0, nthms = 0;
    if (!rd_u64_le(snap, snap_len, &sp, &last_const) ||
        !rd_u64_le(snap, snap_len, &sp, &nthms)) {
        if (err) snprintf(err, esz, "truncated snapshot counts");
        return MV_INVALID;
    }
    if (nthms > (snap_len - sp) / 32u) {
        if (err) snprintf(err, esz, "truncated snapshot theorems");
        return MV_INVALID;
    }
    size_t thms_off = sp;
    sp += (size_t)nthms * 32u;
    uint64_t r_tr = 0, r_fa = 0, r_ch = 0, ext_bytes = 0;
    if (!rd_u64_le(snap, snap_len, &sp, &r_tr) ||
        !rd_u64_le(snap, snap_len, &sp, &r_fa) ||
        !rd_u64_le(snap, snap_len, &sp, &r_ch) ||
        !rd_u64_le(snap, snap_len, &sp, &ext_bytes)) {
        if (err) snprintf(err, esz, "truncated snapshot roles");
        return MV_INVALID;
    }
    if (ext_bytes != (uint64_t)(snap_len - sp)) {
        if (err) snprintf(err, esz, "snapshot extension framing mismatch");
        return MV_INVALID;
    }

    static const uint8_t PMAG[8] = {'M','L','P','R','O','O','F',1};
    static const uint8_t MI_PROOF[8] = {'M','i','P','R','O','O','F',1};
    if (prf_len < 8u || memcmp(prf, current_wire ? MI_PROOF : PMAG, 8u) != 0) {
        if (err) snprintf(err, esz, "bad proof header");
        return MV_INVALID;
    }

    SlotHints H = {0};
    if (S->is_interp) sh_init(&H, 2048u);
    MmVerdict mv = MV_INVALID;

    if (!act_init_world(S, u_bin(S, last_const))) {
        mv = us_budget_hit(S) ? MV_INCOMPLETE : MV_INVALID;
        if (err) snprintf(err, esz, "init-world refused");
        goto done;
    }

    bool have_wdef = false;
    uint64_t wdef_slot = 0;
    for (uint64_t i = 0; i < nthms; i++) {
        size_t tp = thms_off + (size_t)i * 32u;
        uint64_t o = 0, f = 0, x = 0, y = 0;
        (void)rd_u64_le(snap, snap_len, &tp, &o);
        (void)rd_u64_le(snap, snap_len, &tp, &f);
        (void)rd_u64_le(snap, snap_len, &tp, &x);
        (void)rd_u64_le(snap, snap_len, &tp, &y);
        if (o == 0u && f == 0u && x == 0u && y == 0u) continue;
        UTerm c = u_eq(S, u_bin(S, o), u_bin(S, f), u_bin(S, x), u_bin(S, y));
        if (!act_load_axiom(S, u_slot(S, i), c)) {
            mv = us_budget_hit(S) ? MV_INCOMPLETE : MV_INVALID;
            if (err) snprintf(err, esz, "load-axiom refused at %" PRIu64, i);
            goto done;
        }
        if (S->is_interp) sh_set(&H, i, 1u);
        cnt.axioms_loaded++;
        if (!have_wdef && r_tr && r_fa && r_ch && o == r_ch && f < r_ch && x < r_ch && y < r_ch) {
            have_wdef = true;
            wdef_slot = i;
        }
    }

    UTerm rs = u_roles(S, u_bin(S, r_tr), u_bin(S, r_fa), u_bin(S, r_ch));
    UTerm wref = have_wdef ? u_some(S, u_slot(S, wdef_slot)) : u_none(S);
    if (!act_lock_snapshot(S, rs, wref)) {
        mv = us_budget_hit(S) ? MV_INCOMPLETE : MV_INVALID;
        if (err) snprintf(err, esz, "lock-snapshot refused");
        goto done;
    }

    size_t pp = 8u;
    for (;;) {
        if (pp >= prf_len) {
            if (err) snprintf(err, esz, "missing END opcode");
            mv = MV_INVALID; goto done;
        }
        uint8_t op = prf[pp++];
        if (op == OP_END) {
            if (pp != prf_len) {
                if (err) snprintf(err, esz, "trailing bytes after END");
                mv = MV_INVALID; goto done;
            }
            mv = query_verdict(S, u_ok(S));
            if (mv == MV_INVALID && err) snprintf(err, esz, "final fact does not satisfy verdict policy");
            goto done;
        }
        if (max_steps > 0u && cnt.total_ops >= max_steps) {
            mv = MV_INCOMPLETE;
            if (err) snprintf(err, esz, "stopped at --max-steps %" PRIu64, max_steps);
            goto done;
        }
        if (op < OP_OPAQUE || op > OP_SUB2) {
            if (err) snprintf(err, esz, "unknown opcode %u", op);
            mv = MV_INVALID; goto done;
        }
        size_t ar = (op == OP_OPAQUE) ? 1u : (op == OP_REFL) ? 2u :
                    (op == OP_PROJ1 || op == OP_PROJ2) ? 3u : 5u;
        uint64_t a[5] = {0};
        for (size_t k = 0; k < ar; k++) {
            if (!rd_leb128(prf, prf_len, &pp, &a[k])) {
                if (err) snprintf(err, esz, "malformed LEB128 at op %" PRIu64, cnt.total_ops);
                mv = MV_INVALID; goto done;
            }
        }
        bool ok = false;
        if (op == OP_OPAQUE) {
            ok = act_opaque(S, u_bin(S, a[0]));
            if (ok) cnt.op_opaque++;
        } else if (op == OP_DEFINE) {
            uint64_t dest = a[4];
            UTerm rhs = u_app(S, u_bin(S, a[1]), u_bin(S, a[2]), u_bin(S, a[3]));
            UTerm dt = u_slot(S, dest);
            bool overwrite = slot_written(S, &H, dest, dt);
            ok = overwrite ? act_define_over(S, u_bin(S, a[0]), rhs, dt)
                           : act_define_first(S, u_bin(S, a[0]), rhs, dt);
            if (ok) {
                if (S->is_interp && !overwrite) sh_set(&H, dest, 1u);
                cnt.op_define++;
            }
        } else {
            uint64_t dest = a[ar - 1u];
            UTerm dt = u_slot(S, dest);
            bool overwrite = slot_written(S, &H, dest, dt);
            ok = act_wire_infer(S, op, a, dt, overwrite);
            if (ok) {
                if (S->is_interp && !overwrite) sh_set(&H, dest, 1u);
                if (op == OP_PROJ1) cnt.op_proj1++;
                else if (op == OP_PROJ2) cnt.op_proj2++;
                else if (op == OP_REFL) cnt.op_refl++;
                else if (op == OP_SUB1) cnt.op_sub1++;
                else cnt.op_sub2++;
            }
        }
        if (!ok) {
            mv = us_budget_hit(S) ? MV_INCOMPLETE : MV_INVALID;
            if (err) snprintf(err, esz, "op %u refused at step %" PRIu64, op, cnt.total_ops);
            goto done;
        }
        cnt.total_ops++;
    }

done:
    sh_free(&H);
    if (cnt_out) *cnt_out = cnt;
    return mv;
}

/* =========================================================================
 * Part E. Built-in Soundness Controls
 * ========================================================================= */
typedef struct {
    bool is_interp, memo_off, verify_ref, fresh_state;
    uint32_t verify_ref_max;
    uint64_t work_limit, max_steps;
    const char *flat_path;
#ifndef MMP_COMPILED_ONLY
    tr_ctx *trc;
    const IProg *prog;
    tr_backend backend;
#endif
} RunCfg;

typedef struct { uint8_t *d; size_t n, cap; } Buf;
static void b_push(Buf *B, const void *p, size_t k) {
    while (B->n + k > B->cap) {
        B->cap = B->cap ? B->cap * 2u : 256u;
        B->d = (uint8_t *)xrealloc(B->d, B->cap);
    }
    memcpy(B->d + B->n, p, k); B->n += k;
}
static void b_u8(Buf *B, uint8_t v) { b_push(B, &v, 1u); }
static void b_u64(Buf *B, uint64_t v) {
    uint8_t t[8];
    for (unsigned i = 0; i < 8u; i++) t[i] = (uint8_t)((v >> (8u * i)) & 0xffu);
    b_push(B, t, 8u);
}
static void b_leb(Buf *B, uint64_t v) {
    do { uint8_t b = (uint8_t)(v & 127u); v >>= 7u; b_u8(B, b | (v ? 128u : 0u)); } while (v);
}
static void b_op1(Buf *B, uint8_t op, uint64_t a0) { b_u8(B, op); b_leb(B, a0); }
static void b_op2(Buf *B, uint8_t op, uint64_t a0, uint64_t a1) { b_u8(B, op); b_leb(B, a0); b_leb(B, a1); }
static void b_op3(Buf *B, uint8_t op, uint64_t a0, uint64_t a1, uint64_t a2) {
    b_u8(B, op); b_leb(B, a0); b_leb(B, a1); b_leb(B, a2);
}
static void b_op5(Buf *B, uint8_t op, uint64_t a0, uint64_t a1, uint64_t a2, uint64_t a3, uint64_t a4) {
    b_u8(B, op); b_leb(B, a0); b_leb(B, a1); b_leb(B, a2); b_leb(B, a3); b_leb(B, a4);
}

static Buf mk_snap(uint64_t last_c, uint64_t o, uint64_t f, uint64_t x, uint64_t y,
                   uint64_t tr, uint64_t fa, uint64_t ch, const uint8_t *ext, size_t ext_len) {
    Buf B = {0};
    static const uint8_t M[8] = {'M','L','M','E','T','A',0,4};
    b_push(&B, M, 8u);
    b_u64(&B, last_c); b_u64(&B, 2u);
    for (int i = 0; i < 4; i++) b_u64(&B, 0u);
    b_u64(&B, o); b_u64(&B, f); b_u64(&B, x); b_u64(&B, y);
    b_u64(&B, tr); b_u64(&B, fa); b_u64(&B, ch); b_u64(&B, (uint64_t)ext_len);
    if (ext_len) b_push(&B, ext, ext_len);
    return B;
}
static Buf mk_prf_hdr(void) {
    Buf B = {0};
    static const uint8_t M[8] = {'M','L','P','R','O','O','F',1};
    b_push(&B, M, 8u);
    return B;
}
static void add_pos_steps(Buf *P) {
    b_op2(P, OP_REFL, 2, 2);
    b_op2(P, OP_REFL, 1, 3);
    b_op3(P, OP_PROJ1, 2, 1, 4);
    b_op5(P, OP_SUB2, 1, 2, 3, 4, 5);
}

static MmVerdict run_one_ctl(const RunCfg *cfg, const Buf *snap, const Buf *prf,
                             uint64_t wl, uint64_t *steps_acc
#ifndef MMP_COMPILED_ONLY
                             , IStats *ist_acc
#endif
) {
    MmSess S;
    us_init(&S, cfg->is_interp, cfg->memo_off, wl
#ifndef MMP_COMPILED_ONLY
            , cfg->trc, cfg->prog, cfg->backend, cfg->verify_ref, cfg->verify_ref_max, cfg->fresh_state
#endif
    );
    MmVerdict v = replay_pair(&S, snap->d, snap->n, prf->d, prf->n, 0u, NULL, NULL, 0u);
    *steps_acc += S.step_count;
#ifndef MMP_COMPILED_ONLY
    if (cfg->is_interp) istats_add(ist_acc, &S.I.stats);
#endif
    us_free(&S);
    return v;
}

static bool check_ctl(const char *id, const char *desc, MmVerdict exp, MmVerdict got, int *passed, int *total) {
    (*total)++;
    bool ok = (exp == got);
    if (ok) (*passed)++;
    printf("  [%-4s] %-52s exp=%-21s got=%-21s %s\n", id, desc, mv_str(exp), mv_str(got), ok ? "PASS" : "FAIL");
    return ok;
}

static bool run_controls(const RunCfg *cfg) {
    printf("=== Micromath Paper Kernel Soundness Controls (%s) ===\n",
           cfg->is_interp ? "interpreted" : "compiled");
    int passed = 0, total = 0;
    uint64_t steps = 0;
#ifndef MMP_COMPILED_ONLY
    IStats ist = {0};
#define RUN(sn, pr) run_one_ctl(cfg, &(sn), &(pr), cfg->work_limit, &steps, &ist)
#define RUNW(sn, pr, w) run_one_ctl(cfg, &(sn), &(pr), (w), &steps, &ist)
#else
#define RUN(sn, pr) run_one_ctl(cfg, &(sn), &(pr), cfg->work_limit, &steps)
#define RUNW(sn, pr, w) run_one_ctl(cfg, &(sn), &(pr), (w), &steps)
#endif

    Buf s_const = mk_snap(4, 4, 0, 2, 1, 2, 3, 4, NULL, 0);
    Buf s_ax = mk_snap(4, 4, 0, 0, 1, 2, 3, 4, NULL, 0);
    Buf s_ay = mk_snap(4, 4, 1, 0, 1, 2, 3, 4, NULL, 0);
    Buf p_pos = mk_prf_hdr(); add_pos_steps(&p_pos); b_u8(&p_pos, OP_END);

    check_ctl("U1",  "POS constant challenge proven (refl+proj1+sub2)", MV_PROVEN, RUN(s_const, p_pos), &passed, &total);

    /* U2: all opcodes + in-place overwrite dest == main */
    Buf p_ext = mk_prf_hdr(); add_pos_steps(&p_ext);
    b_op1(&p_ext, OP_OPAQUE, 5);
    b_op5(&p_ext, OP_DEFINE, 6, 4, 0, 1, 6);
    b_op3(&p_ext, OP_PROJ1, 0, 1, 7);
    b_op3(&p_ext, OP_PROJ2, 0, 1, 8);
    b_op2(&p_ext, OP_REFL, 2, 9);
    b_op5(&p_ext, OP_SUB1, 5, 7, 8, 9, 5);
    b_u8(&p_ext, OP_END);
    check_ctl("U2",  "POS all opcodes + in-place overwrite dest==main", MV_PROVEN, RUN(s_const, p_ext), &passed, &total);

    /* U3: counterexample with unissued future symbol 2^64-1 */
    Buf p_dis = mk_prf_hdr();
    uint64_t fut = UINT64_MAX;
    b_op3(&p_dis, OP_PROJ1, fut, 3, 2);
    b_op3(&p_dis, OP_PROJ2, fut, 3, 3);
    b_op5(&p_dis, OP_SUB2, 1, 2, 3, 3, 4);
    b_u8(&p_dis, OP_END);
    check_ctl("U3",  "POS disproof via future symbol UINT64_MAX", MV_DISPROVEN, RUN(s_ay, p_dis), &passed, &total);

    /* U4: counterexample with X=0 */
    Buf p_dis0 = mk_prf_hdr();
    b_op3(&p_dis0, OP_PROJ1, 0, 3, 2);
    b_op3(&p_dis0, OP_PROJ2, 0, 3, 3);
    b_op5(&p_dis0, OP_SUB2, 1, 2, 3, 3, 4);
    b_u8(&p_dis0, OP_END);
    check_ctl("U4",  "POS disproof via X=0", MV_DISPROVEN, RUN(s_ay, p_dis0), &passed, &total);

    /* U5: inconsistency without semantic roles */
    Buf s_inc = mk_snap(1, 0, 1, 0, 1, 0, 0, 0, NULL, 0);
    Buf p_inc = mk_prf_hdr();
    b_op3(&p_inc, OP_PROJ1, 0, 1, 2);
    b_op3(&p_inc, OP_PROJ2, 0, 1, 3);
    b_op2(&p_inc, OP_REFL, 0, 4);
    b_op5(&p_inc, OP_SUB1, 1, 2, 3, 4, 5);
    b_u8(&p_inc, OP_END);
    check_ctl("U5",  "POS inconsistency X=Y(X,Y) with roles=(0,0,0)", MV_INCONSISTENT, RUN(s_inc, p_inc), &passed, &total);

    /* U6: arbitrary metadata bytes accepted when framed */
    const uint8_t meta3[3] = {'a','b','c'};
    Buf s_meta = mk_snap(4, 4, 0, 2, 1, 2, 3, 4, meta3, 3);
    check_ctl("U6",  "POS framed opaque metadata skipped cleanly", MV_PROVEN, RUN(s_meta, p_pos), &passed, &total);

    /* U7: true instance insufficient for universal challenge */
    Buf p_inst = mk_prf_hdr();
    b_op3(&p_inst, OP_PROJ1, 2, 1, 2);
    b_op3(&p_inst, OP_PROJ2, 2, 1, 3);
    b_op5(&p_inst, OP_SUB2, 1, 2, 3, 2, 4);
    b_u8(&p_inst, OP_END);
    check_ctl("U7",  "NEG single true instance refused for challenge", MV_INVALID, RUN(s_ax, p_inst), &passed, &total);

    /* U8: trailing non-goal theorem hides earlier proof */
    Buf p_hide = mk_prf_hdr(); add_pos_steps(&p_hide); b_op2(&p_hide, OP_REFL, 2, 6); b_u8(&p_hide, OP_END);
    check_ctl("U8",  "NEG only final fact counts (trailing refl)", MV_INVALID, RUN(s_const, p_hide), &passed, &total);

    /* U9: trailing OPAQUE does NOT erase last_thm [proof-stream.c:61] */
    Buf p_opq_tail = mk_prf_hdr(); add_pos_steps(&p_opq_tail); b_op1(&p_opq_tail, OP_OPAQUE, 5); b_u8(&p_opq_tail, OP_END);
    check_ctl("U9",  "POS trailing OPAQUE preserves last theorem", MV_PROVEN, RUN(s_const, p_opq_tail), &passed, &total);

    /* U10: OPAQUE-only proof refused (no theorem established) */
    Buf p_opq_only = mk_prf_hdr(); b_op1(&p_opq_only, OP_OPAQUE, 5); b_u8(&p_opq_only, OP_END);
    check_ctl("U10", "NEG OPAQUE-only proof refused", MV_INVALID, RUN(s_const, p_opq_only), &passed, &total);

    /* U11: empty proof refused */
    Buf p_empty = mk_prf_hdr(); b_u8(&p_empty, OP_END);
    check_ctl("U11", "NEG empty proof stream refused", MV_INVALID, RUN(s_const, p_empty), &passed, &total);

    /* U12: invalid sub2 premises */
    Buf p_badsub = mk_prf_hdr(); b_op5(&p_badsub, OP_SUB2, 1, 0, 0, 0, 2); b_u8(&p_badsub, OP_END);
    check_ctl("U12", "NEG invalid sub2 premise guards refused", MV_INVALID, RUN(s_const, p_badsub), &passed, &total);

    /* U13: unset slot UINT64_MAX reads as X=X(X,X) and passes sub1 */
    Buf p_unset = mk_prf_hdr();
    b_op5(&p_unset, OP_SUB1, UINT64_MAX, UINT64_MAX, UINT64_MAX, UINT64_MAX, 20);
    add_pos_steps(&p_unset); b_u8(&p_unset, OP_END);
    check_ctl("U13", "POS unset slot UINT64_MAX reads as X=X(X,X)", MV_PROVEN, RUN(s_const, p_unset), &passed, &total);

    /* U14: non-fresh DEFINE symbol */
    Buf p_nf = mk_prf_hdr(); b_op5(&p_nf, OP_DEFINE, 4, 0, 0, 1, 8); add_pos_steps(&p_nf); b_u8(&p_nf, OP_END);
    check_ctl("U14", "NEG non-fresh DEFINE symbol refused", MV_INVALID, RUN(s_const, p_nf), &passed, &total);

    /* U15: skipped OPAQUE symbol ID */
    Buf p_skip = mk_prf_hdr(); b_op1(&p_skip, OP_OPAQUE, 99); add_pos_steps(&p_skip); b_u8(&p_skip, OP_END);
    check_ctl("U15", "NEG non-sequential OPAQUE symbol 99 refused", MV_INVALID, RUN(s_const, p_skip), &passed, &total);

    /* U16a/b/c: future dependency in DEFINE f, x, y */
    Buf p_df = mk_prf_hdr(); b_op5(&p_df, OP_DEFINE, 5, 5, 0, 1, 8); add_pos_steps(&p_df); b_u8(&p_df, OP_END);
    Buf p_dx = mk_prf_hdr(); b_op5(&p_dx, OP_DEFINE, 5, 0, 5, 1, 8); add_pos_steps(&p_dx); b_u8(&p_dx, OP_END);
    Buf p_dy = mk_prf_hdr(); b_op5(&p_dy, OP_DEFINE, 5, 0, 1, 99, 8); add_pos_steps(&p_dy); b_u8(&p_dy, OP_END);
    check_ctl("U16a","NEG DEFINE forward dependency in f refused", MV_INVALID, RUN(s_const, p_df), &passed, &total);
    check_ctl("U16b","NEG DEFINE forward dependency in x refused", MV_INVALID, RUN(s_const, p_dx), &passed, &total);
    check_ctl("U16c","NEG DEFINE forward dependency in y refused", MV_INVALID, RUN(s_const, p_dy), &passed, &total);

    /* U17: UINT64_MAX frontier overflow on OPAQUE(0) and OPAQUE(UINT64_MAX) */
    Buf s_max = mk_snap(UINT64_MAX, 4, 0, 2, 1, 2, 3, 4, NULL, 0);
    Buf p_ovf = mk_prf_hdr(); b_op1(&p_ovf, OP_OPAQUE, 0); add_pos_steps(&p_ovf); b_u8(&p_ovf, OP_END);
    check_ctl("U17", "NEG frontier UINT64_MAX wrap-around refused", MV_INVALID, RUN(s_max, p_ovf), &passed, &total);

    /* U18: unknown opcode 8 (no axiom admission in stream) */
    Buf p_op8 = mk_prf_hdr(); b_op5(&p_op8, 8, 2, 4, 0, 1, 2); b_u8(&p_op8, OP_END);
    check_ctl("U18", "NEG unknown opcode 8 refused", MV_INVALID, RUN(s_const, p_op8), &passed, &total);

    /* U19: malformed framing (truncated, trailing byte, bad magic, overlong LEB128) */
    Buf p_trunc = {p_pos.d, p_pos.n - 1u, 0};
    Buf p_trail = {0}; b_push(&p_trail, p_pos.d, p_pos.n); b_u8(&p_trail, 0x42);
    Buf p_badm = {0}; b_push(&p_badm, "MLPROOF\2\0", 9u);
    Buf p_leb_ovf = mk_prf_hdr(); b_u8(&p_leb_ovf, OP_REFL);
    for (int i = 0; i < 9; i++) b_u8(&p_leb_ovf, 0x80);
    b_u8(&p_leb_ovf, 0x02); b_u8(&p_leb_ovf, OP_END);
    bool f_ok = (RUN(s_const, p_trunc) == MV_INVALID && RUN(s_const, p_trail) == MV_INVALID &&
                 RUN(s_const, p_badm) == MV_INVALID && RUN(s_const, p_leb_ovf) == MV_INVALID);
    check_ctl("U19", "NEG truncated/trailing/bad-magic/LEB128-overflow", MV_INVALID, f_ok ? MV_INVALID : MV_PROVEN, &passed, &total);

    /* U20: non-defining challenge self-equation (4,4,0,1) */
    Buf s_self = mk_snap(4, 4, 4, 0, 1, 2, 3, 4, NULL, 0);
    check_ctl("U20", "NEG non-defining challenge (4=4(X,Y)) refused", MV_INVALID, RUN(s_self, p_pos), &passed, &total);

    /* U21: invalid snapshot roles (zero, duplicate, Y=1, >last_const) */
    Buf s_r0 = mk_snap(4, 4, 0, 2, 1, 2, 3, 0, NULL, 0);
    Buf s_rdup = mk_snap(4, 4, 0, 2, 1, 2, 2, 4, NULL, 0);
    Buf s_ry = mk_snap(4, 4, 0, 2, 1, 1, 3, 4, NULL, 0);
    Buf s_rfut = mk_snap(4, 4, 0, 2, 1, 2, 3, 5, NULL, 0);
    bool r_ok = (RUN(s_r0, p_pos) == MV_INVALID && RUN(s_rdup, p_pos) == MV_INVALID &&
                 RUN(s_ry, p_pos) == MV_INVALID && RUN(s_rfut, p_pos) == MV_INVALID);
    check_ctl("U21", "NEG missing/dup/reserved-Y/future roles refused", MV_INVALID, r_ok ? MV_INVALID : MV_PROVEN, &passed, &total);

    /* U22: legacy MLMETA v3 & bad extension length */
    Buf s_v3 = {0}; b_push(&s_v3, s_const.d, s_const.n); s_v3.d[7] = 3;
    Buf s_bext = {0}; b_push(&s_bext, s_meta.d, s_meta.n - 1u);
    bool h_ok = (RUN(s_v3, p_pos) == MV_INVALID && RUN(s_bext, p_pos) == MV_INVALID);
    check_ctl("U22", "NEG legacy MLMETA v3 & bad ext framing refused", MV_INVALID, h_ok ? MV_INVALID : MV_PROVEN, &passed, &total);

    /* U23: all 14 single-guard mutations of sub1 & sub2 */
    bool mut_ok = true;
    for (unsigned rl = 0; rl < 2 && mut_ok; rl++) {
        for (unsigned g = 0; g < 7 && mut_ok; g++) {
            uint64_t rows[4][4] = {
                {5, 2, 3, 4},
                {8, 3, 6, 7},
                {9, 4, 6, 7},
                {10, rl ? 2u : 5u, rl ? 8u : 6u, rl ? 9u : 7u}
            };
            static const int rr[7] = {1,2,2,2,3,3,3}, cc[7] = {1,1,2,3,1,2,3};
            rows[rr[g]][cc[g]] = 11u;
            MmSess S;
            us_init(&S, cfg->is_interp, cfg->memo_off, cfg->work_limit
#ifndef MMP_COMPILED_ONLY
                    , cfg->trc, cfg->prog, cfg->backend, cfg->verify_ref, cfg->verify_ref_max, cfg->fresh_state
#endif
            );
            bool a = act_init_world(&S, u_bin(&S, 11));
            for (int i = 0; i < 4 && a; i++)
                a = act_load_axiom(&S, u_slot(&S, (uint64_t)i),
                                   u_eq(&S, u_bin(&S, rows[i][0]), u_bin(&S, rows[i][1]),
                                            u_bin(&S, rows[i][2]), u_bin(&S, rows[i][3])));
            a = a && act_lock_snapshot(&S, u_roles(&S, u_bz(&S), u_bz(&S), u_bz(&S)), u_none(&S));
            UTerm r0 = u_slot(&S, 0), r1 = u_slot(&S, 1), r2 = u_slot(&S, 2), r3 = u_slot(&S, 3);
            UTerm op = rl ? u_op_sub2(&S, r0, r1, r2, r3) : u_op_sub1(&S, r0, r1, r2, r3);
            bool fired = act_infer_first(&S, op, u_slot(&S, 8));
            steps += S.step_count;
#ifndef MMP_COMPILED_ONLY
            if (cfg->is_interp) istats_add(&ist, &S.I.stats);
#endif
            us_free(&S);
            if (!a || fired) mut_ok = false;
        }
    }
    check_ctl("U23", "NEG all 14 single-guard sub1/sub2 mutations refused", MV_INVALID, mut_ok ? MV_INVALID : MV_PROVEN, &passed, &total);

    /* U24: direct API attacks — non-canonical (b0 bz), last_const=0, double init, post-lock axiom */
    {
        MmSess S;
        us_init(&S, cfg->is_interp, cfg->memo_off, cfg->work_limit
#ifndef MMP_COMPILED_ONLY
                , cfg->trc, cfg->prog, cfg->backend, cfg->verify_ref, cfg->verify_ref_max, cfg->fresh_state
#endif
        );
        UTerm bad0 = u_b0(&S, u_bz(&S)); /* non-canonical zero */
        bool ok = true;
        ok &= !act_init_world(&S, u_bz(&S));             /* last_const = 0 < 1 */
        ok &= !act_init_world(&S, u_b1(&S, bad0));       /* non-canonical 1 */
        ok &=  act_init_world(&S, u_bin(&S, 4));         /* valid init */
        ok &= !act_init_world(&S, u_bin(&S, 4));         /* double init */
        ok &= !act_load_axiom(&S, u_slot(&S, 1), u_eq(&S, bad0, u_bz(&S), u_bz(&S), u_bz(&S)));
        ok &=  act_load_axiom(&S, u_slot(&S, 1), u_eq(&S, u_bin(&S, 4), u_bz(&S), u_bin(&S, 2), u_bin(&S, 1)));
        ok &= !act_load_axiom(&S, u_slot(&S, 1), u_eq(&S, u_bz(&S), u_bz(&S), u_bz(&S), u_bz(&S))); /* dup slot */
        ok &=  act_lock_snapshot(&S, u_roles(&S, u_bin(&S, 2), u_bin(&S, 3), u_bin(&S, 4)),
                                 u_some(&S, u_slot(&S, 1)));
        ok &= !act_lock_snapshot(&S, u_roles(&S, u_bin(&S, 2), u_bin(&S, 3), u_bin(&S, 4)), u_none(&S));
        ok &= !act_load_axiom(&S, u_slot(&S, 9), u_eq(&S, u_bz(&S), u_bin(&S, 1), u_bz(&S), u_bin(&S, 1))); /* post-lock! */
        steps += S.step_count;
#ifndef MMP_COMPILED_ONLY
        if (cfg->is_interp) istats_add(&ist, &S.I.stats);
#endif
        us_free(&S);
        total++; if (ok) passed++;
        printf("  [U24 ] %-52s %s\n", "NEG direct API bad-bin/zero-front/dup-init/post-lock", ok ? "PASS" : "FAIL");
    }

    /* U25: direct API transactional take atomicity & rollback on refused writes */
    {
        MmSess S;
        us_init(&S, cfg->is_interp, cfg->memo_off, cfg->work_limit
#ifndef MMP_COMPILED_ONLY
                , cfg->trc, cfg->prog, cfg->backend, cfg->verify_ref, cfg->verify_ref_max, cfg->fresh_state
#endif
        );
        bool ok = true;
        UTerm t1 = u_slot(&S, 1), t9 = u_slot(&S, 9);
        UTerm c_ax = u_eq(&S, u_bin(&S, 4), u_bz(&S), u_bin(&S, 2), u_bin(&S, 1));
        UTerm c_r2 = u_eq(&S, u_bin(&S, 2), u_bin(&S, 2), u_bz(&S), u_bin(&S, 1));
        ok &= act_init_world(&S, u_bin(&S, 4));
        ok &= act_load_axiom(&S, t1, c_ax);
        ok &= act_lock_snapshot(&S, u_roles(&S, u_bin(&S, 2), u_bin(&S, 3), u_bin(&S, 4)), u_some(&S, t1));
        /* Cannot first-write an already written slot; cannot overwrite an unset slot */
        ok &= !act_infer_first(&S, u_op_refl(&S, u_bin(&S, 2)), t1);
        ok &= !act_infer_over(&S, u_op_refl(&S, u_bin(&S, 2)), t9);
        /* Overwrite t1 in place; live read returns c_r2 (not c_ax) */
        ok &=  act_infer_over(&S, u_op_refl(&S, u_bin(&S, 2)), t1);
        UTerm rd = 0;
        ok &=  query_slot_read(&S, t1, &rd) && rd == c_r2;
        /* Refused overwrite leaves slot-val, last-thm, and store_epoch intact */
        uint32_t ep0 = S.is_interp ? 0u : S.C.S.store_epoch;
        ok &= !act_infer_over(&S, u_op_proj1(&S, u_b0(&S, u_bz(&S)), u_bz(&S)), t1);
        ok &= !act_infer_first(&S, u_op_proj1(&S, u_b0(&S, u_bz(&S)), u_bz(&S)), t9);
        ok &= !act_define_over(&S, u_bin(&S, 5), u_app(&S, u_bin(&S, 5), u_bz(&S), u_bz(&S)), t1);
        if (!S.is_interp) ok &= (S.C.S.store_epoch == ep0);
        rd = 0;
        ok &=  query_slot_read(&S, t1, &rd) && rd == c_r2;
        /* Same-claim overwrite preserves slot cleanly */
        ok &=  act_infer_over(&S, u_op_refl(&S, u_bin(&S, 2)), t1);
        rd = 0;
        ok &=  query_slot_read(&S, t1, &rd) && rd == c_r2;
        /* Sequential opaque advances frontier 4 -> 5; repeat 5 refused */
        ok &=  act_opaque(&S, u_bin(&S, 5));
        ok &= !act_opaque(&S, u_bin(&S, 5));
        steps += S.step_count;
#ifndef MMP_COMPILED_ONLY
        if (cfg->is_interp) istats_add(&ist, &S.I.stats);
#endif
        us_free(&S);
        total++; if (ok) passed++;
        printf("  [U25 ] %-52s %s\n", "NEG direct API take-atomicity/rollback/same-claim", ok ? "PASS" : "FAIL");
    }

    /* U26: challenge-def slot overwritten during replay still keeps challenge-def=tt [check-solution.c:26] */
    Buf p_ovch = mk_prf_hdr();
    add_pos_steps(&p_ovch);
    b_op3(&p_ovch, OP_PROJ1, 0, 1, 7);
    b_op3(&p_ovch, OP_PROJ2, 0, 1, 8);
    b_op2(&p_ovch, OP_REFL, 2, 9);
    b_op5(&p_ovch, OP_SUB1, 5, 7, 8, 9, 1); /* overwrites slot 1 (challenge def) with proved goal! */
    b_u8(&p_ovch, OP_END);
    check_ctl("U26", "POS overwriting challenge-def slot keeps verdict", MV_PROVEN, RUN(s_const, p_ovch), &passed, &total);

    /* U27: forged display-name metadata with zero roles refused */
    const uint8_t fake_names[16] = {1,0,0,0,0,0,0,0, 2,0,0,0,0,0,0,0};
    Buf s_noroles = mk_snap(4, 4, 0, 2, 1, 0, 0, 0, fake_names, sizeof fake_names);
    check_ctl("U27", "NEG roles=(0,0,0) with metadata refused for goal", MV_INVALID, RUN(s_noroles, p_pos), &passed, &total);

    /* U28: work-budget incomplete -> proven when lifted */
    MmVerdict vt = RUNW(s_const, p_pos, 1u);
    MmVerdict vf = RUNW(s_const, p_pos, 0u);
    bool b_ok = (vt == MV_INCOMPLETE && vf == MV_PROVEN);
    total++; if (b_ok) passed++;
    printf("  [U28 ] %-52s tight=%s full=%s %s\n", "POS/INC work budget incomplete then proven lifted",
           mv_str(vt), mv_str(vf), b_ok ? "PASS" : "FAIL");

    /* U29: bad binary projection X=Y(2,X) is NOT inconsistency X=Y(X,Y) */
    Buf p_fake_inc = mk_prf_hdr(); b_op3(&p_fake_inc, OP_PROJ2, 2, 0, 2); b_u8(&p_fake_inc, OP_END);
    check_ctl("U29", "NEG projection X=Y(2,X) is not inconsistency", MV_INVALID, RUN(s_inc, p_fake_inc), &passed, &total);

    /* U30: all prefixes of valid proof stream refused */
    bool pref_ok = true;
    for (size_t k = 0; k < p_pos.n && pref_ok; k++) {
        Buf pk = {p_pos.d, k, 0};
        if (RUN(s_const, pk) != MV_INVALID) pref_ok = false;
    }
    check_ctl("U30", "NEG every strict byte prefix of valid proof refused", MV_INVALID, pref_ok ? MV_INVALID : MV_PROVEN, &passed, &total);

    /* The current upstream wire uses different magic with the same layout. */
    Buf s_current = {0}, p_current = {0};
    b_push(&s_current, s_const.d, s_const.n);
    b_push(&p_current, p_pos.d, p_pos.n);
    memcpy(s_current.d, "MiMATH\0\4", 8u);
    memcpy(p_current.d, "MiPROOF\1", 8u);
    bool wire_ok = RUN(s_current, p_current) == MV_PROVEN && RUN(s_current, p_pos) == MV_INVALID &&
                   RUN(s_const, p_current) == MV_INVALID;
    check_ctl("U31", "POS current wire, NEG mixed snapshot and proof magic", MV_PROVEN,
              wire_ok ? MV_PROVEN : MV_INVALID, &passed, &total);
    free(s_current.d);
    free(p_current.d);

#ifdef RC_INDEXED_MAPS
    /* Compare indexed and ordinary maps through replacement, deletion and
     * stamp rollover, including a key beyond the indexed prefix. */
    TbMap plain = {0}, indexed = {0};
    bool map_ok = tb_map_index_small_keys(&indexed, 16u);
    const TbTerm keys[] = {TB_INT(0), TB_INT(15), TB_INT(16), TB_SYM(2)};
    for (size_t i = 0; i < sizeof keys / sizeof *keys; ++i) {
        TbTerm key = keys[i];
        tb_map_put(&plain, key, TB_INT(1));
        tb_map_put(&indexed, key, TB_INT(1));
        map_ok &= tb_map_del(&plain, key);
        tb_map_put(&plain, key, TB_INT(2));
        tb_map_replace(&indexed, key, TB_INT(2));
        map_ok &= tb_map_get(&indexed, key) == tb_map_get(&plain, key);
        map_ok &= indexed.revision == plain.revision && indexed.len == plain.len;
    }
    plain.revision = indexed.revision = UINT64_MAX - 1;
    map_ok &= tb_map_del(&plain, keys[0]);
    tb_map_put(&plain, keys[0], TB_NONE);
    tb_map_replace(&indexed, keys[0], TB_NONE);
    map_ok &= indexed.revision == plain.revision && indexed.revision == UINT64_MAX;
    map_ok &= tb_map_del(&indexed, keys[0]) && tb_map_del(&plain, keys[0]);
    map_ok &= !tb_map_del(&indexed, keys[0]) && indexed.len == plain.len;
    tb_map_free(&plain);
    tb_map_free(&indexed);
    check_ctl("U32", "POS indexed and sparse replace, NEG absent take", MV_PROVEN,
              map_ok ? MV_PROVEN : MV_INVALID, &passed, &total);
#endif

    free(s_const.d); free(s_ax.d); free(s_ay.d); free(p_pos.d); free(p_ext.d);
    free(p_dis.d); free(p_dis0.d); free(s_inc.d); free(p_inc.d); free(s_meta.d);
    free(p_inst.d); free(p_hide.d); free(p_opq_tail.d); free(p_opq_only.d);
    free(p_empty.d); free(p_badsub.d); free(p_unset.d); free(p_nf.d); free(p_skip.d);
    free(p_df.d); free(p_dx.d); free(p_dy.d); free(s_max.d); free(p_ovf.d);
    free(p_op8.d); free(p_trail.d); free(p_badm.d); free(p_leb_ovf.d);
    free(s_self.d); free(s_r0.d); free(s_rdup.d); free(s_ry.d); free(s_rfut.d);
    free(s_v3.d); free(s_bext.d); free(p_ovch.d); free(s_noroles.d); free(p_fake_inc.d);

    printf("  Controls summary: %d / %d PASSED (steps=%" PRIu64, passed, total, steps);
#ifndef MMP_COMPILED_ONLY
    if (cfg->is_interp) {
        printf(", firings=%" PRIu64 " [fo=%" PRIu64 " ap=%" PRIu64 " tx=%" PRIu64 "], atoms=%" PRIu64 ", fire=%.2f ms",
               ist.firings, ist.firings_fo, ist.firings_apply, ist.firings_text,
               ist.derived_atoms, (double)ist.fire_ns * 1e-6);
        if (cfg->verify_ref) printf(", ref_chk=%" PRIu64 " (skip=%" PRIu64 ", mism=%" PRIu64 ")",
                                    ist.ref_checks, ist.ref_skipped, ist.ref_mismatches);
    }
#endif
    printf(")\n\n");
#ifndef MMP_COMPILED_ONLY
    if (cfg->is_interp && cfg->verify_ref && ist.ref_mismatches != 0) return false;
#endif
    return passed == total;
}

/* =========================================================================
 * Part F. Differential Sweep vs Stock repos/Micromath/kernel.c
 *         (1,048,576 Boolean superposition fixtures = 5,242,880 sub calls +
 *          50,000-op stateful slot-overwrite random fuzz)
 * ========================================================================= */
#ifdef MMP_WITH_STOCK_KERNEL
static unsigned b_bit(unsigned t, unsigned l, unsigned r) { return (t >> (2u * l + r)) & 1u; }
static unsigned b_superpose(unsigned o, unsigned l, unsigned r) {
    unsigned res = 0;
    for (unsigned a = 0; a < 2u; a++)
        for (unsigned b = 0; b < 2u; b++)
            res |= b_bit(o, b_bit(l, a, b), b_bit(r, a, b)) << (2u * a + b);
    return res;
}

static bool run_bool_sweep(bool memo_off) {
    if (!init()) die("stock kernel init failed");
    for (int i = 0; i < 16; i++) if (!new_node_opaque()) die("stock opaque failed");

    MmSess S;
    us_init(&S, false, memo_off, 0u
#ifndef MMP_COMPILED_ONLY
            , NULL, NULL, TR_BACKEND_C, false, 0u, false
#endif
    );
    TbTerm sym[18];
    for (uint64_t i = 0; i < 18u; i++) sym[i] = (TbTerm)u_bin(&S, i);

    uint64_t checked = 0, acc = 0, ref = 0;
    /* Basic rules over 0..17 */
    for (uint64_t x = 0; x < 18u; x++) {
        for (uint64_t y = 0; y < 18u; y++) {
            rule_proj1(x, y, 10);
            const ThmBody *b1 = get_thm(10);
            TbTerm c1 = mmp_fn_ask_rule_proj1(&S.C, sym[x], sym[y]);
            TbTerm e1 = (TbTerm)u_eq(&S, sym[b1->out], sym[b1->f], sym[b1->x], sym[b1->y]);
            if (c1 != e1) die("proj1 divergence");
            rule_proj2(x, y, 11);
            const ThmBody *b2 = get_thm(11);
            TbTerm c2 = mmp_fn_ask_rule_proj2(&S.C, sym[x], sym[y]);
            TbTerm e2 = (TbTerm)u_eq(&S, sym[b2->out], sym[b2->f], sym[b2->x], sym[b2->y]);
            if (c2 != e2) die("proj2 divergence");
            checked += 2u; acc += 2u;
        }
        rule_refl(x, 12);
        const ThmBody *br = get_thm(12);
        TbTerm cr = mmp_fn_ask_rule_refl(&S.C, sym[x]);
        TbTerm er = (TbTerm)u_eq(&S, sym[br->out], sym[br->f], sym[br->x], sym[br->y]);
        if (cr != er) die("refl divergence");
        checked++; acc++;
    }

    /* Exhaustive 16^5 = 1,048,576 Boolean function fixtures x 5 substitution calls */
    uint64_t t0 = now_ns();
    for (unsigned t = 0; t < 16u; t++) {
        for (unsigned u = 0; u < 16u; u++) {
            for (unsigned v = 0; v < 16u; v++) {
                unsigned x = b_superpose(t, u, v);
                _set_thm(x + 2u, t + 2u, u + 2u, v + 2u, 0);
                TbTerm tm = (TbTerm)u_eq(&S, sym[x + 2u], sym[t + 2u], sym[u + 2u], sym[v + 2u]);
                for (unsigned a = 0; a < 16u; a++) {
                    for (unsigned b = 0; b < 16u; b++) {
                        unsigned ua = b_superpose(u, a, b), va = b_superpose(v, a, b), xa = b_superpose(x, a, b);
                        _set_thm(ua + 2u, u + 2u, a + 2u, b + 2u, 1);
                        _set_thm(va + 2u, v + 2u, a + 2u, b + 2u, 2);
                        _set_thm(xa + 2u, x + 2u, a + 2u, b + 2u, 3);
                        _set_thm(xa + 2u, t + 2u, ua + 2u, va + 2u, 4);
                        TbTerm tu = (TbTerm)u_eq(&S, sym[ua + 2u], sym[u + 2u], sym[a + 2u], sym[b + 2u]);
                        TbTerm tv = (TbTerm)u_eq(&S, sym[va + 2u], sym[v + 2u], sym[a + 2u], sym[b + 2u]);
                        TbTerm tx1 = (TbTerm)u_eq(&S, sym[xa + 2u], sym[x + 2u], sym[a + 2u], sym[b + 2u]);
                        TbTerm tx2 = (TbTerm)u_eq(&S, sym[xa + 2u], sym[t + 2u], sym[ua + 2u], sym[va + 2u]);

                        struct { bool s2; uint64_t q1,q2,q3; TbTerm c1,c2,c3; } cs[5] = {
                            {false, 1, 2, 3, tu, tv, tx1},
                            {true,  1, 2, 4, tu, tv, tx2},
                            {false, 1, 2, 4, tu, tv, tx2},
                            {true,  1, 2, 3, tu, tv, tx1},
                            {false, 2, 1, 3, tv, tu, tx1},
                        };
                        for (int k = 0; k < 5; k++) {
                            bool sok = cs[k].s2 ? rule_substitute2(0, cs[k].q1, cs[k].q2, cs[k].q3, 5)
                                                : rule_substitute1(0, cs[k].q1, cs[k].q2, cs[k].q3, 5);
                            TbTerm pr = cs[k].s2 ? mmp_fn_ask_rule_sub2(&S.C, tm, cs[k].c1, cs[k].c2, cs[k].c3)
                                                 : mmp_fn_ask_rule_sub1(&S.C, tm, cs[k].c1, cs[k].c2, cs[k].c3);
                            bool pok = (pr != TB_NONE);
                            if (sok != pok) die("sub verdict divergence in Boolean sweep");
                            if (sok) {
                                const ThmBody *sb = get_thm(5);
                                TbTerm ex = (TbTerm)u_eq(&S, sym[sb->out], sym[sb->f], sym[sb->x], sym[sb->y]);
                                if (pr != ex) die("sub conclusion divergence in Boolean sweep");
                                acc++;
                            } else ref++;
                            checked++;
                        }
                    }
                }
            }
        }
    }
    double sweep_ms = (double)(now_ns() - t0) * 1e-6;
    uint32_t sweep_nodes = S.C.S.nnodes;
    us_free(&S);

    /* 50,000-op stateful random slot-overwrite fuzz vs stock kernel.c */
    if (!init()) die("stock kernel re-init failed");
    us_init(&S, false, memo_off, 0u
#ifndef MMP_COMPILED_ONLY
            , NULL, NULL, TR_BACKEND_C, false, 0u, false
#endif
    );
    SlotHints H; sh_init(&H, 64u);
    if (!act_init_world(&S, u_bin(&S, 1))) die("fuzz init");
    if (!act_lock_snapshot(&S, u_roles(&S, u_bz(&S), u_bz(&S), u_bz(&S)), u_none(&S))) die("fuzz lock");
    uint64_t rng = UINT64_C(0x243F6A8885A308D3);
    uint64_t frontier = 1u, f_acc = 0, f_ref = 0;
    const uint64_t NFUZZ = 50000u;
    uint64_t tf0 = now_ns();
    for (uint64_t i = 0; i < NFUZZ; i++) {
        rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
        uint64_t r = rng;
        uint64_t kind = r % 100u; r /= 100u;
        uint64_t dest = r % 16u; r /= 16u;
        uint64_t mod = (frontier < 6u) ? (frontier + 2u) : 8u;
        bool sok = false, pok = false;
        if (kind < 3u && frontier < 500u) {
            uint64_t ns = new_node_opaque();
            sok = (ns != 0u);
            pok = act_opaque(&S, u_bin(&S, frontier + 1u));
            if (sok != pok || (sok && ns != frontier + 1u)) die("fuzz opaque divergence");
            if (sok) frontier = ns;
        } else if (kind < 10u && frontier < 500u) {
            uint64_t f = r % (frontier + 2u), x = (r >> 8) % (frontier + 2u), y = (r >> 16) % (frontier + 2u);
            uint64_t ns = new_node_def(f, x, y, dest);
            sok = (ns != 0u);
            uint32_t ov = sh_get(&H, dest);
            UTerm rhs = u_app(&S, u_bin(&S, f), u_bin(&S, x), u_bin(&S, y));
            UTerm dt = u_slot(&S, dest);
            pok = (ov == 0u) ? act_define_first(&S, u_bin(&S, frontier + 1u), rhs, dt)
                             : act_define_over(&S, u_bin(&S, frontier + 1u), rhs, dt);
            if (sok != pok) die("fuzz define divergence");
            if (sok) { frontier = ns; if (ov == 0u) sh_set(&H, dest, 1u); }
        } else {
            uint8_t op;
            uint64_t args[4] = {r % mod, (r >> 8) % mod, 0, 0};
            if (kind < 25u) {
                op = OP_PROJ1;
                sok = rule_proj1(args[0], args[1], dest);
            } else if (kind < 40u) {
                op = OP_PROJ2;
                sok = rule_proj2(args[0], args[1], dest);
            } else if (kind < 50u) {
                op = OP_REFL;
                sok = rule_refl(args[0], dest);
            } else {
                uint64_t q0 = r % 18u, q1 = (r >> 5) % 18u, q2 = (r >> 10) % 18u, q3 = (r >> 15) % 18u;
                bool is2 = (kind >= 75u);
                sok = is2 ? rule_substitute2(q0, q1, q2, q3, dest) : rule_substitute1(q0, q1, q2, q3, dest);
                op = is2 ? OP_SUB2 : OP_SUB1;
                args[0] = q0;
                args[1] = q1;
                args[2] = q2;
                args[3] = q3;
            }
            uint32_t ov = sh_get(&H, dest);
            pok = act_wire_infer(&S, op, args, u_slot(&S, dest), ov != 0u);
            if (sok != pok) die("fuzz infer divergence");
            if (sok && ov == 0u) sh_set(&H, dest, 1u);
        }
        if (sok) f_acc++; else f_ref++;
        /* Check destination slot claim matches stock kernel.c after EVERY op */
        const ThmBody *sb = get_thm(dest);
        UTerm pc = 0;
        if (!query_slot_read(&S, u_slot(&S, dest), &pc)) die("fuzz slot_read failed");
        UTerm ec = u_eq(&S, u_bin(&S, sb->out), u_bin(&S, sb->f), u_bin(&S, sb->x), u_bin(&S, sb->y));
        if (pc != ec) die("fuzz slot body divergence");
    }
    double fuzz_ms = (double)(now_ns() - tf0) * 1e-6;
    sh_free(&H);
    us_free(&S);

    printf("Boolean sweep vs stock kernel.c: %" PRIu64 " ops (%" PRIu64 " acc, %" PRIu64 " ref, 0 diff) in %.2f ms (nodes=%u)\n",
           checked, acc, ref, sweep_ms, sweep_nodes);
    printf("Stateful fuzz vs stock kernel.c: %" PRIu64 " ops (%" PRIu64 " acc, %" PRIu64 " ref, 0 diff, frontier=%" PRIu64 ") in %.2f ms\n",
           NFUZZ, f_acc, f_ref, frontier, fuzz_ms);
    return true;
}
#endif

static int cmp_dbl(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static bool run_pair_file(const RunCfg *cfg, const char *snap_path, const char *prf_path,
                          int iters, bool quiet) {
    size_t slen = 0, plen = 0;
    uint8_t *snap = read_entire_file(snap_path, &slen);
    uint8_t *prf = read_entire_file(prf_path, &plen);
    if (!snap || !prf) {
        free(snap); free(prf);
        if (quiet) printf("invalid solution\n");
        else fprintf(stderr, "Cannot read %s or %s\n", snap_path, prf_path);
        return false;
    }
    int nrun = iters < 1 ? 1 : iters;
    double *times = (double *)xcalloc((size_t)nrun, sizeof(double));
    MmVerdict v = MV_INVALID;
    ReplayCounts cnt = {0};
    uint64_t steps = 0; uint32_t nodes = 0;
    char err[256] = {0};
#ifndef MMP_COMPILED_ONLY
    IStats last_ist = {0};
#endif
    for (int it = 0; it < nrun; it++) {
        MmSess S;
        uint64_t t0 = now_ns();
        us_init(&S, cfg->is_interp, cfg->memo_off, cfg->work_limit
#ifndef MMP_COMPILED_ONLY
                , cfg->trc, cfg->prog, cfg->backend, cfg->verify_ref, cfg->verify_ref_max, cfg->fresh_state
#endif
        );
        v = replay_pair(&S, snap, slen, prf, plen, cfg->max_steps, &cnt, err, sizeof err);
        uint64_t dt = now_ns() - t0;
        times[it] = (double)dt * 1e-6;
        steps = S.step_count;
        if (!cfg->is_interp) nodes = S.C.S.nnodes;
#ifndef MMP_COMPILED_ONLY
        else last_ist = S.I.stats;
#endif
        us_free(&S);
    }
    qsort(times, (size_t)nrun, sizeof(double), cmp_dbl);
    double med = times[nrun / 2];
    const char *bn = strrchr(prf_path, '/'); bn = bn ? bn + 1 : prf_path;
    if (quiet) {
        printf("%s\n", mv_str(v));
    } else {
        printf("  %-22s %-21s ax=%" PRIu64 " ops=%" PRIu64 " [op=%" PRIu64 " df=%" PRIu64
               " p1=%" PRIu64 " p2=%" PRIu64 " rf=%" PRIu64 " s1=%" PRIu64 " s2=%" PRIu64 "] %.3f ms",
               bn, mv_str(v), cnt.axioms_loaded, cnt.total_ops, cnt.op_opaque, cnt.op_define,
               cnt.op_proj1, cnt.op_proj2, cnt.op_refl, cnt.op_sub1, cnt.op_sub2, med);
        if (!cfg->is_interp) printf(" nodes=%u steps=%" PRIu64, nodes, steps);
#ifndef MMP_COMPILED_ONLY
        else {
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
    free(times); free(snap); free(prf);
#ifndef MMP_COMPILED_ONLY
    if (cfg->is_interp && cfg->verify_ref && last_ist.ref_mismatches != 0) return false;
#endif
    return (v == MV_PROVEN || v == MV_DISPROVEN || v == MV_INCONSISTENT);
}

int main(int argc, char **argv) {
    RunCfg cfg = {0};
    cfg.flat_path = "runtime/micromath_paper/micromath_paper.flat.tcalc";
    bool do_controls = false, do_sweep = false, quiet = false;
    int iters = 1;
    const char *snaps[128], *prfs[128]; int npairs = 0;
#ifndef MMP_COMPILED_ONLY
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
        else if (!strcmp(argv[i], "--bool-sweep")) do_sweep = true;
        else if (!strcmp(argv[i], "--quiet-verdict")) quiet = true;
        else if (!strcmp(argv[i], "--fresh-state")) cfg.fresh_state = true;
        else if (!strcmp(argv[i], "--iters") && i + 1 < argc) iters = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--limit") && i + 1 < argc) cfg.work_limit = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--max-steps") && i + 1 < argc) cfg.max_steps = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--check") && i + 2 < argc && npairs < 128) {
            snaps[npairs] = argv[++i]; prfs[npairs] = argv[++i]; npairs++;
        }
#ifndef MMP_COMPILED_ONLY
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

#ifndef MMP_COMPILED_ONLY
    IProg prog = {0};
    if (cfg.is_interp) {
        cfg.trc = tr_ctx_new();
        iprog_load(cfg.trc, cfg.flat_path, &prog);
        cfg.prog = &prog;
        if (!quiet) printf("Loaded %s: %u flat rules\n\n", cfg.flat_path, prog.nrules);
    }
#endif
    bool ok = true;
    if (do_controls) ok &= run_controls(&cfg);
    if (do_sweep) {
#ifdef MMP_WITH_STOCK_KERNEL
        ok &= run_bool_sweep(cfg.memo_off);
#else
        die("--bool-sweep requires building with -DMMP_WITH_STOCK_KERNEL");
#endif
    }
    for (int i = 0; i < npairs; i++) ok &= run_pair_file(&cfg, snaps[i], prfs[i], iters, quiet);
#ifndef MMP_COMPILED_ONLY
    if (cfg.is_interp) { iprog_free(&prog); tr_ctx_free(cfg.trc); }
#endif
    return ok ? 0 : 1;
}
