/* Parked with rulec (2026-12-09): this kernel's modes no longer say export, so rulec emits none of the entry points this harness calls. */
/*
 * Dual compiled-C11 + tcalc/reference harness for tests/lean/lean_paper.tcalc.
 *
 * Implements:
 *   - Strict RFC-8259 streaming parser for lean4export NDJSON v3.1.0
 *     (duplicate-key rejection, strict UTF-8 / UTF-16 surrogate validation,
 *     sparse uint64 index maps, closedness check via shared binder core).
 *   - Native arbitrary-precision GMP Nat.* operations matching
 *     TCalcSpec.Naturals (lean4#14849 refusal limits): reference mode runs
 *     tcalc_nat.h (tc_nat_providers) directly on TR_CODE / TR_BIGNAT numerals;
 *     compiled mode uses matching GMP callbacks over TbTerm.
 *   - Built-in positive and negative unit soundness suite (--controls).
 *   - Benchmark mode (--bench-iters N) reporting parse_ms and inproc_check_ms
 *     separately from process wall time.
 *
 * Exit codes: 0 = accepted, 1 = rejected, 2 = declined, 3 = fault/usage.
 */

#define _POSIX_C_SOURCE 200809L

#include <ctype.h>
#include <errno.h>
#include <gmp.h>
#include <inttypes.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "runtime/lean_paper/lean_paper_gen.h"

#define LP_NAT_MAX_SIZE_DEFAULT UINT64_C(134217728)

#ifndef LEANP_COMPILED_ONLY
#include "tcalc_calls.h"
#include "tcalc_engine.h"
#include "tcalc_nat.h"
_Static_assert(LP_NAT_MAX_SIZE_DEFAULT == TC_NAT_MAX_SIZE_DEFAULT,
               "LP_NAT_MAX_SIZE_DEFAULT must match TC_NAT_MAX_SIZE_DEFAULT");
extern tc_call_rule *lp_reference(tr_ctx *, size_t *);
extern int lp_reference_judgment(const char *);
extern void lp_reference_free(tc_call_rule *, size_t);
#endif

/* ---- Timing & allocation helpers ---- */

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static void *xmalloc(size_t n) {
    void *p = malloc(n ? n : 1u);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(3); }
    return p;
}

static void *xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1u, sz ? sz : 1u);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(3); }
    return p;
}

static void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n ? n : 1u);
    if (!q) { fprintf(stderr, "out of memory\n"); exit(3); }
    return q;
}

static char *xstrndup(const char *s, size_t n) {
    char *r = (char *)xmalloc(n + 1u);
    if (n) memcpy(r, s, n);
    r[n] = '\0';
    return r;
}

/* ---- Strict RFC-8259 JSON parser (rejects duplicate keys, invalid UTF-8) ---- */

typedef enum { JV_NULL, JV_BOOL, JV_NUM, JV_STR, JV_ARR, JV_OBJ } JKind;

typedef struct JVal JVal;
typedef struct { char *k; size_t klen; JVal *v; } JEntry;

struct JVal {
    JKind kind;
    bool bval;
    char *sval;
    size_t slen;
    JVal **arr;
    size_t narr;
    JEntry *obj;
    size_t nobj;
};

static void jv_free(JVal *v) {
    if (!v) return;
    if (v->kind == JV_STR || v->kind == JV_NUM) free(v->sval);
    else if (v->kind == JV_ARR) {
        for (size_t i = 0; i < v->narr; i++) jv_free(v->arr[i]);
        free(v->arr);
    } else if (v->kind == JV_OBJ) {
        for (size_t i = 0; i < v->nobj; i++) {
            free(v->obj[i].k);
            jv_free(v->obj[i].v);
        }
        free(v->obj);
    }
    free(v);
}

static const JVal *jobj_get(const JVal *o, const char *key) {
    if (!o || o->kind != JV_OBJ) return NULL;
    size_t kl = strlen(key);
    for (size_t i = 0; i < o->nobj; i++) {
        if (o->obj[i].klen == kl && memcmp(o->obj[i].k, key, kl) == 0)
            return o->obj[i].v;
    }
    return NULL;
}

static bool jv_is_nonneg_int_str(const char *s, size_t len) {
    if (len == 0) return false;
    if (s[0] == '0') return len == 1;
    for (size_t i = 0; i < len; i++) {
        if (s[i] < '0' || s[i] > '9') return false;
    }
    return true;
}

static bool jv_u64(const JVal *v, uint64_t *out) {
    if (!v || v->kind != JV_NUM) return false;
    if (!jv_is_nonneg_int_str(v->sval, v->slen)) return false;
    uint64_t acc = 0;
    for (size_t i = 0; i < v->slen; i++) {
        uint64_t d = (uint64_t)(v->sval[i] - '0');
        if (acc > (UINT64_MAX - d) / 10u) return false;
        acc = acc * 10u + d;
    }
    *out = acc;
    return true;
}

typedef struct {
    const char *p;
    const char *end;
    char *err;
    size_t ecap;
} JParse;

static void jerr(JParse *jp, const char *msg) {
    if (jp->err && jp->ecap && jp->err[0] == '\0')
        snprintf(jp->err, jp->ecap, "%s", msg);
}

static void jskip(JParse *jp) {
    while (jp->p < jp->end) {
        char c = *jp->p;
        if (c == ' ' || c == '\t' || c == '\r' || c == '\n') jp->p++;
        else break;
    }
}

static bool parse_hex4(JParse *jp, uint32_t *out) {
    if ((size_t)(jp->end - jp->p) < 4u) return false;
    uint32_t v = 0;
    for (int i = 0; i < 4; i++) {
        unsigned char c = (unsigned char)jp->p[i];
        v <<= 4;
        if (c >= '0' && c <= '9') v |= (uint32_t)(c - '0');
        else if (c >= 'a' && c <= 'f') v |= (uint32_t)(c - 'a' + 10);
        else if (c >= 'A' && c <= 'F') v |= (uint32_t)(c - 'A' + 10);
        else return false;
    }
    jp->p += 4;
    *out = v;
    return true;
}

static void buf_push(char **buf, size_t *len, size_t *cap, char c) {
    if (*len + 1u >= *cap) {
        *cap = *cap ? *cap * 2u : 32u;
        *buf = (char *)xrealloc(*buf, *cap);
    }
    (*buf)[(*len)++] = c;
}

static void buf_push_utf8(char **buf, size_t *len, size_t *cap, uint32_t cp) {
    if (cp <= 0x7Fu) {
        buf_push(buf, len, cap, (char)cp);
    } else if (cp <= 0x7FFu) {
        buf_push(buf, len, cap, (char)(0xC0u | (cp >> 6)));
        buf_push(buf, len, cap, (char)(0x80u | (cp & 0x3Fu)));
    } else if (cp <= 0xFFFFu) {
        buf_push(buf, len, cap, (char)(0xE0u | (cp >> 12)));
        buf_push(buf, len, cap, (char)(0x80u | ((cp >> 6) & 0x3Fu)));
        buf_push(buf, len, cap, (char)(0x80u | (cp & 0x3Fu)));
    } else {
        buf_push(buf, len, cap, (char)(0xF0u | (cp >> 18)));
        buf_push(buf, len, cap, (char)(0x80u | ((cp >> 12) & 0x3Fu)));
        buf_push(buf, len, cap, (char)(0x80u | ((cp >> 6) & 0x3Fu)));
        buf_push(buf, len, cap, (char)(0x80u | (cp & 0x3Fu)));
    }
}

static bool decode_utf8_one(const unsigned char *s, size_t len, size_t *pos, uint32_t *cp) {
    if (*pos >= len) return false;
    unsigned char b0 = s[*pos];
    if (b0 < 0x80u) { *cp = b0; (*pos)++; return true; }
    if (b0 >= 0xC2u && b0 <= 0xDFu) {
        if (*pos + 1u >= len) return false;
        unsigned char b1 = s[*pos + 1u];
        if ((b1 & 0xC0u) != 0x80u) return false;
        *cp = ((uint32_t)(b0 & 0x1Fu) << 6) | (uint32_t)(b1 & 0x3Fu);
        *pos += 2u;
        return true;
    }
    if (b0 >= 0xE0u && b0 <= 0xEFu) {
        if (*pos + 2u >= len) return false;
        unsigned char b1 = s[*pos + 1u], b2 = s[*pos + 2u];
        if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u) return false;
        if (b0 == 0xE0u && b1 < 0xA0u) return false;
        if (b0 == 0xEDu && b1 >= 0xA0u) return false; /* UTF-16 surrogates */
        *cp = ((uint32_t)(b0 & 0x0Fu) << 12) | ((uint32_t)(b1 & 0x3Fu) << 6) | (uint32_t)(b2 & 0x3Fu);
        *pos += 3u;
        return true;
    }
    if (b0 >= 0xF0u && b0 <= 0xF4u) {
        if (*pos + 3u >= len) return false;
        unsigned char b1 = s[*pos + 1u], b2 = s[*pos + 2u], b3 = s[*pos + 3u];
        if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return false;
        if (b0 == 0xF0u && b1 < 0x90u) return false;
        if (b0 == 0xF4u && b1 > 0x8Fu) return false;
        *cp = ((uint32_t)(b0 & 0x07u) << 18) | ((uint32_t)(b1 & 0x3Fu) << 12) |
              ((uint32_t)(b2 & 0x3Fu) << 6) | (uint32_t)(b3 & 0x3Fu);
        *pos += 4u;
        return true;
    }
    return false;
}

static bool valid_utf8(const char *s, size_t len) {
    size_t pos = 0;
    uint32_t cp = 0;
    while (pos < len) {
        if (!decode_utf8_one((const unsigned char *)s, len, &pos, &cp)) return false;
    }
    return true;
}

static bool jparse_str_raw(JParse *jp, char **out, size_t *olen) {
    if (jp->p >= jp->end || *jp->p != '"') { jerr(jp, "expected '\"'"); return false; }
    jp->p++;
    char *buf = (char *)xmalloc(32u);
    size_t len = 0, cap = 32u;
    while (jp->p < jp->end) {
        unsigned char c = (unsigned char)*jp->p++;
        if (c == '"') {
            buf[len] = '\0';
            if (!valid_utf8(buf, len)) { free(buf); jerr(jp, "invalid UTF-8 in string"); return false; }
            *out = buf; *olen = len;
            return true;
        }
        if (c < 0x20u) { free(buf); jerr(jp, "unescaped control character"); return false; }
        if (c == '\\') {
            if (jp->p >= jp->end) { free(buf); jerr(jp, "unterminated escape"); return false; }
            char e = *jp->p++;
            switch (e) {
                case '"':  buf_push(&buf, &len, &cap, '"'); break;
                case '\\': buf_push(&buf, &len, &cap, '\\'); break;
                case '/':  buf_push(&buf, &len, &cap, '/'); break;
                case 'b':  buf_push(&buf, &len, &cap, '\b'); break;
                case 'f':  buf_push(&buf, &len, &cap, '\f'); break;
                case 'n':  buf_push(&buf, &len, &cap, '\n'); break;
                case 'r':  buf_push(&buf, &len, &cap, '\r'); break;
                case 't':  buf_push(&buf, &len, &cap, '\t'); break;
                case 'u': {
                    uint32_t hi = 0;
                    if (!parse_hex4(jp, &hi)) { free(buf); jerr(jp, "bad \\u escape"); return false; }
                    if (hi >= 0xDC00u && hi <= 0xDFFFu) {
                        free(buf); jerr(jp, "unpaired low surrogate"); return false;
                    }
                    if (hi >= 0xD800u && hi <= 0xDBFFu) {
                        if ((size_t)(jp->end - jp->p) < 2u || jp->p[0] != '\\' || jp->p[1] != 'u') {
                            free(buf); jerr(jp, "unpaired high surrogate"); return false;
                        }
                        jp->p += 2;
                        uint32_t lo = 0;
                        if (!parse_hex4(jp, &lo) || lo < 0xDC00u || lo > 0xDFFFu) {
                            free(buf); jerr(jp, "invalid surrogate pair"); return false;
                        }
                        uint32_t cp = 0x10000u + (((hi - 0xD800u) << 10) | (lo - 0xDC00u));
                        buf_push_utf8(&buf, &len, &cap, cp);
                    } else {
                        buf_push_utf8(&buf, &len, &cap, hi);
                    }
                    break;
                }
                default: free(buf); jerr(jp, "invalid escape sequence"); return false;
            }
        } else {
            buf_push(&buf, &len, &cap, (char)c);
        }
    }
    free(buf);
    jerr(jp, "unterminated string");
    return false;
}

static JVal *jparse_val(JParse *jp, int depth) {
    jskip(jp);
    if (jp->p >= jp->end) { jerr(jp, "unexpected end of JSON"); return NULL; }
    char c = *jp->p;
    if (c == '"') {
        char *s = NULL; size_t sl = 0;
        if (!jparse_str_raw(jp, &s, &sl)) return NULL;
        JVal *v = (JVal *)xcalloc(1u, sizeof *v);
        v->kind = JV_STR; v->sval = s; v->slen = sl;
        return v;
    }
    if (c == '{') {
        if (depth >= 256) { jerr(jp, "JSON nesting too deep"); return NULL; }
        jp->p++;
        JVal *v = (JVal *)xcalloc(1u, sizeof *v);
        v->kind = JV_OBJ;
        size_t cap = 0;
        jskip(jp);
        if (jp->p < jp->end && *jp->p == '}') { jp->p++; return v; }
        for (;;) {
            jskip(jp);
            char *k = NULL; size_t kl = 0;
            if (!jparse_str_raw(jp, &k, &kl)) { jv_free(v); return NULL; }
            for (size_t i = 0; i < v->nobj; i++) {
                if (v->obj[i].klen == kl && memcmp(v->obj[i].k, k, kl) == 0) {
                    free(k); jv_free(v); jerr(jp, "duplicate JSON object key"); return NULL;
                }
            }
            jskip(jp);
            if (jp->p >= jp->end || *jp->p != ':') {
                free(k); jv_free(v); jerr(jp, "expected ':'"); return NULL;
            }
            jp->p++;
            JVal *fv = jparse_val(jp, depth + 1);
            if (!fv) { free(k); jv_free(v); return NULL; }
            if (v->nobj == cap) {
                cap = cap ? cap * 2u : 8u;
                v->obj = (JEntry *)xrealloc(v->obj, cap * sizeof *v->obj);
            }
            v->obj[v->nobj++] = (JEntry){k, kl, fv};
            jskip(jp);
            if (jp->p < jp->end && *jp->p == ',') { jp->p++; continue; }
            if (jp->p < jp->end && *jp->p == '}') { jp->p++; return v; }
            jv_free(v); jerr(jp, "expected ',' or '}'"); return NULL;
        }
    }
    if (c == '[') {
        if (depth >= 256) { jerr(jp, "JSON nesting too deep"); return NULL; }
        jp->p++;
        JVal *v = (JVal *)xcalloc(1u, sizeof *v);
        v->kind = JV_ARR;
        size_t cap = 0;
        jskip(jp);
        if (jp->p < jp->end && *jp->p == ']') { jp->p++; return v; }
        for (;;) {
            JVal *ev = jparse_val(jp, depth + 1);
            if (!ev) { jv_free(v); return NULL; }
            if (v->narr == cap) {
                cap = cap ? cap * 2u : 8u;
                v->arr = (JVal **)xrealloc(v->arr, cap * sizeof *v->arr);
            }
            v->arr[v->narr++] = ev;
            jskip(jp);
            if (jp->p < jp->end && *jp->p == ',') { jp->p++; continue; }
            if (jp->p < jp->end && *jp->p == ']') { jp->p++; return v; }
            jv_free(v); jerr(jp, "expected ',' or ']'"); return NULL;
        }
    }
    if (c == 't' && (size_t)(jp->end - jp->p) >= 4u && memcmp(jp->p, "true", 4u) == 0) {
        jp->p += 4;
        JVal *v = (JVal *)xcalloc(1u, sizeof *v);
        v->kind = JV_BOOL; v->bval = true; return v;
    }
    if (c == 'f' && (size_t)(jp->end - jp->p) >= 5u && memcmp(jp->p, "false", 5u) == 0) {
        jp->p += 5;
        JVal *v = (JVal *)xcalloc(1u, sizeof *v);
        v->kind = JV_BOOL; v->bval = false; return v;
    }
    if (c == 'n' && (size_t)(jp->end - jp->p) >= 4u && memcmp(jp->p, "null", 4u) == 0) {
        jp->p += 4;
        JVal *v = (JVal *)xcalloc(1u, sizeof *v);
        v->kind = JV_NULL; return v;
    }
    if (c == '-' || (c >= '0' && c <= '9')) {
        const char *st = jp->p;
        if (*jp->p == '-') jp->p++;
        if (jp->p >= jp->end) { jerr(jp, "bad number"); return NULL; }
        if (*jp->p == '0') {
            jp->p++;
            if (jp->p < jp->end && *jp->p >= '0' && *jp->p <= '9') {
                jerr(jp, "leading zero in JSON number"); return NULL;
            }
        } else if (*jp->p >= '1' && *jp->p <= '9') {
            while (jp->p < jp->end && *jp->p >= '0' && *jp->p <= '9') jp->p++;
        } else {
            jerr(jp, "bad number"); return NULL;
        }
        if (jp->p < jp->end && *jp->p == '.') {
            jp->p++;
            if (jp->p >= jp->end || *jp->p < '0' || *jp->p > '9') {
                jerr(jp, "bad fraction"); return NULL;
            }
            while (jp->p < jp->end && *jp->p >= '0' && *jp->p <= '9') jp->p++;
        }
        if (jp->p < jp->end && (*jp->p == 'e' || *jp->p == 'E')) {
            jp->p++;
            if (jp->p < jp->end && (*jp->p == '+' || *jp->p == '-')) jp->p++;
            if (jp->p >= jp->end || *jp->p < '0' || *jp->p > '9') {
                jerr(jp, "bad exponent"); return NULL;
            }
            while (jp->p < jp->end && *jp->p >= '0' && *jp->p <= '9') jp->p++;
        }
        JVal *v = (JVal *)xcalloc(1u, sizeof *v);
        v->kind = JV_NUM;
        v->slen = (size_t)(jp->p - st);
        v->sval = xstrndup(st, v->slen);
        return v;
    }
    jerr(jp, "unexpected token in JSON");
    return NULL;
}

/* ---- Hybrid dense + sparse uint64 -> uint64 index map ---- */

#define IDM_DENSE_LIMIT (1u << 18)

typedef struct { uint64_t key; uint64_t val; bool used; } IdSlot;

typedef struct {
    uint64_t *dense;
    uint8_t  *dpresent;
    size_t    dcap;
    IdSlot   *sp;
    size_t    scap;
    size_t    slen;
} IdMap;

static void idm_free(IdMap *m) {
    free(m->dense); free(m->dpresent); free(m->sp);
    memset(m, 0, sizeof *m);
}

static uint64_t mix64(uint64_t x) {
    x ^= x >> 30; x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27; x *= UINT64_C(0x94d049bb133111eb);
    x ^= x >> 31; return x;
}

static void idm_sp_grow(IdMap *m, size_t ncap) {
    IdSlot *ns = (IdSlot *)xcalloc(ncap, sizeof *ns);
    size_t mask = ncap - 1u;
    for (size_t i = 0; i < m->scap; i++) {
        if (!m->sp[i].used) continue;
        size_t h = (size_t)mix64(m->sp[i].key) & mask;
        while (ns[h].used) h = (h + 1u) & mask;
        ns[h] = m->sp[i];
    }
    free(m->sp);
    m->sp = ns;
    m->scap = ncap;
}

static bool idm_put_fresh(IdMap *m, uint64_t k, uint64_t v) {
    if (k < IDM_DENSE_LIMIT) {
        if (k >= m->dcap) {
            size_t nc = m->dcap ? m->dcap : 256u;
            while (nc <= k) nc *= 2u;
            if (nc > IDM_DENSE_LIMIT) nc = IDM_DENSE_LIMIT;
            m->dense = (uint64_t *)xrealloc(m->dense, nc * sizeof *m->dense);
            m->dpresent = (uint8_t *)xrealloc(m->dpresent, nc);
            memset(m->dpresent + m->dcap, 0, nc - m->dcap);
            m->dcap = nc;
        }
        if (m->dpresent[k]) return false;
        m->dpresent[k] = 1u;
        m->dense[k] = v;
        return true;
    }
    if ((m->slen + 1u) * 2u >= m->scap) idm_sp_grow(m, m->scap ? m->scap * 2u : 64u);
    size_t mask = m->scap - 1u;
    size_t h = (size_t)mix64(k) & mask;
    while (m->sp[h].used) {
        if (m->sp[h].key == k) return false;
        h = (h + 1u) & mask;
    }
    m->sp[h] = (IdSlot){k, v, true};
    m->slen++;
    return true;
}

static bool idm_get(const IdMap *m, uint64_t k, uint64_t *out) {
    if (k < m->dcap) {
        if (!m->dpresent[k]) return false;
        *out = m->dense[k];
        return true;
    }
    if (!m->scap) return false;
    size_t mask = m->scap - 1u;
    size_t h = (size_t)mix64(k) & mask;
    while (m->sp[h].used) {
        if (m->sp[h].key == k) { *out = m->sp[h].val; return true; }
        h = (h + 1u) & mask;
    }
    return false;
}

/* ---- Compiled-mode GMP Nat arithmetic (matches TCalcSpec.Naturals / tcalc_nat.c) ---- */

typedef struct {
    lp_Ctx  *cctx;
    uint64_t max_bytes;
    bool     declined;
    char     why[64];
    uint64_t nat_guard_hits;
    uint64_t nat_calls;
    TbTerm   sym_tt;
    TbTerm   sym_ff;
} HostState;

typedef enum {
    NOP_SUCC, NOP_ADD, NOP_SUB, NOP_MUL, NOP_POW, NOP_GCD, NOP_MOD, NOP_DIV,
    NOP_LAND, NOP_LOR, NOP_XOR, NOP_SHL, NOP_SHR, NOP_BEQ, NOP_BLE
} NatOp;

static void host_set_decline(HostState *hs, const char *reason, bool is_nat_guard) {
    if (!hs->declined) {
        hs->declined = true;
        snprintf(hs->why, sizeof hs->why, "%s", reason ? reason : "declined");
    }
    if (is_nat_guard) hs->nat_guard_hits++;
}

static uint64_t nat_size_bytes(const mpz_t z) {
    if (mpz_sgn(z) == 0) return 8u;
    uint64_t bits = (uint64_t)mpz_sizeinbase(z, 2);
    return 8u * ((bits - 1u) / 64u + 1u);
}

static bool gmp_eval_nat(HostState *hs, NatOp op, const mpz_t a, const mpz_t b,
                         mpz_t out, bool *is_bool, bool *bout) {
    *is_bool = false;
    hs->nat_calls++;
    if (hs->declined) return false;
    switch (op) {
        case NOP_SUCC:
            mpz_add_ui(out, a, 1u);
            break;
        case NOP_ADD:
            mpz_add(out, a, b);
            break;
        case NOP_SUB:
            if (mpz_cmp(a, b) > 0) mpz_sub(out, a, b);
            else mpz_set_ui(out, 0u);
            break;
        case NOP_MUL:
            if (mpz_sgn(a) == 0 || mpz_sgn(b) == 0) {
                mpz_set_ui(out, 0u);
            } else {
                uint64_t ba = (uint64_t)mpz_sizeinbase(a, 2);
                uint64_t bb = (uint64_t)mpz_sizeinbase(b, 2);
                /* Exact lower bound on nat_size_bytes(a * b) for a, b > 0 */
                uint64_t min_bytes = 8u * ((ba + bb - 2u) / 64u + 1u);
                if (min_bytes > hs->max_bytes) { hs->nat_guard_hits++; return false; }
                mpz_mul(out, a, b);
            }
            break;
        case NOP_POW: {
            if (mpz_cmp_ui(b, UINT32_MAX) > 0) { hs->nat_guard_hits++; return false; }
            uint64_t e = (uint64_t)mpz_get_ui(b);
            if (mpz_cmp_ui(a, 1u) > 0 && e != 0u && nat_size_bytes(a) > hs->max_bytes / e) {
                hs->nat_guard_hits++; return false;
            }
            mpz_pow_ui(out, a, (unsigned long)e);
            break;
        }
        case NOP_GCD:
            mpz_gcd(out, a, b);
            return true;
        case NOP_DIV:
            if (mpz_sgn(b) == 0) mpz_set_ui(out, 0u);
            else mpz_fdiv_q(out, a, b);
            return true;
        case NOP_MOD:
            if (mpz_sgn(b) == 0) mpz_set(out, a);
            else mpz_mod(out, a, b);
            return true;
        case NOP_LAND: mpz_and(out, a, b); return true;
        case NOP_LOR:  mpz_ior(out, a, b); return true;
        case NOP_XOR:  mpz_xor(out, a, b); return true;
        case NOP_SHL: {
            if (mpz_sgn(a) == 0) { mpz_set_ui(out, 0u); return true; }
            if (mpz_cmp_ui(b, UINT32_MAX) > 0) { hs->nat_guard_hits++; return false; }
            uint64_t sh = (uint64_t)mpz_get_ui(b);
            uint64_t sa = nat_size_bytes(a);
            if (sa > hs->max_bytes || sh / 8u + 1u > hs->max_bytes - sa) {
                hs->nat_guard_hits++; return false;
            }
            mpz_mul_2exp(out, a, (mp_bitcnt_t)sh);
            return true;
        }
        case NOP_SHR:
            if (mpz_cmp_ui(b, (unsigned long)mpz_sizeinbase(a, 2)) >= 0) mpz_set_ui(out, 0u);
            else mpz_fdiv_q_2exp(out, a, (mp_bitcnt_t)mpz_get_ui(b));
            return true;
        case NOP_BEQ: *is_bool = true; *bout = (mpz_cmp(a, b) == 0); return true;
        case NOP_BLE: *is_bool = true; *bout = (mpz_cmp(a, b) <= 0); return true;
    }
    if ((op == NOP_SUCC || op == NOP_ADD || op == NOP_SUB || op == NOP_MUL) &&
        nat_size_bytes(out) > hs->max_bytes) {
        hs->nat_guard_hits++;
        return false;
    }
    return true;
}

/* ---- Compiled C11 (TbTerm) symbol/tag lookup & GMP callbacks ---- */

typedef struct {
    TbTerm sym_tt, sym_ff, sym_unit, sym_nil, sym_none, sym_nm_anon;
    TbTerm sym_l_zero, sym_h_opaque, sym_h_abbrev;
    TbTerm sym_s_safe, sym_s_partial, sym_s_unsafe;
    TbTerm sym_qk_type, sym_qk_ctor, sym_qk_lift, sym_qk_ind;
    uint16_t t_cons, t_pair, t_triple, t_some;
    uint16_t t_nm_str, t_nm_num;
    uint16_t t_l_succ, t_l_max, t_l_imax, t_l_param;
    uint16_t t_h_reg;
    uint16_t t_Sort, t_Const, t_App, t_Lam, t_Pi, t_Let, t_NatLit, t_StrLit, t_Proj;
    uint16_t t_ihdr, t_ind_counts, t_ind_flags, t_imeta, t_ind_entry;
    uint16_t t_cinfo, t_ctor_entry, t_rec_rule, t_rshape, t_rbody, t_rec_entry;
} CNames;

static uint16_t find_tag(const char *name, uint8_t arity) {
    size_t n = 0;
    const TbConstructor *cs = lp_constructors(&n);
    for (size_t i = 0; i < n; i++) {
        if (cs[i].arity == arity && strcmp(cs[i].name, name) == 0) return cs[i].tag;
    }
    fprintf(stderr, "missing constructor tag %s/%u\n", name, (unsigned)arity);
    exit(3);
}

static void cnames_init(lp_Ctx *ctx, CNames *cn) {
    TbStore *S = &ctx->S;
    cn->sym_tt        = tb_sym_intern(S, "tt");
    cn->sym_ff        = tb_sym_intern(S, "ff");
    cn->sym_unit      = tb_sym_intern(S, "unit");
    cn->sym_nil       = tb_sym_intern(S, "nil");
    cn->sym_none      = tb_sym_intern(S, "none");
    cn->sym_nm_anon   = tb_sym_intern(S, "nm-anon");
    cn->sym_l_zero    = tb_sym_intern(S, "l-zero");
    cn->sym_h_opaque  = tb_sym_intern(S, "h-opaque");
    cn->sym_h_abbrev  = tb_sym_intern(S, "h-abbrev");
    cn->sym_s_safe    = tb_sym_intern(S, "s-safe");
    cn->sym_s_partial = tb_sym_intern(S, "s-partial");
    cn->sym_s_unsafe  = tb_sym_intern(S, "s-unsafe");
    cn->sym_qk_type   = tb_sym_intern(S, "qk-type");
    cn->sym_qk_ctor   = tb_sym_intern(S, "qk-ctor");
    cn->sym_qk_lift   = tb_sym_intern(S, "qk-lift");
    cn->sym_qk_ind    = tb_sym_intern(S, "qk-ind");
    cn->t_cons        = find_tag("cons", 2u);
    cn->t_pair        = find_tag("pair", 2u);
    cn->t_triple      = find_tag("triple", 3u);
    cn->t_some        = find_tag("some", 1u);
    cn->t_nm_str      = find_tag("nm-str", 2u);
    cn->t_nm_num      = find_tag("nm-num", 2u);
    cn->t_l_succ      = find_tag("l-succ", 1u);
    cn->t_l_max       = find_tag("l-max", 2u);
    cn->t_l_imax      = find_tag("l-imax", 2u);
    cn->t_l_param     = find_tag("l-param", 1u);
    cn->t_h_reg       = find_tag("h-reg", 1u);
    cn->t_Sort        = find_tag("Sort", 1u);
    cn->t_Const       = find_tag("Const", 2u);
    cn->t_App         = find_tag("App", 2u);
    cn->t_Lam         = find_tag("Lam", 2u);
    cn->t_Pi          = find_tag("Pi", 2u);
    cn->t_Let         = find_tag("Let", 3u);
    cn->t_NatLit      = find_tag("NatLit", 1u);
    cn->t_StrLit      = find_tag("StrLit", 1u);
    cn->t_Proj        = find_tag("Proj", 3u);
    cn->t_ihdr        = find_tag("ihdr", 3u);
    cn->t_ind_counts  = find_tag("ind-counts", 3u);
    cn->t_ind_flags   = find_tag("ind-flags", 3u);
    cn->t_imeta       = find_tag("imeta", 3u);
    cn->t_ind_entry   = find_tag("ind-entry", 3u);
    cn->t_cinfo       = find_tag("cinfo", 3u);
    cn->t_ctor_entry  = find_tag("ctor-entry", 3u);
    cn->t_rec_rule    = find_tag("rec-rule", 3u);
    cn->t_rshape      = find_tag("rshape", 3u);
    cn->t_rbody       = find_tag("rbody", 3u);
    cn->t_rec_entry   = find_tag("rec-entry", 3u);
}

static TbTerm tb_intern_str_seg(TbStore *S, const char *bytes, size_t len) {
    char *buf = (char *)xmalloc(len * 4u + 3u);
    size_t o = 0;
    buf[o++] = '"';
    for (size_t i = 0; i < len; i++) {
        unsigned char c = (unsigned char)bytes[i];
        if (c == '"' || c == '\\') { buf[o++] = '\\'; buf[o++] = (char)c; }
        else if (c == '\0') { buf[o++] = '\\'; buf[o++] = 'x'; buf[o++] = '0'; buf[o++] = '0'; }
        else buf[o++] = (char)c;
    }
    buf[o++] = '"';
    buf[o] = '\0';
    TbTerm t = tb_sym_intern_n(S, buf, o);
    free(buf);
    return t;
}

static TbTerm tb_encode_mpz(TbStore *S, const mpz_t z) {
    if (mpz_cmp_ui(z, (unsigned long)TB_IMM_PAY) <= 0)
        return TB_INT((uint32_t)mpz_get_ui(z));
    size_t dlen = mpz_sizeinbase(z, 10);
    char *buf = (char *)xmalloc(dlen + 4u);
    buf[0] = 'N'; buf[1] = ':';
    mpz_get_str(buf + 2, 10, z);
    TbTerm t = tb_sym_intern(S, buf);
    free(buf);
    return t;
}

static TbTerm tb_encode_u64(TbStore *S, uint64_t v) {
    if (v <= (uint64_t)TB_IMM_PAY) return TB_INT((uint32_t)v);
    char buf[32];
    int n = snprintf(buf, sizeof buf, "N:%" PRIu64, v);
    return tb_sym_intern_n(S, buf, (size_t)n);
}

static TbTerm tb_encode_decimal(TbStore *S, const char *s, size_t len) {
    if (!jv_is_nonneg_int_str(s, len)) return TB_NONE;
    if (len <= 9u) {
        uint64_t v = 0;
        for (size_t i = 0; i < len; i++) v = v * 10u + (uint64_t)(s[i] - '0');
        return tb_encode_u64(S, v);
    }
    char *buf = (char *)xmalloc(len + 3u);
    buf[0] = 'N'; buf[1] = ':';
    memcpy(buf + 2, s, len);
    buf[len + 2u] = '\0';
    TbTerm t = tb_sym_intern_n(S, buf, len + 2u);
    free(buf);
    return t;
}

static bool tb_decode_mpz(const TbStore *S, TbTerm t, mpz_t out) {
    if (TB_IS_INT(t)) { mpz_set_ui(out, (unsigned long)TB_INT_VAL(t)); return true; }
    if (TB_IS_SYM(t)) {
        uint32_t sid = TB_SYM_VAL(t);
        if (sid < S->syms.len) {
            const char *nm = S->syms.names[sid];
            if (nm[0] == 'N' && nm[1] == ':')
                return mpz_set_str(out, nm + 2, 10) == 0 && mpz_sgn(out) >= 0;
        }
    }
    return false;
}

static TbTerm tb_nat_bin(void *ud, NatOp op, TbTerm a0, TbTerm a1) {
    HostState *hs = (HostState *)ud;
    if (hs->declined) return TB_NONE;
    /* Fast path for small immediate integers (all outputs <= 8 bytes; shl(y<=32) needs <= 13 bytes) */
    if (TB_IS_INT(a0) && TB_IS_INT(a1) && hs->max_bytes >= 16u) {
        uint64_t x = TB_INT_VAL(a0), y = TB_INT_VAL(a1);
        hs->nat_calls++;
        switch (op) {
            case NOP_ADD: return tb_encode_u64(&hs->cctx->S, x + y);
            case NOP_SUB: return TB_INT((uint32_t)(x > y ? x - y : 0u));
            case NOP_MUL: return tb_encode_u64(&hs->cctx->S, x * y);
            case NOP_DIV: return TB_INT((uint32_t)(y == 0u ? 0u : x / y));
            case NOP_MOD: return TB_INT((uint32_t)(y == 0u ? x : x % y));
            case NOP_LAND: return TB_INT((uint32_t)(x & y));
            case NOP_LOR:  return TB_INT((uint32_t)(x | y));
            case NOP_XOR:  return TB_INT((uint32_t)(x ^ y));
            case NOP_BEQ: return x == y ? hs->sym_tt : hs->sym_ff;
            case NOP_BLE: return x <= y ? hs->sym_tt : hs->sym_ff;
            case NOP_SHR: return TB_INT((uint32_t)(y >= 64u ? 0u : (x >> y)));
            case NOP_SHL:
                if (x == 0u) return TB_INT(0u);
                if (y <= 32u) return tb_encode_u64(&hs->cctx->S, x << y);
                hs->nat_calls--; /* fall through to GMP */
                break;
            case NOP_GCD: {
                uint64_t u = x, v = y;
                while (v) { uint64_t t = u % v; u = v; v = t; }
                return TB_INT((uint32_t)u);
            }
            default:
                hs->nat_calls--;
                break;
        }
    }
    mpz_t za, zb, zr;
    mpz_inits(za, zb, zr, NULL);
    TbTerm res = TB_NONE;
    if (tb_decode_mpz(&hs->cctx->S, a0, za) && tb_decode_mpz(&hs->cctx->S, a1, zb)) {
        bool isb = false, bv = false;
        if (gmp_eval_nat(hs, op, za, zb, zr, &isb, &bv))
            res = isb ? (bv ? hs->sym_tt : hs->sym_ff) : tb_encode_mpz(&hs->cctx->S, zr);
    }
    mpz_clears(za, zb, zr, NULL);
    return res;
}

static TbTerm cb_succ(void *ud, TbTerm a0) {
    HostState *hs = (HostState *)ud;
    if (hs->declined) return TB_NONE;
    if (TB_IS_INT(a0) && hs->max_bytes >= 8u) {
        hs->nat_calls++;
        return tb_encode_u64(&hs->cctx->S, (uint64_t)TB_INT_VAL(a0) + 1u);
    }
    mpz_t za, zb, zr;
    mpz_inits(za, zb, zr, NULL);
    TbTerm res = TB_NONE;
    if (tb_decode_mpz(&hs->cctx->S, a0, za)) {
        bool isb = false, bv = false;
        if (gmp_eval_nat(hs, NOP_SUCC, za, zb, zr, &isb, &bv))
            res = tb_encode_mpz(&hs->cctx->S, zr);
    }
    mpz_clears(za, zb, zr, NULL);
    return res;
}

static TbTerm cb_add(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_ADD, a, b); }
static TbTerm cb_sub(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_SUB, a, b); }
static TbTerm cb_mul(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_MUL, a, b); }
static TbTerm cb_pow(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_POW, a, b); }
static TbTerm cb_gcd(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_GCD, a, b); }
static TbTerm cb_mod(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_MOD, a, b); }
static TbTerm cb_div(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_DIV, a, b); }
static TbTerm cb_land(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_LAND, a, b); }
static TbTerm cb_lor(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_LOR, a, b); }
static TbTerm cb_xor(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_XOR, a, b); }
static TbTerm cb_shl(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_SHL, a, b); }
static TbTerm cb_shr(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_SHR, a, b); }
static TbTerm cb_beq(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_BEQ, a, b); }
static TbTerm cb_ble(void *ud, TbTerm a, TbTerm b) { return tb_nat_bin(ud, NOP_BLE, a, b); }

static bool cb_decline(void *ud, TbTerm why) {
    HostState *hs = (HostState *)ud;
    const char *s = "declined";
    if (TB_IS_SYM(why) && TB_SYM_VAL(why) < hs->cctx->S.syms.len)
        s = hs->cctx->S.syms.names[TB_SYM_VAL(why)];
    host_set_decline(hs, s, false);
    hs->cctx->S.exhausted = true;
    return false;
}

static void wire_compiled_host(lp_Ctx *ctx, HostState *hs, const CNames *cn, uint64_t max_bytes) {
    memset(hs, 0, sizeof *hs);
    hs->cctx = ctx;
    hs->max_bytes = max_bytes;
    hs->sym_tt = cn->sym_tt;
    hs->sym_ff = cn->sym_ff;
    ctx->host_ud = hs;
    ctx->rel_Nat_succ       = cb_succ;
    ctx->rel_Nat_add        = cb_add;
    ctx->rel_Nat_sub        = cb_sub;
    ctx->rel_Nat_mul        = cb_mul;
    ctx->rel_Nat_pow        = cb_pow;
    ctx->rel_Nat_gcd        = cb_gcd;
    ctx->rel_Nat_mod        = cb_mod;
    ctx->rel_Nat_div        = cb_div;
    ctx->rel_Nat_land       = cb_land;
    ctx->rel_Nat_lor        = cb_lor;
    ctx->rel_Nat_xor        = cb_xor;
    ctx->rel_Nat_shiftLeft  = cb_shl;
    ctx->rel_Nat_shiftRight = cb_shr;
    ctx->rel_Nat_beq        = cb_beq;
    ctx->rel_Nat_ble        = cb_ble;
    ctx->rel_decline        = cb_decline;
}

/* ---- Neutral AST for parsed declarations (allows fast multi-iter bench & dual backend) ---- */

typedef struct { bool is_str; uint64_t pre; char *str; size_t slen; } NameDef;
typedef enum { LK_SUCC, LK_MAX, LK_IMAX, LK_PARAM } LvlKind;
typedef struct { LvlKind kind; uint64_t a, b; } LvlDef;
typedef enum {
    EK_BVAR, EK_SORT, EK_CONST, EK_APP, EK_LAM, EK_PI, EK_LET, EK_NAT, EK_STR, EK_PROJ
} ExprKind;
typedef struct {
    ExprKind kind;
    uint64_t a, b, c;
    uint64_t *us; size_t nus;
    char *str; size_t slen;
} ExprDef;

typedef enum { DK_AXIOM, DK_DEF, DK_THM, DK_OPAQUE, DK_QUOT, DK_IND } DeclKind;
typedef enum { HK_OPAQUE, HK_ABBREV, HK_REG } HintKind;
typedef enum { SK_SAFE, SK_PARTIAL, SK_UNSAFE } SafeKind;
typedef enum { QK_TYPE, QK_CTOR, QK_LIFT, QK_IND } QuotK;

typedef struct {
    uint64_t nm, ty, np, ni, nn;
    uint64_t *lps; size_t nlps;
    uint64_t *all; size_t nall;
    uint64_t *ctors; size_t nctors;
    bool is_rec, is_refl, is_unsafe;
} IndTypeRec;

typedef struct {
    uint64_t nm, ty, ind, cidx, np, nf;
    uint64_t *lps; size_t nlps;
    bool is_unsafe;
} IndCtorRec;

typedef struct { uint64_t ctor, nfields, rhs; } RecRuleRec;

typedef struct {
    uint64_t nm, ty, np, ni, nmot, nmin;
    uint64_t *lps; size_t nlps;
    uint64_t *all; size_t nall;
    RecRuleRec *rules; size_t nrules;
    bool k, is_unsafe;
} IndRecRec;

typedef struct {
    DeclKind kind;
    uint64_t nm, ty, val;
    uint64_t *lps; size_t nlps;
    bool is_unsafe;
    HintKind hkind; uint64_t hreg;
    SafeKind skind;
    QuotK qkind;
    IndTypeRec *types; size_t ntypes;
    IndCtorRec *ctors; size_t nctors;
    IndRecRec  *recs;  size_t nrecs;
    char *lead_fmt;
    size_t lead_fmt_len;
} DeclRec;

typedef struct {
    NameDef *names;  size_t nnames, cap_names;   /* slot 0 = anon */
    LvlDef  *lvls;   size_t nlvls,  cap_lvls;    /* slot 0 = zero */
    ExprDef *exprs;  size_t nexprs, cap_exprs;
    DeclRec *decls;  size_t ndecls, cap_decls;
    char **name_fmt; size_t *name_fmt_len; size_t cap_nfmt;
    bool has_meta;
    char fmt_ver[64];
} ParsedStream;

static void ps_free(ParsedStream *ps) {
    for (size_t i = 0; i < ps->nnames; i++) free(ps->names[i].str);
    free(ps->names);
    free(ps->lvls);
    for (size_t i = 0; i < ps->nexprs; i++) {
        free(ps->exprs[i].us);
        free(ps->exprs[i].str);
    }
    free(ps->exprs);
    for (size_t i = 0; i < ps->ndecls; i++) {
        DeclRec *d = &ps->decls[i];
        free(d->lps);
        free(d->lead_fmt);
        for (size_t j = 0; j < d->ntypes; j++) {
            free(d->types[j].lps); free(d->types[j].all); free(d->types[j].ctors);
        }
        free(d->types);
        for (size_t j = 0; j < d->nctors; j++) free(d->ctors[j].lps);
        free(d->ctors);
        for (size_t j = 0; j < d->nrecs; j++) {
            free(d->recs[j].lps); free(d->recs[j].all); free(d->recs[j].rules);
        }
        free(d->recs);
    }
    free(ps->decls);
    for (size_t i = 0; i < ps->nnames; i++) free(ps->name_fmt[i]);
    free(ps->name_fmt);
    free(ps->name_fmt_len);
    memset(ps, 0, sizeof *ps);
}

static bool jv_streq(const JVal *v, const char *lit) {
    size_t n = strlen(lit);
    return v && v->kind == JV_STR && v->slen == n && memcmp(v->sval, lit, n) == 0;
}

static bool valid_bi(const JVal *v) {
    return jv_streq(v, "default") || jv_streq(v, "implicit") ||
           jv_streq(v, "strictImplicit") || jv_streq(v, "instImplicit");
}

static bool decode_id_list(const IdMap *map, const JVal *arr, uint64_t **out, size_t *nout) {
    if (!arr || arr->kind != JV_ARR) return false;
    *nout = arr->narr;
    *out = arr->narr ? (uint64_t *)xmalloc(arr->narr * sizeof(uint64_t)) : NULL;
    for (size_t i = 0; i < arr->narr; i++) {
        uint64_t raw = 0, slot = 0;
        if (!jv_u64(arr->arr[i], &raw) || !idm_get(map, raw, &slot)) {
            free(*out); *out = NULL; *nout = 0; return false;
        }
        (*out)[i] = slot;
    }
    return true;
}

static bool check_id_list(const IdMap *map, const JVal *arr) {
    if (!arr || arr->kind != JV_ARR) return false;
    for (size_t i = 0; i < arr->narr; i++) {
        uint64_t raw = 0, slot = 0;
        if (!jv_u64(arr->arr[i], &raw) || !idm_get(map, raw, &slot)) return false;
    }
    return true;
}

static bool lookup_id(const IdMap *map, const JVal *v, uint64_t *slot) {
    uint64_t raw = 0;
    return jv_u64(v, &raw) && idm_get(map, raw, slot);
}

static char *format_name_slot(const ParsedStream *ps, uint64_t slot, size_t *len_out) {
    if (slot == 0) { if (len_out) *len_out = 0u; return xstrndup("", 0u); }
    const NameDef *nd = &ps->names[slot];
    const char *pre = ps->name_fmt[nd->pre];
    size_t pl = ps->name_fmt_len[nd->pre];
    size_t total = pl + (pl ? 1u : 0u) + nd->slen;
    char *r = (char *)xmalloc(total + 1u);
    size_t o = 0;
    if (pl) { memcpy(r, pre, pl); o += pl; r[o++] = '.'; }
    memcpy(r + o, nd->str, nd->slen);
    r[o + nd->slen] = '\0';
    if (len_out) *len_out = total;
    return r;
}

static bool jv_is_ascii_digits(const char *s, size_t len) {
    if (!s || len == 0u) return false;
    for (size_t i = 0; i < len; i++) {
        if (s[i] < '0' || s[i] > '9') return false;
    }
    return true;
}

static bool is_semver_ident_char(char c) {
    return (c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') ||
           (c >= 'a' && c <= 'z') || c == '-';
}

static bool scan_semver_num(const char *s, size_t len, size_t *pos) {
    if (*pos >= len || s[*pos] < '0' || s[*pos] > '9') return false;
    if (s[*pos] == '0') {
        (*pos)++;
        return !(*pos < len && s[*pos] >= '0' && s[*pos] <= '9');
    }
    while (*pos < len && s[*pos] >= '0' && s[*pos] <= '9') (*pos)++;
    return true;
}

static bool scan_semver_ids(const char *s, size_t len, size_t *pos,
                            bool forbid_num_lead_zero, char stop_ch) {
    for (;;) {
        size_t start = *pos;
        bool all_digits = true;
        while (*pos < len && s[*pos] != '.' && s[*pos] != stop_ch) {
            char c = s[*pos];
            if (!is_semver_ident_char(c)) return false;
            if (c < '0' || c > '9') all_digits = false;
            (*pos)++;
        }
        size_t idlen = *pos - start;
        if (idlen == 0u) return false;
        if (forbid_num_lead_zero && all_digits && idlen > 1u && s[start] == '0') return false;
        if (*pos < len && s[*pos] == '.') { (*pos)++; continue; }
        return true;
    }
}

/* Full SemVer 2.0.0 grammar with unbounded numeric identifiers */
static bool is_semver_200(const char *s, size_t len) {
    if (!s || len == 0u || memchr(s, '\0', len) != NULL) return false;
    size_t p = 0;
    if (!scan_semver_num(s, len, &p) || p >= len || s[p] != '.') return false;
    p++;
    if (!scan_semver_num(s, len, &p) || p >= len || s[p] != '.') return false;
    p++;
    if (!scan_semver_num(s, len, &p)) return false;
    if (p < len && s[p] == '-') {
        p++;
        if (!scan_semver_ids(s, len, &p, true, '+')) return false;
    }
    if (p < len && s[p] == '+') {
        p++;
        if (!scan_semver_ids(s, len, &p, false, '\0')) return false;
    }
    return p == len;
}

static bool validate_str_obj_req(const JVal *o, const char *k1, const char *k2) {
    if (!o || o->kind != JV_OBJ || o->nobj != 2u) return false;
    const JVal *v1 = jobj_get(o, k1);
    const JVal *v2 = jobj_get(o, k2);
    return v1 && v1->kind == JV_STR && v2 && v2->kind == JV_STR;
}

/* Characters escaped as \uXXXX in diagnostics (matching TCalcSpec.LeanKernel.hiddenChar). */
static bool lp_hidden_char(uint32_t cp) {
    return cp < 0x20u || (cp >= 0x7fu && cp < 0xa0u) || cp == 0xadu || cp == 0x61cu ||
           cp == 0x180eu || (cp >= 0x200bu && cp <= 0x200fu) ||
           (cp >= 0x2028u && cp <= 0x202eu) || (cp >= 0x2060u && cp <= 0x2064u) ||
           (cp >= 0x2066u && cp <= 0x206fu) || cp == 0xfeffu ||
           (cp >= 0xfff9u && cp <= 0xfffbu);
}

static size_t lp_fmt_visible(char *dst, size_t cap, const char *s, size_t n) {
    const unsigned char *u = (const unsigned char *)s;
    size_t i = 0u, out = 0u;
    static const uint32_t least[5] = {0u, 0u, 0x80u, 0x800u, 0x10000u};
    while (i < n) {
        uint32_t cp = u[i];
        size_t k = 1u;
        if (cp >= 0x80u) {
            size_t need = (cp & 0xe0u) == 0xc0u ? 2u
                        : (cp & 0xf0u) == 0xe0u ? 3u
                        : (cp & 0xf8u) == 0xf0u ? 4u : 0u;
            uint32_t v = need == 2u ? (cp & 0x1fu)
                       : need == 3u ? (cp & 0x0fu) : (cp & 0x07u);
            bool ok = need != 0u && i + need <= n;
            for (size_t j = 1u; ok && j < need; j++) {
                if ((u[i + j] & 0xc0u) != 0x80u) ok = false;
                else v = (v << 6) | (uint32_t)(u[i + j] & 0x3fu);
            }
            if (ok && (v < least[need] || v > 0x10ffffu || (v >= 0xd800u && v <= 0xdfffu)))
                ok = false;
            if (!ok) {
                char tmp[8];
                int w = snprintf(tmp, sizeof tmp, "\\x%02x", (unsigned)u[i]);
                if (w > 0) {
                    for (int t = 0; t < w; t++) {
                        if (out + 1u < cap) dst[out] = tmp[t];
                        out++;
                    }
                }
                i++;
                continue;
            }
            cp = v;
            k = need;
        }
        if (cp == '\\') {
            if (out + 1u < cap) dst[out] = '\\';
            out++;
            if (out + 1u < cap) dst[out] = '\\';
            out++;
        } else if (lp_hidden_char(cp)) {
            char tmp[8];
            int w = snprintf(tmp, sizeof tmp, "\\u%04x", (unsigned)cp);
            if (w > 0) {
                for (int t = 0; t < w; t++) {
                    if (out + 1u < cap) dst[out] = tmp[t];
                    out++;
                }
            }
        } else {
            for (size_t t = 0u; t < k; t++) {
                if (out + 1u < cap) dst[out] = (char)u[i + t];
                out++;
            }
        }
        i += k;
    }
    if (cap > 0u) dst[out < cap ? out : cap - 1u] = '\0';
    return out;
}

static void lp_fprint_visible(FILE *fp, const char *s) {
    if (!s) return;
    size_t n = strlen(s);
    char stack_buf[512];
    size_t need = lp_fmt_visible(stack_buf, sizeof stack_buf, s, n);
    if (need < sizeof stack_buf) {
        fwrite(stack_buf, 1u, need, fp);
        return;
    }
    char *heap_buf = (char *)xmalloc(need + 1u);
    lp_fmt_visible(heap_buf, need + 1u, s, n);
    fwrite(heap_buf, 1u, need, fp);
    free(heap_buf);
}

static void set_lead_fmt(const ParsedStream *ps, DeclRec *dr, uint64_t slot) {
    size_t n = ps->name_fmt_len[slot];
    dr->lead_fmt = xstrndup(ps->name_fmt[slot], n);
    dr->lead_fmt_len = n;
}

/* Returns: 0 = ok, 1 = reject, 2 = decline */
static int parse_ndjson_fp(FILE *fp, ParsedStream *ps, char *err, size_t ecap) {
    memset(ps, 0, sizeof *ps);
    err[0] = '\0';

    IdMap nmap = {0}, lmap = {0}, emap = {0};
    ps->cap_names = 256u;
    ps->names = (NameDef *)xcalloc(ps->cap_names, sizeof *ps->names);
    ps->name_fmt = (char **)xcalloc(ps->cap_names, sizeof *ps->name_fmt);
    ps->name_fmt_len = (size_t *)xcalloc(ps->cap_names, sizeof *ps->name_fmt_len);
    ps->name_fmt[0] = xstrndup("", 0u);
    ps->name_fmt_len[0] = 0u;
    ps->nnames = 1u;
    idm_put_fresh(&nmap, 0u, 0u);

    ps->cap_lvls = 128u;
    ps->lvls = (LvlDef *)xcalloc(ps->cap_lvls, sizeof *ps->lvls);
    ps->nlvls = 1u;
    idm_put_fresh(&lmap, 0u, 0u);

    char *line = NULL;
    size_t lcap = 0;
    ssize_t lread;
    int rc = 0;
    size_t lineno = 0;
    while ((lread = getline(&line, &lcap, fp)) >= 0) {
        lineno++;
        size_t len = (size_t)lread;
        if (len > 0 && line[len - 1u] == '\n') len--;
        if (len > 0 && line[len - 1u] == '\r') len--;
        if (len == 0u) {
            snprintf(err, ecap, "line %zu: empty or blank NDJSON line", lineno);
            rc = 1; break;
        }
        /* Reject embedded NUL bytes in raw line */
        if (memchr(line, '\0', len) != NULL) {
            snprintf(err, ecap, "line %zu: embedded NUL byte", lineno);
            rc = 1; break;
        }
        JParse jp = {line, line + len, err, ecap};
        JVal *root = jparse_val(&jp, 0);
        if (!root) { rc = 1; break; }
        jskip(&jp);
        if (jp.p < jp.end || root->kind != JV_OBJ) {
            jv_free(root);
            snprintf(err, ecap, "line %zu: malformed NDJSON object", lineno);
            rc = 1; break;
        }

        const JVal *v = NULL;
        if (lineno == 1u) {
            v = jobj_get(root, "meta");
            if (!v || v->kind != JV_OBJ || root->nobj != 1u) {
                snprintf(err, ecap, "line 1: missing or malformed required meta header");
                rc = 1;
            } else {
                const JVal *fmt = jobj_get(v, "format");
                const JVal *exv = jobj_get(v, "exporter");
                const JVal *lnv = jobj_get(v, "lean");
                const JVal *ver = (fmt && fmt->kind == JV_OBJ) ? jobj_get(fmt, "version") : NULL;
                if (!ver || ver->kind != JV_STR || !is_semver_200(ver->sval, ver->slen)) {
                    snprintf(err, ecap, "line 1: malformed or missing meta.format.version (expected SemVer 2.0.0)");
                    rc = 1;
                } else if (ver->slen != 5u || memcmp(ver->sval, "3.1.0", 5u) != 0) {
                    /* Check version before 3.1.0-specific meta fields (another format version may differ). */
                    ps->has_meta = true;
                    snprintf(ps->fmt_ver, sizeof ps->fmt_ver, "%.*s", (int)ver->slen, ver->sval);
                    snprintf(err, ecap, "unsupported format version %.*s (only 3.1.0 supported)", (int)ver->slen, ver->sval);
                    rc = 2;
                } else if (fmt->nobj != 1u || v->nobj != 3u ||
                    !validate_str_obj_req(exv, "name", "version") ||
                    !validate_str_obj_req(lnv, "version", "githash")) {
                    snprintf(err, ecap, "line 1: malformed, missing, or unknown field in meta header");
                    rc = 1;
                } else {
                    ps->has_meta = true;
                    snprintf(ps->fmt_ver, sizeof ps->fmt_ver, "%.*s", (int)ver->slen, ver->sval);
                }
            }
        } else if (jobj_get(root, "meta") != NULL) {
            snprintf(err, ecap, "line %zu: unexpected meta record after line 1", lineno);
            rc = 1;
        } else if ((v = jobj_get(root, "in")) != NULL) {
            uint64_t idx = 0, pre = 0;
            const JVal *sv = jobj_get(root, "str"), *nv = jobj_get(root, "num");
            if (root->nobj != 2u || !jv_u64(v, &idx) || idx == 0u) {
                snprintf(err, ecap, "line %zu: invalid name record", lineno); rc = 1;
            } else if (sv && sv->kind == JV_OBJ && sv->nobj == 2u && !nv) {
                const JVal *ss = jobj_get(sv, "str");
                /* stricter than the reference on names containing NUL */
                if (!lookup_id(&nmap, jobj_get(sv, "pre"), &pre) || !ss || ss->kind != JV_STR ||
                    memchr(ss->sval, '\0', ss->slen) != NULL) {
                    snprintf(err, ecap, "line %zu: malformed name.str (or embedded NUL)", lineno); rc = 1;
                } else {
                    if (ps->nnames == ps->cap_names) {
                        ps->cap_names *= 2u;
                        ps->names = (NameDef *)xrealloc(ps->names, ps->cap_names * sizeof *ps->names);
                        ps->name_fmt = (char **)xrealloc(ps->name_fmt, ps->cap_names * sizeof *ps->name_fmt);
                        ps->name_fmt_len = (size_t *)xrealloc(ps->name_fmt_len, ps->cap_names * sizeof *ps->name_fmt_len);
                    }
                    uint64_t slot = ps->nnames++;
                    ps->names[slot] = (NameDef){true, pre, xstrndup(ss->sval, ss->slen), ss->slen};
                    ps->name_fmt[slot] = format_name_slot(ps, slot, &ps->name_fmt_len[slot]);
                    if (!idm_put_fresh(&nmap, idx, slot)) {
                        snprintf(err, ecap, "line %zu: duplicate name index", lineno); rc = 1;
                    }
                }
            } else if (nv && nv->kind == JV_OBJ && nv->nobj == 2u && !sv) {
                const JVal *iv = jobj_get(nv, "i");
                if (!lookup_id(&nmap, jobj_get(nv, "pre"), &pre) || !iv || iv->kind != JV_NUM ||
                    !jv_is_nonneg_int_str(iv->sval, iv->slen)) {
                    snprintf(err, ecap, "line %zu: malformed name.num", lineno); rc = 1;
                } else {
                    if (ps->nnames == ps->cap_names) {
                        ps->cap_names *= 2u;
                        ps->names = (NameDef *)xrealloc(ps->names, ps->cap_names * sizeof *ps->names);
                        ps->name_fmt = (char **)xrealloc(ps->name_fmt, ps->cap_names * sizeof *ps->name_fmt);
                        ps->name_fmt_len = (size_t *)xrealloc(ps->name_fmt_len, ps->cap_names * sizeof *ps->name_fmt_len);
                    }
                    uint64_t slot = ps->nnames++;
                    ps->names[slot] = (NameDef){false, pre, xstrndup(iv->sval, iv->slen), iv->slen};
                    ps->name_fmt[slot] = format_name_slot(ps, slot, &ps->name_fmt_len[slot]);
                    if (!idm_put_fresh(&nmap, idx, slot)) {
                        snprintf(err, ecap, "line %zu: duplicate name index", lineno); rc = 1;
                    }
                }
            } else {
                snprintf(err, ecap, "line %zu: unknown name record", lineno); rc = 1;
            }
        } else if ((v = jobj_get(root, "il")) != NULL) {
            uint64_t idx = 0, a = 0, b = 0;
            LvlDef ld = {0};
            const JVal *k = NULL;
            if (root->nobj != 2u || !jv_u64(v, &idx) || idx == 0u) { rc = 1; }
            else if ((k = jobj_get(root, "succ")) != NULL) {
                if (!lookup_id(&lmap, k, &a)) rc = 1;
                ld = (LvlDef){LK_SUCC, a, 0u};
            } else if ((k = jobj_get(root, "max")) != NULL && k->kind == JV_ARR && k->narr == 2u) {
                if (!lookup_id(&lmap, k->arr[0], &a) || !lookup_id(&lmap, k->arr[1], &b)) rc = 1;
                ld = (LvlDef){LK_MAX, a, b};
            } else if ((k = jobj_get(root, "imax")) != NULL && k->kind == JV_ARR && k->narr == 2u) {
                if (!lookup_id(&lmap, k->arr[0], &a) || !lookup_id(&lmap, k->arr[1], &b)) rc = 1;
                ld = (LvlDef){LK_IMAX, a, b};
            } else if ((k = jobj_get(root, "param")) != NULL) {
                if (!lookup_id(&nmap, k, &a)) rc = 1;
                ld = (LvlDef){LK_PARAM, a, 0u};
            } else { rc = 1; }
            if (rc == 0) {
                if (ps->nlvls == ps->cap_lvls) {
                    ps->cap_lvls *= 2u;
                    ps->lvls = (LvlDef *)xrealloc(ps->lvls, ps->cap_lvls * sizeof *ps->lvls);
                }
                uint64_t slot = ps->nlvls++;
                ps->lvls[slot] = ld;
                if (!idm_put_fresh(&lmap, idx, slot)) rc = 1;
            }
            if (rc) snprintf(err, ecap, "line %zu: malformed level record", lineno);
        } else if ((v = jobj_get(root, "ie")) != NULL) {
            uint64_t idx = 0;
            const JVal *k = NULL;
            bool is_mdata = false;
            uint64_t mdata_slot = 0;
            ExprDef ed = {0};
            if (root->nobj != 2u || !jv_u64(v, &idx)) { rc = 1; }
            else if ((k = jobj_get(root, "bvar")) != NULL) {
                uint64_t bi = 0;
                /* Lean's bvar index ceiling: 2^20 - 2 (strictly below TB_IMM_PAY) */
                if (!jv_u64(k, &bi) || bi > UINT64_C(1048574)) rc = 1;
                ed.kind = EK_BVAR; ed.a = bi;
            } else if ((k = jobj_get(root, "sort")) != NULL) {
                if (!lookup_id(&lmap, k, &ed.a)) rc = 1;
                ed.kind = EK_SORT;
            } else if ((k = jobj_get(root, "const")) != NULL && k->kind == JV_OBJ && k->nobj == 2u) {
                if (!lookup_id(&nmap, jobj_get(k, "name"), &ed.a) ||
                    !decode_id_list(&lmap, jobj_get(k, "us"), &ed.us, &ed.nus)) rc = 1;
                ed.kind = EK_CONST;
            } else if ((k = jobj_get(root, "app")) != NULL && k->kind == JV_OBJ && k->nobj == 2u) {
                if (!lookup_id(&emap, jobj_get(k, "fn"), &ed.a) ||
                    !lookup_id(&emap, jobj_get(k, "arg"), &ed.b)) rc = 1;
                ed.kind = EK_APP;
            } else if ((k = jobj_get(root, "lam")) != NULL && k->kind == JV_OBJ && k->nobj == 4u) {
                uint64_t dummy = 0;
                if (!valid_bi(jobj_get(k, "binderInfo")) ||
                    !lookup_id(&nmap, jobj_get(k, "name"), &dummy) ||
                    !lookup_id(&emap, jobj_get(k, "type"), &ed.a) ||
                    !lookup_id(&emap, jobj_get(k, "body"), &ed.b)) rc = 1;
                ed.kind = EK_LAM;
            } else if ((k = jobj_get(root, "forallE")) != NULL && k->kind == JV_OBJ && k->nobj == 4u) {
                uint64_t dummy = 0;
                if (!valid_bi(jobj_get(k, "binderInfo")) ||
                    !lookup_id(&nmap, jobj_get(k, "name"), &dummy) ||
                    !lookup_id(&emap, jobj_get(k, "type"), &ed.a) ||
                    !lookup_id(&emap, jobj_get(k, "body"), &ed.b)) rc = 1;
                ed.kind = EK_PI;
            } else if ((k = jobj_get(root, "letE")) != NULL && k->kind == JV_OBJ && k->nobj == 5u) {
                uint64_t dummy = 0;
                const JVal *nd = jobj_get(k, "nondep");
                if (!nd || nd->kind != JV_BOOL ||
                    !lookup_id(&nmap, jobj_get(k, "name"), &dummy) ||
                    !lookup_id(&emap, jobj_get(k, "type"), &ed.a) ||
                    !lookup_id(&emap, jobj_get(k, "value"), &ed.b) ||
                    !lookup_id(&emap, jobj_get(k, "body"), &ed.c)) rc = 1;
                ed.kind = EK_LET;
            } else if ((k = jobj_get(root, "natVal")) != NULL && k->kind == JV_STR) {
                if (!jv_is_ascii_digits(k->sval, k->slen)) rc = 1;
                else {
                    const char *ns = k->sval;
                    size_t nlen = k->slen;
                    while (nlen > 1u && ns[0] == '0') { ns++; nlen--; }
                    ed.kind = EK_NAT; ed.str = xstrndup(ns, nlen); ed.slen = nlen;
                }
            } else if ((k = jobj_get(root, "strVal")) != NULL && k->kind == JV_STR) {
                ed.kind = EK_STR; ed.str = xstrndup(k->sval, k->slen); ed.slen = k->slen;
            } else if ((k = jobj_get(root, "proj")) != NULL && k->kind == JV_OBJ && k->nobj == 3u) {
                if (!lookup_id(&nmap, jobj_get(k, "typeName"), &ed.a) ||
                    !jv_u64(jobj_get(k, "idx"), &ed.b) ||
                    !lookup_id(&emap, jobj_get(k, "struct"), &ed.c)) rc = 1;
                ed.kind = EK_PROJ;
            } else if ((k = jobj_get(root, "mdata")) != NULL && k->kind == JV_OBJ && k->nobj == 2u) {
                const JVal *md = jobj_get(k, "data");
                is_mdata = true;
                if (!md || md->kind != JV_OBJ ||
                    !lookup_id(&emap, jobj_get(k, "expr"), &mdata_slot)) rc = 1;
            } else { rc = 1; }

            if (rc == 0) {
                if (is_mdata) {
                    if (!idm_put_fresh(&emap, idx, mdata_slot)) rc = 1;
                } else {
                    if (ps->nexprs == ps->cap_exprs) {
                        ps->cap_exprs = ps->cap_exprs ? ps->cap_exprs * 2u : 512u;
                        ps->exprs = (ExprDef *)xrealloc(ps->exprs, ps->cap_exprs * sizeof *ps->exprs);
                    }
                    uint64_t slot = ps->nexprs++;
                    ps->exprs[slot] = ed;
                    if (!idm_put_fresh(&emap, idx, slot)) rc = 1;
                }
            } else {
                free(ed.us); free(ed.str);
            }
            if (rc) snprintf(err, ecap, "line %zu: malformed expr record", lineno);
        } else {
            DeclRec dr = {0};
            if (root->nobj != 1u) {
                snprintf(err, ecap, "line %zu: expected exactly one declaration key", lineno);
                rc = 1;
            } else if ((v = jobj_get(root, "axiom")) != NULL && v->kind == JV_OBJ && v->nobj == 4u) {
                const JVal *iu = jobj_get(v, "isUnsafe");
                dr.kind = DK_AXIOM;
                if (!lookup_id(&nmap, jobj_get(v, "name"), &dr.nm) ||
                    !decode_id_list(&nmap, jobj_get(v, "levelParams"), &dr.lps, &dr.nlps) ||
                    !lookup_id(&emap, jobj_get(v, "type"), &dr.ty) ||
                    !iu || iu->kind != JV_BOOL) rc = 1;
                else { dr.is_unsafe = iu->bval; set_lead_fmt(ps, &dr, dr.nm); }
            } else if ((v = jobj_get(root, "def")) != NULL && v->kind == JV_OBJ && v->nobj == 7u) {
                const JVal *hv = jobj_get(v, "hints"), *sv = jobj_get(v, "safety");
                dr.kind = DK_DEF;
                if (!hv) rc = 1;
                else if (jv_streq(hv, "opaque")) dr.hkind = HK_OPAQUE;
                else if (jv_streq(hv, "abbrev")) dr.hkind = HK_ABBREV;
                else if (hv->kind == JV_OBJ && hv->nobj == 1u &&
                         jv_u64(jobj_get(hv, "regular"), &dr.hreg) &&
                         dr.hreg <= (uint64_t)UINT32_MAX) dr.hkind = HK_REG;
                else rc = 1;
                if (jv_streq(sv, "safe")) dr.skind = SK_SAFE;
                else if (jv_streq(sv, "partial")) dr.skind = SK_PARTIAL;
                else if (jv_streq(sv, "unsafe")) dr.skind = SK_UNSAFE;
                else rc = 1;
                if (rc == 0 && (!lookup_id(&nmap, jobj_get(v, "name"), &dr.nm) ||
                    !decode_id_list(&nmap, jobj_get(v, "levelParams"), &dr.lps, &dr.nlps) ||
                    !lookup_id(&emap, jobj_get(v, "type"), &dr.ty) ||
                    !lookup_id(&emap, jobj_get(v, "value"), &dr.val) ||
                    !check_id_list(&nmap, jobj_get(v, "all")))) rc = 1;
                if (rc == 0) set_lead_fmt(ps, &dr, dr.nm);
            } else if ((v = jobj_get(root, "thm")) != NULL && v->kind == JV_OBJ && v->nobj == 5u) {
                dr.kind = DK_THM;
                if (!lookup_id(&nmap, jobj_get(v, "name"), &dr.nm) ||
                    !decode_id_list(&nmap, jobj_get(v, "levelParams"), &dr.lps, &dr.nlps) ||
                    !lookup_id(&emap, jobj_get(v, "type"), &dr.ty) ||
                    !lookup_id(&emap, jobj_get(v, "value"), &dr.val) ||
                    !check_id_list(&nmap, jobj_get(v, "all"))) rc = 1;
                else set_lead_fmt(ps, &dr, dr.nm);
            } else if ((v = jobj_get(root, "opaque")) != NULL && v->kind == JV_OBJ && v->nobj == 6u) {
                const JVal *iu = jobj_get(v, "isUnsafe");
                dr.kind = DK_OPAQUE;
                if (!lookup_id(&nmap, jobj_get(v, "name"), &dr.nm) ||
                    !decode_id_list(&nmap, jobj_get(v, "levelParams"), &dr.lps, &dr.nlps) ||
                    !lookup_id(&emap, jobj_get(v, "type"), &dr.ty) ||
                    !lookup_id(&emap, jobj_get(v, "value"), &dr.val) ||
                    !iu || iu->kind != JV_BOOL ||
                    !check_id_list(&nmap, jobj_get(v, "all"))) rc = 1;
                else { dr.is_unsafe = iu->bval; set_lead_fmt(ps, &dr, dr.nm); }
            } else if ((v = jobj_get(root, "quot")) != NULL && v->kind == JV_OBJ && v->nobj == 4u) {
                const JVal *qk = jobj_get(v, "kind");
                dr.kind = DK_QUOT;
                if (jv_streq(qk, "type")) dr.qkind = QK_TYPE;
                else if (jv_streq(qk, "ctor")) dr.qkind = QK_CTOR;
                else if (jv_streq(qk, "lift")) dr.qkind = QK_LIFT;
                else if (jv_streq(qk, "ind")) dr.qkind = QK_IND;
                else rc = 1;
                if (rc == 0 && (!lookup_id(&nmap, jobj_get(v, "name"), &dr.nm) ||
                    !decode_id_list(&nmap, jobj_get(v, "levelParams"), &dr.lps, &dr.nlps) ||
                    !lookup_id(&emap, jobj_get(v, "type"), &dr.ty))) rc = 1;
                if (rc == 0) set_lead_fmt(ps, &dr, dr.nm);
            } else if ((v = jobj_get(root, "inductive")) != NULL && v->kind == JV_OBJ && v->nobj == 3u) {
                const JVal *ts = jobj_get(v, "types"), *cs = jobj_get(v, "ctors"), *rs = jobj_get(v, "recs");
                dr.kind = DK_IND;
                if (!ts || ts->kind != JV_ARR || ts->narr == 0u ||
                    !cs || cs->kind != JV_ARR || !rs || rs->kind != JV_ARR) {
                    rc = 1;
                } else {
                    dr.ntypes = ts->narr; dr.types = (IndTypeRec *)xcalloc(ts->narr, sizeof *dr.types);
                    dr.nctors = cs->narr; dr.ctors = cs->narr ? (IndCtorRec *)xcalloc(cs->narr, sizeof *dr.ctors) : NULL;
                    dr.nrecs  = rs->narr; dr.recs  = rs->narr ? (IndRecRec *)xcalloc(rs->narr, sizeof *dr.recs) : NULL;
                    for (size_t i = 0; i < ts->narr && rc == 0; i++) {
                        const JVal *it = ts->arr[i];
                        IndTypeRec *o = &dr.types[i];
                        const JVal *ir = jobj_get(it, "isRec"), *ix = jobj_get(it, "isReflexive"),
                                   *iu = jobj_get(it, "isUnsafe"), *nn = jobj_get(it, "numNested");
                        if (!it || it->kind != JV_OBJ || it->nobj != 11u ||
                            !lookup_id(&nmap, jobj_get(it, "name"), &o->nm) ||
                            !decode_id_list(&nmap, jobj_get(it, "levelParams"), &o->lps, &o->nlps) ||
                            !lookup_id(&emap, jobj_get(it, "type"), &o->ty) ||
                            !jv_u64(jobj_get(it, "numParams"), &o->np) ||
                            !jv_u64(jobj_get(it, "numIndices"), &o->ni) ||
                            !nn || !jv_u64(nn, &o->nn) ||
                            !decode_id_list(&nmap, jobj_get(it, "all"), &o->all, &o->nall) ||
                            !decode_id_list(&nmap, jobj_get(it, "ctors"), &o->ctors, &o->nctors) ||
                            !ir || ir->kind != JV_BOOL || !ix || ix->kind != JV_BOOL ||
                            !iu || iu->kind != JV_BOOL) rc = 1;
                        else { o->is_rec = ir->bval; o->is_refl = ix->bval; o->is_unsafe = iu->bval; }
                    }
                    for (size_t i = 0; i < cs->narr && rc == 0; i++) {
                        const JVal *ic = cs->arr[i];
                        IndCtorRec *o = &dr.ctors[i];
                        const JVal *iu = jobj_get(ic, "isUnsafe");
                        if (!ic || ic->kind != JV_OBJ || ic->nobj != 8u ||
                            !lookup_id(&nmap, jobj_get(ic, "name"), &o->nm) ||
                            !decode_id_list(&nmap, jobj_get(ic, "levelParams"), &o->lps, &o->nlps) ||
                            !lookup_id(&emap, jobj_get(ic, "type"), &o->ty) ||
                            !lookup_id(&nmap, jobj_get(ic, "induct"), &o->ind) ||
                            !jv_u64(jobj_get(ic, "cidx"), &o->cidx) ||
                            !jv_u64(jobj_get(ic, "numParams"), &o->np) ||
                            !jv_u64(jobj_get(ic, "numFields"), &o->nf) ||
                            !iu || iu->kind != JV_BOOL) rc = 1;
                        else o->is_unsafe = iu->bval;
                    }
                    for (size_t i = 0; i < rs->narr && rc == 0; i++) {
                        const JVal *ir = rs->arr[i];
                        IndRecRec *o = &dr.recs[i];
                        const JVal *rls = jobj_get(ir, "rules"), *kv = jobj_get(ir, "k"), *iu = jobj_get(ir, "isUnsafe");
                        if (!ir || ir->kind != JV_OBJ || ir->nobj != 11u ||
                            !lookup_id(&nmap, jobj_get(ir, "name"), &o->nm) ||
                            !decode_id_list(&nmap, jobj_get(ir, "levelParams"), &o->lps, &o->nlps) ||
                            !lookup_id(&emap, jobj_get(ir, "type"), &o->ty) ||
                            !decode_id_list(&nmap, jobj_get(ir, "all"), &o->all, &o->nall) ||
                            !jv_u64(jobj_get(ir, "numParams"), &o->np) ||
                            !jv_u64(jobj_get(ir, "numIndices"), &o->ni) ||
                            !jv_u64(jobj_get(ir, "numMotives"), &o->nmot) ||
                            !jv_u64(jobj_get(ir, "numMinors"), &o->nmin) ||
                            !rls || rls->kind != JV_ARR || !kv || kv->kind != JV_BOOL ||
                            !iu || iu->kind != JV_BOOL) rc = 1;
                        else {
                            o->k = kv->bval; o->is_unsafe = iu->bval;
                            o->nrules = rls->narr;
                            o->rules = rls->narr ? (RecRuleRec *)xcalloc(rls->narr, sizeof *o->rules) : NULL;
                            for (size_t j = 0; j < rls->narr && rc == 0; j++) {
                                const JVal *rr = rls->arr[j];
                                if (!rr || rr->kind != JV_OBJ || rr->nobj != 3u ||
                                    !lookup_id(&nmap, jobj_get(rr, "ctor"), &o->rules[j].ctor) ||
                                    !jv_u64(jobj_get(rr, "nfields"), &o->rules[j].nfields) ||
                                    !lookup_id(&emap, jobj_get(rr, "rhs"), &o->rules[j].rhs)) rc = 1;
                            }
                        }
                    }
                    if (rc == 0) {
                        dr.nm = dr.types[0].nm;
                        set_lead_fmt(ps, &dr, dr.nm);
                    }
                }
            } else {
                snprintf(err, ecap, "line %zu: unknown NDJSON record", lineno);
                rc = 1;
            }
            if (ps->ndecls == ps->cap_decls) {
                ps->cap_decls = ps->cap_decls ? ps->cap_decls * 2u : 64u;
                ps->decls = (DeclRec *)xrealloc(ps->decls, ps->cap_decls * sizeof *ps->decls);
            }
            ps->decls[ps->ndecls++] = dr;
            if (rc && err[0] == '\0') snprintf(err, ecap, "line %zu: malformed declaration", lineno);
        }
        jv_free(root);
        if (rc != 0) break;
    }
    free(line);
    if (rc == 0 && !ps->has_meta) {
        snprintf(err, ecap, "empty NDJSON stream: missing required meta header");
        rc = 1;
    }
    idm_free(&nmap); idm_free(&lmap); idm_free(&emap);
    return rc;
}

/* Returns: 0 = ok, 1 = reject, 2 = decline, 3 = I/O fault */
static int parse_ndjson_file(const char *path, ParsedStream *ps, char *err, size_t ecap) {
    memset(ps, 0, sizeof *ps);
    err[0] = '\0';
    FILE *fp = fopen(path, "rb");
    if (!fp) { snprintf(err, ecap, "cannot open %s: %s", path, strerror(errno)); return 3; }
    int rc = parse_ndjson_fp(fp, ps, err, ecap);
    fclose(fp);
    return rc;
}

/* ---- Compiled C11 execution ---- */

static TbTerm tb_list_from_slots(TbStore *S, const CNames *cn, const TbTerm *tbl,
                                 const uint64_t *slots, size_t n) {
    TbTerm acc = cn->sym_nil;
    for (size_t i = n; i-- > 0; ) acc = tb_mk2(S, cn->t_cons, tbl[slots[i]], acc);
    return acc;
}

static TbTerm tb_list_from_terms(TbStore *S, const CNames *cn, const TbTerm *arr, size_t n) {
    TbTerm acc = cn->sym_nil;
    for (size_t i = n; i-- > 0; ) acc = tb_mk2(S, cn->t_cons, arr[i], acc);
    return acc;
}

static TbTerm tb_encode_utf8_chars(TbStore *S, const CNames *cn, const char *s, size_t len) {
    size_t pos = 0, n = 0, cap = len + 1u;
    uint32_t *cps = (uint32_t *)xmalloc(cap * sizeof *cps);
    while (pos < len) {
        uint32_t cp = 0;
        (void)decode_utf8_one((const unsigned char *)s, len, &pos, &cp);
        cps[n++] = cp;
    }
    TbTerm acc = cn->sym_nil;
    for (size_t i = n; i-- > 0; ) acc = tb_mk2(S, cn->t_cons, TB_INT(cps[i]), acc);
    free(cps);
    return acc;
}

static bool tb_expr_is_closed(const TbStore *S, TbTerm t) {
    return tb_bvar_bound(S, t) == 0u;
}

static TbTerm tb_mk_name2(TbStore *S, const CNames *cn, const char *a, const char *b) {
    TbTerm n = tb_mk2(S, cn->t_nm_str, cn->sym_nm_anon, tb_intern_str_seg(S, a, strlen(a)));
    if (b) n = tb_mk2(S, cn->t_nm_str, n, tb_intern_str_seg(S, b, strlen(b)));
    return n;
}

typedef struct {
    bool allow_unsafe;
    bool allow_partial;
    bool standard_profile;
    const char *root;
    uint64_t max_bytes;
    size_t work_budget;
} RunCfg;

typedef struct {
    int rc; /* 0 accept, 1 reject, 2 decline, 3 fault */
    size_t decls_ok;
    uint64_t nat_guard_hits;
    uint64_t nat_calls;
    char msg[128];
} RunRes;

static bool name_eq_cstr(const char *s, size_t slen, const char *root, size_t rlen) {
    return s != NULL && slen == rlen && memcmp(s, root, rlen) == 0;
}

static bool stream_has_root(const ParsedStream *ps, const char *root) {
    if (!root) return true;
    size_t rlen = strlen(root);
    for (size_t i = 0; i < ps->ndecls; i++) {
        const DeclRec *d = &ps->decls[i];
        if (name_eq_cstr(d->lead_fmt, d->lead_fmt_len, root, rlen)) return true;
        if (d->kind == DK_IND) {
            for (size_t j = 0; j < d->ntypes; j++) {
                uint64_t nm = d->types[j].nm;
                if (name_eq_cstr(ps->name_fmt[nm], ps->name_fmt_len[nm], root, rlen)) return true;
            }
            for (size_t j = 0; j < d->nctors; j++) {
                uint64_t nm = d->ctors[j].nm;
                if (name_eq_cstr(ps->name_fmt[nm], ps->name_fmt_len[nm], root, rlen)) return true;
            }
            for (size_t j = 0; j < d->nrecs; j++) {
                uint64_t nm = d->recs[j].nm;
                if (name_eq_cstr(ps->name_fmt[nm], ps->name_fmt_len[nm], root, rlen)) return true;
            }
        }
    }
    return false;
}

static RunRes run_compiled_stream(const ParsedStream *ps, const RunCfg *cfg, double *check_ms_out) {
    RunRes res = {0};
    lp_Ctx ctx;
    lp_init(&ctx, 1u << 16);
    CNames cn;
    cnames_init(&ctx, &cn);
    HostState hs;
    wire_compiled_host(&ctx, &hs, &cn, cfg->max_bytes);

    double t0 = now_ms();
    TbStore *S = &ctx.S;

    if (!lp_act_cmd_init_policy(&ctx,
            cfg->allow_unsafe ? cn.sym_tt : cn.sym_ff,
            cfg->allow_partial ? cn.sym_tt : cn.sym_ff,
            cfg->standard_profile ? cn.sym_tt : cn.sym_ff)) {
        res.rc = 3; snprintf(res.msg, sizeof res.msg, "init-policy failed");
        lp_free(&ctx); return res;
    }
    if (cfg->standard_profile) {
        (void)lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "propext", NULL));
        (void)lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "Classical", "choice"));
        (void)lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "Quot", "sound"));
    }

    TbTerm *nm_t = (TbTerm *)xmalloc(ps->nnames * sizeof *nm_t);
    nm_t[0] = cn.sym_nm_anon;
    for (size_t i = 1; i < ps->nnames; i++) {
        const NameDef *nd = &ps->names[i];
        if (nd->is_str)
            nm_t[i] = tb_mk2(S, cn.t_nm_str, nm_t[nd->pre], tb_intern_str_seg(S, nd->str, nd->slen));
        else
            nm_t[i] = tb_mk2(S, cn.t_nm_num, nm_t[nd->pre], tb_encode_decimal(S, nd->str, nd->slen));
    }

    TbTerm *lv_t = (TbTerm *)xmalloc(ps->nlvls * sizeof *lv_t);
    lv_t[0] = cn.sym_l_zero;
    for (size_t i = 1; i < ps->nlvls; i++) {
        const LvlDef *ld = &ps->lvls[i];
        switch (ld->kind) {
            case LK_SUCC:  lv_t[i] = tb_mk1(S, cn.t_l_succ, lv_t[ld->a]); break;
            case LK_MAX:   lv_t[i] = tb_mk2(S, cn.t_l_max, lv_t[ld->a], lv_t[ld->b]); break;
            case LK_IMAX:  lv_t[i] = tb_mk2(S, cn.t_l_imax, lv_t[ld->a], lv_t[ld->b]); break;
            case LK_PARAM: lv_t[i] = tb_mk1(S, cn.t_l_param, nm_t[ld->a]); break;
        }
    }

    TbTerm *ex_t = ps->nexprs ? (TbTerm *)xmalloc(ps->nexprs * sizeof *ex_t) : NULL;
    for (size_t i = 0; i < ps->nexprs; i++) {
        const ExprDef *ed = &ps->exprs[i];
        switch (ed->kind) {
            case EK_BVAR:  ex_t[i] = TB_BVAR((uint32_t)ed->a); break;
            case EK_SORT:  ex_t[i] = tb_mk1(S, cn.t_Sort, lv_t[ed->a]); break;
            case EK_CONST: ex_t[i] = tb_mk2(S, cn.t_Const, nm_t[ed->a],
                                            tb_list_from_slots(S, &cn, lv_t, ed->us, ed->nus)); break;
            case EK_APP:   ex_t[i] = tb_mk2(S, cn.t_App, ex_t[ed->a], ex_t[ed->b]); break;
            case EK_LAM:   ex_t[i] = tb_mk2(S, cn.t_Lam, ex_t[ed->a], tb_mk_lam(S, ex_t[ed->b])); break;
            case EK_PI:    ex_t[i] = tb_mk2(S, cn.t_Pi, ex_t[ed->a], tb_mk_lam(S, ex_t[ed->b])); break;
            case EK_LET:   ex_t[i] = tb_mk3(S, cn.t_Let, ex_t[ed->a], ex_t[ed->b],
                                            tb_mk_lam(S, ex_t[ed->c])); break;
            case EK_NAT:   ex_t[i] = tb_mk1(S, cn.t_NatLit, tb_encode_decimal(S, ed->str, ed->slen)); break;
            case EK_STR:   ex_t[i] = tb_mk1(S, cn.t_StrLit, tb_encode_utf8_chars(S, &cn, ed->str, ed->slen)); break;
            case EK_PROJ:  ex_t[i] = tb_mk3(S, cn.t_Proj, nm_t[ed->a], tb_encode_u64(S, ed->b), ex_t[ed->c]); break;
        }
    }

    uint64_t ind_tok = 1u;
    S->work_limit = cfg->work_budget ? (uint64_t)cfg->work_budget : 0u;
    for (size_t i = 0; i < ps->ndecls; i++) {
        const DeclRec *d = &ps->decls[i];
        bool ok = false;
        S->work_used = 0u;
        S->exhausted = false;
        switch (d->kind) {
            case DK_AXIOM: {
                TbTerm ty = ex_t[d->ty];
                if (!tb_expr_is_closed(S, ty)) { ok = false; snprintf(res.msg, sizeof res.msg, "open axiom type"); break; }
                TbTerm lps = tb_list_from_slots(S, &cn, nm_t, d->lps, d->nlps);
                ok = lp_act_cmd_axiom(&ctx, nm_t[d->nm], lps, ty, d->is_unsafe ? cn.sym_tt : cn.sym_ff);
                break;
            }
            case DK_DEF: {
                TbTerm ty = ex_t[d->ty], val = ex_t[d->val];
                if (!tb_expr_is_closed(S, ty) || !tb_expr_is_closed(S, val)) {
                    ok = false; snprintf(res.msg, sizeof res.msg, "open def term"); break;
                }
                TbTerm lps = tb_list_from_slots(S, &cn, nm_t, d->lps, d->nlps);
                TbTerm h = d->hkind == HK_OPAQUE ? cn.sym_h_opaque
                         : d->hkind == HK_ABBREV ? cn.sym_h_abbrev
                         : tb_mk1(S, cn.t_h_reg, tb_encode_u64(S, d->hreg));
                TbTerm sf = d->skind == SK_SAFE ? cn.sym_s_safe
                          : d->skind == SK_PARTIAL ? cn.sym_s_partial : cn.sym_s_unsafe;
                ok = lp_act_cmd_def(&ctx, nm_t[d->nm], lps, ty, val, h, sf);
                break;
            }
            case DK_THM: {
                TbTerm ty = ex_t[d->ty], val = ex_t[d->val];
                if (!tb_expr_is_closed(S, ty) || !tb_expr_is_closed(S, val)) {
                    ok = false; snprintf(res.msg, sizeof res.msg, "open thm term"); break;
                }
                TbTerm lps = tb_list_from_slots(S, &cn, nm_t, d->lps, d->nlps);
                ok = lp_act_cmd_thm(&ctx, nm_t[d->nm], lps, ty, val);
                break;
            }
            case DK_OPAQUE: {
                TbTerm ty = ex_t[d->ty], val = ex_t[d->val];
                if (!tb_expr_is_closed(S, ty) || !tb_expr_is_closed(S, val)) {
                    ok = false; snprintf(res.msg, sizeof res.msg, "open opaque term"); break;
                }
                TbTerm lps = tb_list_from_slots(S, &cn, nm_t, d->lps, d->nlps);
                ok = lp_act_cmd_opaque(&ctx, nm_t[d->nm], lps, ty, val, d->is_unsafe ? cn.sym_tt : cn.sym_ff);
                break;
            }
            case DK_QUOT: {
                TbTerm ty = ex_t[d->ty];
                if (!tb_expr_is_closed(S, ty)) { ok = false; snprintf(res.msg, sizeof res.msg, "open quot type"); break; }
                TbTerm lps = tb_list_from_slots(S, &cn, nm_t, d->lps, d->nlps);
                TbTerm qk = d->qkind == QK_TYPE ? cn.sym_qk_type
                          : d->qkind == QK_CTOR ? cn.sym_qk_ctor
                          : d->qkind == QK_LIFT ? cn.sym_qk_lift : cn.sym_qk_ind;
                ok = lp_act_cmd_quot(&ctx, nm_t[d->nm], lps, ty, qk);
                break;
            }
            case DK_IND: {
                bool closed_ok = true;
                TbTerm *ta = (TbTerm *)xmalloc(d->ntypes * sizeof *ta);
                TbTerm *ca = d->nctors ? (TbTerm *)xmalloc(d->nctors * sizeof *ca) : NULL;
                TbTerm *ra = d->nrecs  ? (TbTerm *)xmalloc(d->nrecs  * sizeof *ra) : NULL;
                for (size_t j = 0; j < d->ntypes; j++) {
                    const IndTypeRec *t = &d->types[j];
                    if (!tb_expr_is_closed(S, ex_t[t->ty])) closed_ok = false;
                    TbTerm hdr = tb_mk3(S, cn.t_ihdr, nm_t[t->nm],
                                        tb_list_from_slots(S, &cn, nm_t, t->lps, t->nlps), ex_t[t->ty]);
                    TbTerm cnt = tb_mk3(S, cn.t_ind_counts, tb_encode_u64(S, t->np),
                                        tb_encode_u64(S, t->ni), tb_encode_u64(S, t->nn));
                    TbTerm flg = tb_mk3(S, cn.t_ind_flags, t->is_rec ? cn.sym_tt : cn.sym_ff,
                                        t->is_refl ? cn.sym_tt : cn.sym_ff,
                                        t->is_unsafe ? cn.sym_tt : cn.sym_ff);
                    TbTerm met = tb_mk3(S, cn.t_imeta,
                                        tb_list_from_slots(S, &cn, nm_t, t->all, t->nall),
                                        tb_list_from_slots(S, &cn, nm_t, t->ctors, t->nctors), flg);
                    ta[j] = tb_mk3(S, cn.t_ind_entry, hdr, cnt, met);
                }
                for (size_t j = 0; j < d->nctors; j++) {
                    const IndCtorRec *c = &d->ctors[j];
                    if (!tb_expr_is_closed(S, ex_t[c->ty])) closed_ok = false;
                    TbTerm hdr = tb_mk3(S, cn.t_ihdr, nm_t[c->nm],
                                        tb_list_from_slots(S, &cn, nm_t, c->lps, c->nlps), ex_t[c->ty]);
                    TbTerm ci = tb_mk3(S, cn.t_cinfo, tb_encode_u64(S, c->cidx),
                                       tb_mk2(S, cn.t_pair, tb_encode_u64(S, c->np), tb_encode_u64(S, c->nf)),
                                       c->is_unsafe ? cn.sym_tt : cn.sym_ff);
                    ca[j] = tb_mk3(S, cn.t_ctor_entry, hdr, nm_t[c->ind], ci);
                }
                for (size_t j = 0; j < d->nrecs; j++) {
                    const IndRecRec *r = &d->recs[j];
                    if (!tb_expr_is_closed(S, ex_t[r->ty])) closed_ok = false;
                    TbTerm *rra = r->nrules ? (TbTerm *)xmalloc(r->nrules * sizeof *rra) : NULL;
                    for (size_t k = 0; k < r->nrules; k++) {
                        if (!tb_expr_is_closed(S, ex_t[r->rules[k].rhs])) closed_ok = false;
                        rra[k] = tb_mk3(S, cn.t_rec_rule, nm_t[r->rules[k].ctor],
                                        tb_encode_u64(S, r->rules[k].nfields), ex_t[r->rules[k].rhs]);
                    }
                    TbTerm rrl = tb_list_from_terms(S, &cn, rra, r->nrules);
                    free(rra);
                    TbTerm hdr = tb_mk3(S, cn.t_ihdr, nm_t[r->nm],
                                        tb_list_from_slots(S, &cn, nm_t, r->lps, r->nlps), ex_t[r->ty]);
                    TbTerm shp = tb_mk3(S, cn.t_rshape,
                                        tb_list_from_slots(S, &cn, nm_t, r->all, r->nall),
                                        tb_mk2(S, cn.t_pair, tb_encode_u64(S, r->np), tb_encode_u64(S, r->ni)),
                                        tb_mk2(S, cn.t_pair, tb_encode_u64(S, r->nmot), tb_encode_u64(S, r->nmin)));
                    TbTerm bod = tb_mk3(S, cn.t_rbody, rrl, r->k ? cn.sym_tt : cn.sym_ff,
                                        r->is_unsafe ? cn.sym_tt : cn.sym_ff);
                    ra[j] = tb_mk3(S, cn.t_rec_entry, hdr, shp, bod);
                }
                if (closed_ok) {
                    TbTerm tl = tb_list_from_terms(S, &cn, ta, d->ntypes);
                    TbTerm cl = tb_list_from_terms(S, &cn, ca, d->nctors);
                    TbTerm rl = tb_list_from_terms(S, &cn, ra, d->nrecs);
                    uint64_t tok = ind_tok++;
                    ok = lp_act_cmd_begin_ind(&ctx, tb_encode_u64(S, tok), tl, cl, rl);
                    if (ok && !hs.declined) {
                        for (size_t j = 0; j < d->ntypes && ok; j++) {
                            uint64_t nxt = ind_tok++;
                            ok = lp_act_cmd_step_ind_type(&ctx, tb_encode_u64(S, tok), tb_encode_u64(S, nxt));
                            tok = nxt;
                        }
                        for (size_t j = 0; j < d->nctors && ok; j++) {
                            uint64_t nxt = ind_tok++;
                            ok = lp_act_cmd_step_ind_ctor(&ctx, tb_encode_u64(S, tok), tb_encode_u64(S, nxt));
                            tok = nxt;
                        }
                        while (ok) {
                            uint64_t nxt = ind_tok++;
                            if (lp_act_cmd_step_ind_rec(&ctx, tb_encode_u64(S, tok), tb_encode_u64(S, nxt))) {
                                tok = nxt;
                            } else {
                                break;
                            }
                        }
                        if (ok) ok = lp_act_cmd_end_ind(&ctx, tb_encode_u64(S, tok));
                    }
                } else {
                    snprintf(res.msg, sizeof res.msg, "open inductive expression");
                }
                free(ta); free(ca); free(ra);
                break;
            }
        }
        if (hs.declined) {
            res.rc = 2;
            snprintf(res.msg, sizeof res.msg, "declined at decl %zu (%s): %s",
                     i, d->lead_fmt ? d->lead_fmt : "?", hs.why);
            break;
        }
        if (S->exhausted) {
            res.rc = 2;
            snprintf(res.msg, sizeof res.msg, "work budget exhausted at decl %zu (%s)",
                     i, d->lead_fmt ? d->lead_fmt : "?");
            break;
        }
        if (!ok) {
            res.rc = 1;
            if (res.msg[0] == '\0')
                snprintf(res.msg, sizeof res.msg, "rejected at decl %zu (%s)",
                         i, d->lead_fmt ? d->lead_fmt : "?");
            break;
        }
        ctx.S.store_epoch++;
        res.decls_ok++;
    }

    if (check_ms_out) *check_ms_out = now_ms() - t0;
    res.nat_guard_hits = hs.nat_guard_hits;
    res.nat_calls = hs.nat_calls;

    if (res.rc == 0 && !stream_has_root(ps, cfg->root)) {
        res.rc = 3;
        snprintf(res.msg, sizeof res.msg, "root '%s' not found", cfg->root);
    }

    free(nm_t); free(lv_t); free(ex_t);
    lp_free(&ctx);
    return res;
}

/* ---- Reference call-engine execution (--mode ref | both) ---- */

#ifndef LEANP_COMPILED_ONLY

static tr_term tr_encode_u64(tr_ctx *ctx, uint64_t v) {
    if (v <= (uint64_t)INT64_MAX) return tr_code(ctx, (int64_t)v);
    char buf[32];
    int n = snprintf(buf, sizeof buf, "%" PRIu64, v);
    return tr_number(ctx, buf, (size_t)n);
}

static tr_term tr_encode_decimal(tr_ctx *ctx, const char *s, size_t len) {
    if (!jv_is_nonneg_int_str(s, len)) return TR_NONE;
    return tr_number(ctx, s, len);
}

static tr_verdict ref_decline_provider(const tr_state *st, tr_term input, tr_term *out, tr_term *receipt,
                                       size_t *work, const tr_firing_ext *authority, void *data) {
    (void)out; (void)receipt; (void)work; (void)authority;
    HostState *hs = (HostState *)data;
    tr_ctx *ctx = tr_state_ctx(st);
    const char *why = "declined";
    if (tr_term_arity(ctx, input) == 1u) {
        tr_term w = tr_term_arg(ctx, input, 0u);
        if (tr_term_kind(ctx, w) == TR_APP && tr_term_arity(ctx, w) == 0u)
            why = tr_symbol_name(ctx, tr_term_symbol(ctx, w));
    }
    host_set_decline(hs, why, false);
    return TR_BUDGET_EXHAUSTED;
}

static void fill_ref_providers(tc_call_provider provs[16], uint64_t *max_bytes_slot, HostState *hs) {
    if (tc_nat_nproviders != 15u) abort();
    void *nat_data = (*max_bytes_slot == TC_NAT_MAX_SIZE_DEFAULT) ? NULL : (void *)max_bytes_slot;
    for (size_t i = 0; i < 15u; i++) {
        provs[i] = tc_nat_providers[i];
        provs[i].data = nat_data;
    }
    provs[15] = (tc_call_provider){"decline", ref_decline_provider, hs};
}

static tr_term tr_mk1(tr_ctx *c, const char *s, tr_term a) {
    return tr_app(c, tr_symbol(c, s, 1u), &a);
}
static tr_term tr_mk2(tr_ctx *c, const char *s, tr_term a, tr_term b) {
    tr_term xs[2] = {a, b};
    return tr_app(c, tr_symbol(c, s, 2u), xs);
}
static tr_term tr_mk3(tr_ctx *c, const char *s, tr_term a, tr_term b, tr_term d) {
    tr_term xs[3] = {a, b, d};
    return tr_app(c, tr_symbol(c, s, 3u), xs);
}

static tr_term tr_list_slots(tr_ctx *c, const tr_term *tbl, const uint64_t *slots, size_t n) {
    tr_term acc = tr_const(c, "nil");
    uint32_t scons = tr_symbol(c, "cons", 2u);
    for (size_t i = n; i-- > 0; ) {
        tr_term xs[2] = {tbl[slots[i]], acc};
        acc = tr_app(c, scons, xs);
    }
    return acc;
}

static tr_term tr_list_terms(tr_ctx *c, const tr_term *arr, size_t n) {
    tr_term acc = tr_const(c, "nil");
    uint32_t scons = tr_symbol(c, "cons", 2u);
    for (size_t i = n; i-- > 0; ) {
        tr_term xs[2] = {arr[i], acc};
        acc = tr_app(c, scons, xs);
    }
    return acc;
}

static tr_term tr_utf8_chars(tr_ctx *c, const char *s, size_t len) {
    size_t pos = 0, n = 0;
    uint32_t *cps = (uint32_t *)xmalloc((len + 1u) * sizeof *cps);
    while (pos < len) {
        uint32_t cp = 0;
        (void)decode_utf8_one((const unsigned char *)s, len, &pos, &cp);
        cps[n++] = cp;
    }
    tr_term acc = tr_const(c, "nil");
    uint32_t scons = tr_symbol(c, "cons", 2u);
    for (size_t i = n; i-- > 0; ) {
        tr_term xs[2] = {tr_code(c, (int64_t)cps[i]), acc};
        acc = tr_app(c, scons, xs);
    }
    free(cps);
    return acc;
}

static bool tr_is_closed(const tr_ctx *c, tr_term t) {
    uint32_t names = 0;
    return tr_term_closed_scope(c, t, &names) && names == 0u;
}

static tr_verdict ref_admit(tr_state *st, const tc_call_rule *rules, size_t nrules,
                            const char *cmd, const tr_term *args, uint32_t nargs,
                            size_t budget, const tc_call_provider *provs, size_t nprovs,
                            uint64_t *comp_out) {
    tr_ctx *c = tr_state_ctx(st);
    int j = lp_reference_judgment(cmd);
    if (j < 0) return TR_REFUSED;
    tr_term inp = tr_app(c, tr_symbol(c, "arguments", nargs), args);
    tc_call_report rep = tc_run_admission_with(st, rules, nrules, (uint32_t)j, inp,
                                               budget, NULL, provs, nprovs);
    tr_verdict v = rep.verdict;
    (void)comp_out; /* nat_calls is incremented directly inside ref provider callbacks */
    if (v == TR_ADMITTED && rep.nanswers == 0u) v = TR_REFUSED;
    tc_call_report_free(&rep);
    return v;
}

static RunRes run_ref_stream(const ParsedStream *ps, const RunCfg *cfg, double *check_ms_out) {
    RunRes res = {0};
    HostState hs = {0};
    uint64_t max_bytes = cfg->max_bytes;
    hs.max_bytes = max_bytes;

    tc_call_provider provs[16];
    fill_ref_providers(provs, &max_bytes, &hs);

    tr_ctx *c = tr_ctx_new();
    tr_state *st = tr_state_new(c);
    size_t nrules = 0;
    tc_call_rule *rules = lp_reference(c, &nrules);

    double t0 = now_ms();
    tr_term tt = tr_const(c, "tt"), ff = tr_const(c, "ff");
    tr_term pol_args[3] = {cfg->allow_unsafe ? tt : ff,
                           cfg->allow_partial ? tt : ff,
                           cfg->standard_profile ? tt : ff};
    if (ref_admit(st, rules, nrules, "cmd-init-policy", pol_args, 3u, cfg->work_budget, provs, 16u, &hs.nat_calls) != TR_ADMITTED) {
        res.rc = 3; snprintf(res.msg, sizeof res.msg, "ref init-policy failed");
        lp_reference_free(rules, nrules); tr_state_free(st); tr_ctx_free(c); return res;
    }
    if (cfg->standard_profile) {
        tr_term a0 = tr_mk2(c, "nm-str", tr_const(c, "nm-anon"), tr_string(c, "propext", 7u));
        tr_term a1 = tr_mk2(c, "nm-str", tr_mk2(c, "nm-str", tr_const(c, "nm-anon"),
                            tr_string(c, "Classical", 9u)), tr_string(c, "choice", 6u));
        tr_term a2 = tr_mk2(c, "nm-str", tr_mk2(c, "nm-str", tr_const(c, "nm-anon"),
                            tr_string(c, "Quot", 4u)), tr_string(c, "sound", 5u));
        (void)ref_admit(st, rules, nrules, "cmd-allow-axiom", &a0, 1u, cfg->work_budget, provs, 16u, &hs.nat_calls);
        (void)ref_admit(st, rules, nrules, "cmd-allow-axiom", &a1, 1u, cfg->work_budget, provs, 16u, &hs.nat_calls);
        (void)ref_admit(st, rules, nrules, "cmd-allow-axiom", &a2, 1u, cfg->work_budget, provs, 16u, &hs.nat_calls);
    }

    tr_term *nm_t = (tr_term *)xmalloc(ps->nnames * sizeof *nm_t);
    nm_t[0] = tr_const(c, "nm-anon");
    for (size_t i = 1; i < ps->nnames; i++) {
        const NameDef *nd = &ps->names[i];
        nm_t[i] = nd->is_str
            ? tr_mk2(c, "nm-str", nm_t[nd->pre], tr_string(c, nd->str, nd->slen))
            : tr_mk2(c, "nm-num", nm_t[nd->pre], tr_encode_decimal(c, nd->str, nd->slen));
    }
    tr_term *lv_t = (tr_term *)xmalloc(ps->nlvls * sizeof *lv_t);
    lv_t[0] = tr_const(c, "l-zero");
    for (size_t i = 1; i < ps->nlvls; i++) {
        const LvlDef *ld = &ps->lvls[i];
        switch (ld->kind) {
            case LK_SUCC:  lv_t[i] = tr_mk1(c, "l-succ", lv_t[ld->a]); break;
            case LK_MAX:   lv_t[i] = tr_mk2(c, "l-max", lv_t[ld->a], lv_t[ld->b]); break;
            case LK_IMAX:  lv_t[i] = tr_mk2(c, "l-imax", lv_t[ld->a], lv_t[ld->b]); break;
            case LK_PARAM: lv_t[i] = tr_mk1(c, "l-param", nm_t[ld->a]); break;
        }
    }
    tr_term *ex_t = ps->nexprs ? (tr_term *)xmalloc(ps->nexprs * sizeof *ex_t) : NULL;
    for (size_t i = 0; i < ps->nexprs; i++) {
        const ExprDef *ed = &ps->exprs[i];
        switch (ed->kind) {
            case EK_BVAR:  ex_t[i] = tr_bvar(c, ed->a); break;
            case EK_SORT:  ex_t[i] = tr_mk1(c, "Sort", lv_t[ed->a]); break;
            case EK_CONST: ex_t[i] = tr_mk2(c, "Const", nm_t[ed->a], tr_list_slots(c, lv_t, ed->us, ed->nus)); break;
            case EK_APP:   ex_t[i] = tr_mk2(c, "App", ex_t[ed->a], ex_t[ed->b]); break;
            case EK_LAM:   ex_t[i] = tr_mk2(c, "Lam", ex_t[ed->a], tr_lam(c, ex_t[ed->b])); break;
            case EK_PI:    ex_t[i] = tr_mk2(c, "Pi", ex_t[ed->a], tr_lam(c, ex_t[ed->b])); break;
            case EK_LET:   ex_t[i] = tr_mk3(c, "Let", ex_t[ed->a], ex_t[ed->b], tr_lam(c, ex_t[ed->c])); break;
            case EK_NAT:   ex_t[i] = tr_mk1(c, "NatLit", tr_encode_decimal(c, ed->str, ed->slen)); break;
            case EK_STR:   ex_t[i] = tr_mk1(c, "StrLit", tr_utf8_chars(c, ed->str, ed->slen)); break;
            case EK_PROJ:  ex_t[i] = tr_mk3(c, "Proj", nm_t[ed->a], tr_encode_u64(c, ed->b), ex_t[ed->c]); break;
        }
    }

    uint64_t ind_tok = 1u;
    for (size_t i = 0; i < ps->ndecls; i++) {
        const DeclRec *d = &ps->decls[i];
        tr_verdict vd = TR_REFUSED;
        switch (d->kind) {
            case DK_AXIOM: {
                if (!tr_is_closed(c, ex_t[d->ty])) break;
                tr_term a[4] = {nm_t[d->nm], tr_list_slots(c, nm_t, d->lps, d->nlps),
                                ex_t[d->ty], d->is_unsafe ? tt : ff};
                vd = ref_admit(st, rules, nrules, "cmd-axiom", a, 4u, cfg->work_budget, provs, 16u, &hs.nat_calls);
                break;
            }
            case DK_DEF: {
                if (!tr_is_closed(c, ex_t[d->ty]) || !tr_is_closed(c, ex_t[d->val])) break;
                tr_term h = d->hkind == HK_OPAQUE ? tr_const(c, "h-opaque")
                          : d->hkind == HK_ABBREV ? tr_const(c, "h-abbrev")
                          : tr_mk1(c, "h-reg", tr_encode_u64(c, d->hreg));
                tr_term sf = tr_const(c, d->skind == SK_SAFE ? "s-safe"
                                       : d->skind == SK_PARTIAL ? "s-partial" : "s-unsafe");
                tr_term a[6] = {nm_t[d->nm], tr_list_slots(c, nm_t, d->lps, d->nlps),
                                ex_t[d->ty], ex_t[d->val], h, sf};
                vd = ref_admit(st, rules, nrules, "cmd-def", a, 6u, cfg->work_budget, provs, 16u, &hs.nat_calls);
                break;
            }
            case DK_THM: {
                if (!tr_is_closed(c, ex_t[d->ty]) || !tr_is_closed(c, ex_t[d->val])) break;
                tr_term a[4] = {nm_t[d->nm], tr_list_slots(c, nm_t, d->lps, d->nlps),
                                ex_t[d->ty], ex_t[d->val]};
                vd = ref_admit(st, rules, nrules, "cmd-thm", a, 4u, cfg->work_budget, provs, 16u, &hs.nat_calls);
                break;
            }
            case DK_OPAQUE: {
                if (!tr_is_closed(c, ex_t[d->ty]) || !tr_is_closed(c, ex_t[d->val])) break;
                tr_term a[5] = {nm_t[d->nm], tr_list_slots(c, nm_t, d->lps, d->nlps),
                                ex_t[d->ty], ex_t[d->val], d->is_unsafe ? tt : ff};
                vd = ref_admit(st, rules, nrules, "cmd-opaque", a, 5u, cfg->work_budget, provs, 16u, &hs.nat_calls);
                break;
            }
            case DK_QUOT: {
                if (!tr_is_closed(c, ex_t[d->ty])) break;
                const char *qn = d->qkind == QK_TYPE ? "qk-type" : d->qkind == QK_CTOR ? "qk-ctor"
                               : d->qkind == QK_LIFT ? "qk-lift" : "qk-ind";
                tr_term a[4] = {nm_t[d->nm], tr_list_slots(c, nm_t, d->lps, d->nlps),
                                ex_t[d->ty], tr_const(c, qn)};
                vd = ref_admit(st, rules, nrules, "cmd-quot", a, 4u, cfg->work_budget, provs, 16u, &hs.nat_calls);
                break;
            }
            case DK_IND: {
                bool cok = true;
                tr_term *ta = (tr_term *)xmalloc(d->ntypes * sizeof *ta);
                tr_term *ca = d->nctors ? (tr_term *)xmalloc(d->nctors * sizeof *ca) : NULL;
                tr_term *ra = d->nrecs  ? (tr_term *)xmalloc(d->nrecs  * sizeof *ra) : NULL;
                for (size_t j = 0; j < d->ntypes; j++) {
                    const IndTypeRec *t = &d->types[j];
                    if (!tr_is_closed(c, ex_t[t->ty])) cok = false;
                    ta[j] = tr_mk3(c, "ind-entry",
                        tr_mk3(c, "ihdr", nm_t[t->nm], tr_list_slots(c, nm_t, t->lps, t->nlps), ex_t[t->ty]),
                        tr_mk3(c, "ind-counts", tr_encode_u64(c, t->np), tr_encode_u64(c, t->ni), tr_encode_u64(c, t->nn)),
                        tr_mk3(c, "imeta", tr_list_slots(c, nm_t, t->all, t->nall),
                               tr_list_slots(c, nm_t, t->ctors, t->nctors),
                               tr_mk3(c, "ind-flags", t->is_rec ? tt : ff, t->is_refl ? tt : ff, t->is_unsafe ? tt : ff)));
                }
                for (size_t j = 0; j < d->nctors; j++) {
                    const IndCtorRec *ct = &d->ctors[j];
                    if (!tr_is_closed(c, ex_t[ct->ty])) cok = false;
                    ca[j] = tr_mk3(c, "ctor-entry",
                        tr_mk3(c, "ihdr", nm_t[ct->nm], tr_list_slots(c, nm_t, ct->lps, ct->nlps), ex_t[ct->ty]),
                        nm_t[ct->ind],
                        tr_mk3(c, "cinfo", tr_encode_u64(c, ct->cidx),
                               tr_mk2(c, "pair", tr_encode_u64(c, ct->np), tr_encode_u64(c, ct->nf)),
                               ct->is_unsafe ? tt : ff));
                }
                for (size_t j = 0; j < d->nrecs; j++) {
                    const IndRecRec *r = &d->recs[j];
                    if (!tr_is_closed(c, ex_t[r->ty])) cok = false;
                    tr_term *rra = r->nrules ? (tr_term *)xmalloc(r->nrules * sizeof *rra) : NULL;
                    for (size_t k = 0; k < r->nrules; k++) {
                        if (!tr_is_closed(c, ex_t[r->rules[k].rhs])) cok = false;
                        rra[k] = tr_mk3(c, "rec-rule", nm_t[r->rules[k].ctor],
                                        tr_encode_u64(c, r->rules[k].nfields), ex_t[r->rules[k].rhs]);
                    }
                    tr_term rrl = tr_list_terms(c, rra, r->nrules);
                    free(rra);
                    ra[j] = tr_mk3(c, "rec-entry",
                        tr_mk3(c, "ihdr", nm_t[r->nm], tr_list_slots(c, nm_t, r->lps, r->nlps), ex_t[r->ty]),
                        tr_mk3(c, "rshape", tr_list_slots(c, nm_t, r->all, r->nall),
                               tr_mk2(c, "pair", tr_encode_u64(c, r->np), tr_encode_u64(c, r->ni)),
                               tr_mk2(c, "pair", tr_encode_u64(c, r->nmot), tr_encode_u64(c, r->nmin))),
                        tr_mk3(c, "rbody", rrl, r->k ? tt : ff, r->is_unsafe ? tt : ff));
                }
                if (cok) {
                    uint64_t tok = ind_tok++;
                    tr_term ba[4] = {tr_encode_u64(c, tok), tr_list_terms(c, ta, d->ntypes),
                                     tr_list_terms(c, ca, d->nctors), tr_list_terms(c, ra, d->nrecs)};
                    vd = ref_admit(st, rules, nrules, "cmd-begin-ind", ba, 4u, cfg->work_budget, provs, 16u, &hs.nat_calls);
                    for (size_t j = 0; j < d->ntypes && vd == TR_ADMITTED; j++) {
                        uint64_t nxt = ind_tok++;
                        tr_term sa[2] = {tr_encode_u64(c, tok), tr_encode_u64(c, nxt)};
                        vd = ref_admit(st, rules, nrules, "cmd-step-ind-type", sa, 2u, cfg->work_budget, provs, 16u, &hs.nat_calls);
                        tok = nxt;
                    }
                    for (size_t j = 0; j < d->nctors && vd == TR_ADMITTED; j++) {
                        uint64_t nxt = ind_tok++;
                        tr_term sa[2] = {tr_encode_u64(c, tok), tr_encode_u64(c, nxt)};
                        vd = ref_admit(st, rules, nrules, "cmd-step-ind-ctor", sa, 2u, cfg->work_budget, provs, 16u, &hs.nat_calls);
                        tok = nxt;
                    }
                    while (vd == TR_ADMITTED) {
                        uint64_t nxt = ind_tok++;
                        tr_term sa[2] = {tr_encode_u64(c, tok), tr_encode_u64(c, nxt)};
                        tr_verdict rv = ref_admit(st, rules, nrules, "cmd-step-ind-rec", sa, 2u, cfg->work_budget, provs, 16u, &hs.nat_calls);
                        if (rv == TR_ADMITTED) tok = nxt;
                        else break;
                    }
                    if (vd == TR_ADMITTED) {
                        tr_term ea = tr_encode_u64(c, tok);
                        vd = ref_admit(st, rules, nrules, "cmd-end-ind", &ea, 1u, cfg->work_budget, provs, 16u, &hs.nat_calls);
                    }
                }
                free(ta); free(ca); free(ra);
                break;
            }
        }
        if (hs.declined || vd == TR_BUDGET_EXHAUSTED || vd == TR_NO_VERDICT) {
            res.rc = 2;
            snprintf(res.msg, sizeof res.msg, "ref declined at decl %zu (%s): %s",
                     i, d->lead_fmt ? d->lead_fmt : "?", hs.declined ? hs.why : "budget");
            break;
        }
        if (vd != TR_ADMITTED) {
            res.rc = 1;
            snprintf(res.msg, sizeof res.msg, "ref rejected at decl %zu (%s)",
                     i, d->lead_fmt ? d->lead_fmt : "?");
            break;
        }
        res.decls_ok++;
    }
    if (check_ms_out) *check_ms_out = now_ms() - t0;
    res.nat_guard_hits = hs.nat_guard_hits;
    res.nat_calls = hs.nat_calls;
    if (res.rc == 0 && !stream_has_root(ps, cfg->root)) {
        res.rc = 3; snprintf(res.msg, sizeof res.msg, "root '%s' not found", cfg->root);
    }
    free(nm_t); free(lv_t); free(ex_t);
    lp_reference_free(rules, nrules);
    tr_state_free(st);
    tr_ctx_free(c);
    return res;
}
#endif

/* ---- Built-in positive & negative soundness unit controls ---- */

#ifndef LEANP_COMPILED_ONLY
static tr_term tr_mk_name2(tr_ctx *c, const char *a, const char *b) {
    tr_term n = tr_mk2(c, "nm-str", tr_const(c, "nm-anon"), tr_string(c, a, strlen(a)));
    if (b) n = tr_mk2(c, "nm-str", n, tr_string(c, b, strlen(b)));
    return n;
}

static tr_verdict ref_call_whnf(const tr_state *st, const tc_call_rule *rules, size_t nrules,
                                tr_term e, const tc_call_provider *provs, size_t nprovs,
                                tr_term *out) {
    tr_ctx *c = tr_state_ctx(st);
    int j = lp_reference_judgment("whnf");
    if (j < 0) return TR_REFUSED;
    tr_term inp = tr_app(c, tr_symbol(c, "arguments", 1u), &e);
    tc_call_report rep = tc_run_calls_with(st, rules, nrules, (uint32_t)j, inp,
                                           NULL, 0u, 20000u, provs, nprovs);
    tr_verdict v = rep.verdict;
    if (v == TR_ADMITTED && rep.nanswers == 0u) v = TR_REFUSED;
    if (out && v == TR_ADMITTED) {
        tr_term ans = rep.evidence[rep.answers[0] - 1u].output;
        *out = tr_term_arity(c, ans) == 1u ? tr_term_arg(c, ans, 0u) : TR_NONE;
    }
    tc_call_report_free(&rep);
    return v;
}

static tr_verdict ref_call_defeq(const tr_state *st, const tc_call_rule *rules, size_t nrules,
                                 tr_term a, tr_term b, const tc_call_provider *provs, size_t nprovs) {
    tr_ctx *c = tr_state_ctx(st);
    int j = lp_reference_judgment("defeq");
    if (j < 0) return TR_REFUSED;
    tr_term args[2] = {a, b};
    tr_term inp = tr_app(c, tr_symbol(c, "arguments", 2u), args);
    tc_call_report rep = tc_run_calls_with(st, rules, nrules, (uint32_t)j, inp,
                                           NULL, 0u, 20000u, provs, nprovs);
    tr_verdict v = rep.verdict;
    if (v == TR_ADMITTED && rep.nanswers == 0u) v = TR_REFUSED;
    tc_call_report_free(&rep);
    return v;
}
#endif

static int run_unit_controls(bool test_ref) {
#ifdef LEANP_COMPILED_ONLY
    (void)test_ref;
#endif
    int pass = 0, fail = 0;
#define CHK(name, cond) do { \
    if (cond) { pass++; } \
    else { fprintf(stderr, "FAIL unit control: %s\n", (name)); fail++; } \
} while (0)

    lp_Ctx ctx;
    lp_init(&ctx, 1u << 12);
    CNames cn;
    cnames_init(&ctx, &cn);
    HostState hs;
    wire_compiled_host(&ctx, &hs, &cn, LP_NAT_MAX_SIZE_DEFAULT);
    TbStore *S = &ctx.S;

    CHK("allow-before-init-rej", !lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "propext", NULL)));
    {
        TbTerm p0 = tb_mk1(S, cn.t_Sort, cn.sym_l_zero);
        TbTerm preTy = tb_mk2(S, cn.t_Pi, p0, tb_mk_lam(S, tb_mk2(S, cn.t_Pi, TB_BVAR(0u), tb_mk_lam(S, TB_BVAR(1u)))));
        TbTerm preId = tb_mk2(S, cn.t_Lam, p0, tb_mk_lam(S, tb_mk2(S, cn.t_Lam, TB_BVAR(0u), tb_mk_lam(S, TB_BVAR(0u)))));
        CHK("thm-before-init-rej", !lp_act_cmd_thm(&ctx, tb_mk_name2(S, &cn, "earlyThm", NULL), cn.sym_nil, preTy, preId));
    }
    CHK("init-policy", lp_act_cmd_init_policy(&ctx, cn.sym_ff, cn.sym_ff, cn.sym_tt));
    CHK("init-policy-dup-rej", !lp_act_cmd_init_policy(&ctx, cn.sym_ff, cn.sym_ff, cn.sym_tt));
    CHK("allow-propext", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "propext", NULL)));
    CHK("allow-choice", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "Classical", "choice")));
    CHK("allow-qsound", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "Quot", "sound")));
    CHK("allow-MyAx", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "MyAx", NULL)));
    CHK("allow-Nat", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "Nat", NULL)));
    CHK("allow-Bool", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "Bool", NULL)));
    CHK("allow-String", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "String", NULL)));
    CHK("allow-String-ofList", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "String", "ofList")));
    CHK("allow-Char", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "Char", NULL)));
    CHK("allow-Char-ofNat", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "Char", "ofNat")));
    CHK("allow-List", lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "List", NULL)));

    /* Universe level #14613 + param-splitting controls */
    TbTerm nu = tb_mk_name2(S, &cn, "u", NULL);
    TbTerm nv = tb_mk_name2(S, &cn, "v", NULL);
    TbTerm nw = tb_mk_name2(S, &cn, "w", NULL);
    TbTerm lu = tb_mk1(S, cn.t_l_param, nu);
    TbTerm lv = tb_mk1(S, cn.t_l_param, nv);
    TbTerm lw = tb_mk1(S, cn.t_l_param, nw);
    TbTerm l0 = cn.sym_l_zero;
    TbTerm l1 = tb_mk1(S, cn.t_l_succ, l0);
    CHK("lvl-max-comm", lp_fn_ask_lvl_eq(&ctx, tb_mk2(S, cn.t_l_max, lu, lv), tb_mk2(S, cn.t_l_max, lv, lu)));
    CHK("lvl-imax-zero", lp_fn_ask_lvl_eq(&ctx, tb_mk2(S, cn.t_l_imax, lu, l0), l0));
    CHK("lvl-imax-succ", lp_fn_ask_lvl_eq(&ctx, tb_mk2(S, cn.t_l_imax, lu, tb_mk1(S, cn.t_l_succ, lv)),
                                          tb_mk2(S, cn.t_l_max, lu, tb_mk1(S, cn.t_l_succ, lv))));
    CHK("lvl-14613-imax-max", lp_fn_ask_lvl_eq(&ctx,
        tb_mk2(S, cn.t_l_imax, lu, tb_mk2(S, cn.t_l_max, lv, lw)),
        tb_mk2(S, cn.t_l_max, tb_mk2(S, cn.t_l_imax, lu, lv), tb_mk2(S, cn.t_l_imax, lu, lw))));
    CHK("lvl-14613-imax-imax", lp_fn_ask_lvl_eq(&ctx,
        tb_mk2(S, cn.t_l_imax, lu, tb_mk2(S, cn.t_l_imax, lv, lw)),
        tb_mk2(S, cn.t_l_max, tb_mk2(S, cn.t_l_imax, lu, lw), tb_mk2(S, cn.t_l_imax, lv, lw))));
    CHK("lvl-imax-leq-max", lp_fn_ask_lvl_leq(&ctx, tb_mk2(S, cn.t_l_imax, lu, lv), tb_mk2(S, cn.t_l_max, lu, lv)));
    CHK("lvl-neg-u-leq-imax", !lp_fn_ask_lvl_leq(&ctx, lu, tb_mk2(S, cn.t_l_imax, lu, lv)));
    CHK("lvl-neg-1-leq-u", !lp_fn_ask_lvl_leq(&ctx, l1, lu));
    CHK("lvl-split-succ-imax", lp_fn_ask_lvl_leq(&ctx,
        tb_mk1(S, cn.t_l_succ, lu),
        tb_mk2(S, cn.t_l_max, l1, tb_mk2(S, cn.t_l_imax, tb_mk1(S, cn.t_l_succ, lu), lu))));

    /* Standard axiom whitelist & safety gates */
    TbTerm prop = tb_mk1(S, cn.t_Sort, l0);
    TbTerm type0 = tb_mk1(S, cn.t_Sort, l1);
    CHK("ax-unlisted-rej", !lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "badAx", NULL), cn.sym_nil, prop, cn.sym_ff));
    CHK("ax-unsafe-rej", !lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "MyAx", NULL), cn.sym_nil, prop, cn.sym_tt));
    CHK("f11-forged-propext-rej", !lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "propext", NULL), cn.sym_nil, prop, cn.sym_ff));
    CHK("f11-forged-choice-rej", !lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "Classical", "choice"),
        tb_mk2(S, cn.t_cons, nu, cn.sym_nil), prop, cn.sym_ff));
    CHK("f11-forged-qsound-rej", !lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "Quot", "sound"),
        tb_mk2(S, cn.t_cons, nu, cn.sym_nil), prop, cn.sym_ff));
    CHK("ax-listed-ok", lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "MyAx", NULL), cn.sym_nil, prop, cn.sym_ff));
    CHK("allow-after-decl-rej", !lp_act_cmd_allow_axiom(&ctx, tb_mk_name2(S, &cn, "lateAx", NULL)));
    CHK("ax-dup-rej", !lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "MyAx", NULL), cn.sym_nil, prop, cn.sym_ff));
    CHK("ax-Nat-ok", lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "Nat", NULL), cn.sym_nil, type0, cn.sym_ff));
    CHK("ax-Bool-ok", lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "Bool", NULL), cn.sym_nil, type0, cn.sym_ff));

    /* All 15 native Nat.* edge cases via defeq (closed terms) */
    TbTerm eNat = tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Nat", NULL), cn.sym_nil);
    TbTerm eBool = tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Bool", NULL), cn.sym_nil);
    TbTerm eTrue = tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Bool", "true"), cn.sym_nil);
    TbTerm eFalse = tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Bool", "false"), cn.sym_nil);
    TbTerm n0 = tb_mk1(S, cn.t_NatLit, TB_INT(0u));
    TbTerm n1 = tb_mk1(S, cn.t_NatLit, TB_INT(1u));
    TbTerm n3 = tb_mk1(S, cn.t_NatLit, TB_INT(3u));
    TbTerm n7 = tb_mk1(S, cn.t_NatLit, TB_INT(7u));
    TbTerm n8 = tb_mk1(S, cn.t_NatLit, TB_INT(8u));
    TbTerm eZero = tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Nat", "zero"), cn.sym_nil);
    TbTerm eSucc = tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Nat", "succ"), cn.sym_nil);
    #define NB(op, x, y) tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Nat", (op)), cn.sym_nil), (x)), (y))
    #define DEQ(x, y) lp_fn_ask_defeq(&ctx, TB_INT(0u), (x), (y))
    #define WHNF(x)   lp_fn_ask_whnf(&ctx, TB_INT(0u), (x))
    CHK("nat-0-eq-zero", DEQ(n0, eZero));
    CHK("nat-succ-7-8", DEQ(tb_mk2(S, cn.t_App, eSucc, n7), n8));
    CHK("nat-add", DEQ(NB("add", n3, n8), tb_mk1(S, cn.t_NatLit, TB_INT(11u))));
    CHK("nat-sub-trunc", DEQ(NB("sub", n3, n8), n0));
    CHK("nat-mul", DEQ(NB("mul", n3, n8), tb_mk1(S, cn.t_NatLit, TB_INT(24u))));
    CHK("nat-pow-0-0", DEQ(NB("pow", n0, n0), n1));
    CHK("nat-gcd-0-0", DEQ(NB("gcd", n0, n0), n0));
    CHK("nat-div-0", DEQ(NB("div", n7, n0), n0));
    CHK("nat-mod-0", DEQ(NB("mod", n7, n0), n7));
    CHK("nat-land", DEQ(NB("land", n7, n3), n3));
    CHK("nat-lor", DEQ(NB("lor", n8, n3), tb_mk1(S, cn.t_NatLit, TB_INT(11u))));
    CHK("nat-xor", DEQ(NB("xor", n7, n3), tb_mk1(S, cn.t_NatLit, TB_INT(4u))));
    CHK("nat-beq-t", DEQ(NB("beq", n7, n7), eTrue));
    CHK("nat-beq-f", DEQ(NB("beq", n7, n8), eFalse));
    CHK("nat-ble-t", DEQ(NB("ble", n3, n8), eTrue));
    CHK("nat-ble-f", DEQ(NB("ble", n8, n3), eFalse));
    CHK("nat-neq-7-8", !DEQ(n7, n8));

    /* Bignum >64-bit arithmetic & shift edge cases */
    TbTerm big100 = tb_mk1(S, cn.t_NatLit, tb_encode_decimal(S, "1267650600228229401496703205376", 31u));
    TbTerm big200 = tb_mk1(S, cn.t_NatLit, tb_encode_decimal(S, "1606938044258990275541962092341162602522202993782792835301376", 61u));
    TbTerm two64  = tb_mk1(S, cn.t_NatLit, tb_encode_decimal(S, "18446744073709551616", 20u));
    TbTerm two64m1 = tb_mk1(S, cn.t_NatLit, tb_encode_decimal(S, "18446744073709551615", 20u));
    TbTerm two64m2 = tb_mk1(S, cn.t_NatLit, tb_encode_decimal(S, "18446744073709551614", 20u));
    TbTerm two128 = tb_mk1(S, cn.t_NatLit, tb_encode_decimal(S, "340282366920938463463374607431768211456", 39u));
    TbTerm n2 = tb_mk1(S, cn.t_NatLit, TB_INT(2u));
    TbTerm u32 = tb_mk1(S, cn.t_NatLit, tb_encode_u64(S, UINT64_C(1) << 32));
    CHK("nat-bignum-mul", DEQ(NB("mul", big100, big100), big200));
    CHK("nat-shl-0-huge", DEQ(NB("shiftLeft", n0, big100), n0));
    CHK("nat-shl-0-2p32", DEQ(NB("shiftLeft", n0, u32), n0));
    CHK("nat-shr-huge", DEQ(NB("shiftRight", big200, big100), n0));
    CHK("nat-shl-1-100", DEQ(NB("shiftLeft", n1, tb_mk1(S, cn.t_NatLit, TB_INT(100u))), big100));

    /* lean4#14849 Nat.* limit refusals (direct premise refusal, not host decline) */
    uint64_t gh0 = hs.nat_guard_hits;
    CHK("ref-pow-0-2p32", WHNF(NB("pow", n0, u32)) == TB_NONE && !hs.declined && hs.nat_guard_hits == gh0 + 1u);
    CHK("ref-pow-1-2p32", WHNF(NB("pow", n1, u32)) == TB_NONE && !hs.declined && hs.nat_guard_hits == gh0 + 2u);
    CHK("ref-shl-1-2p32", WHNF(NB("shiftLeft", n1, u32)) == TB_NONE && !hs.declined && hs.nat_guard_hits == gh0 + 3u);
    /* Exact TCalcSpec.Naturals natSizeBytes / refusedBefore / refusedAfter boundaries */
    hs.max_bytes = 16u; S->store_epoch++;
    CHK("ref-mul-cap16", WHNF(NB("mul", two64, two64)) == TB_NONE && !hs.declined);
    CHK("ref-sub-cap16", WHNF(NB("sub", two128, n0)) == TB_NONE && !hs.declined);
    hs.max_bytes = 24u; S->store_epoch++;
    CHK("ok-mul-cap24", DEQ(NB("mul", two64, two64), two128));
    hs.max_bytes = 8u; S->store_epoch++;
    CHK("ref-succ-cap8", WHNF(tb_mk2(S, cn.t_App, eSucc, two64m1)) == TB_NONE && !hs.declined);
    CHK("ok-succ-cap8", DEQ(tb_mk2(S, cn.t_App, eSucc, two64m2), two64m1));
    CHK("ref-pow-cap8", WHNF(NB("pow", n2, n2)) == TB_NONE && !hs.declined);
    CHK("ref-shl-cap8", WHNF(NB("shiftLeft", n1, n1)) == TB_NONE && !hs.declined);
    hs.max_bytes = LP_NAT_MAX_SIZE_DEFAULT; S->store_epoch++;

    /* Explicit decline guards for reduceBool / reduceNat (no verdict: declined flag set) */
    hs.declined = false; ctx.S.exhausted = false;
    (void)WHNF(tb_mk2(S, cn.t_App,
        tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Lean", "reduceBool"), cn.sym_nil), eTrue));
    CHK("dec-reduceBool", hs.declined && strcmp(hs.why, "dec-reduce-bool") == 0);
    hs.declined = false; ctx.S.exhausted = false;
    (void)WHNF(tb_mk2(S, cn.t_App,
        tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Lean", "reduceNat"), cn.sym_nil), n0));
    CHK("dec-reduceNat", hs.declined && strcmp(hs.why, "dec-reduce-nat") == 0);
    hs.declined = false; ctx.S.exhausted = false;

    /* String.ofList expansion (not String.mk) */
    TbTerm sA = tb_mk1(S, cn.t_StrLit, tb_encode_utf8_chars(S, &cn, "A", 1u));
    TbTerm lChar = tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Char", NULL), cn.sym_nil);
    TbTerm lNil = tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "List", "nil"),
                         tb_mk2(S, cn.t_cons, l0, cn.sym_nil)), lChar);
    TbTerm cA = tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "Char", "ofNat"), cn.sym_nil),
                       tb_mk1(S, cn.t_NatLit, TB_INT(65u)));
    TbTerm lCons = tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_App,
        tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "List", "cons"), tb_mk2(S, cn.t_cons, l0, cn.sym_nil)),
        lChar), cA), lNil);
    TbTerm solA = tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "String", "ofList"), cn.sym_nil), lCons);
    TbTerm smkA = tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "String", "mk"), cn.sym_nil), lCons);
    CHK("str-eq-ofList", DEQ(sA, solA));
    CHK("str-neq-mk", !DEQ(sA, smkA));

    /* Safety (partial rejected when disabled), thm exact-Prop, thm h-opaque vs opaque */
    CHK("def-partial-rej", !lp_act_cmd_def(&ctx, tb_mk_name2(S, &cn, "pdef", NULL),
        cn.sym_nil, eNat, n0, cn.sym_h_abbrev, cn.sym_s_partial));
    CHK("def-safe-ok", lp_act_cmd_def(&ctx, tb_mk_name2(S, &cn, "sdef", NULL),
        cn.sym_nil, eNat, n7, cn.sym_h_abbrev, cn.sym_s_safe));
    CHK("thm-nonprop-rej", !lp_act_cmd_thm(&ctx, tb_mk_name2(S, &cn, "badThm", NULL),
        cn.sym_nil, eNat, n7));
    TbTerm pRefl = tb_mk2(S, cn.t_Pi, prop, tb_mk_lam(S, tb_mk2(S, cn.t_Pi, TB_BVAR(0u), tb_mk_lam(S, TB_BVAR(1u)))));
    TbTerm pId   = tb_mk2(S, cn.t_Lam, prop, tb_mk_lam(S, tb_mk2(S, cn.t_Lam, TB_BVAR(0u), tb_mk_lam(S, TB_BVAR(0u)))));
    CHK("thm-prop-ok", lp_act_cmd_thm(&ctx, tb_mk_name2(S, &cn, "idProp", NULL), cn.sym_nil, pRefl, pId));
    CHK("thm-unfolds-opaque", DEQ(
        tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "idProp", NULL), cn.sym_nil), pId));
    CHK("opaque-ok", lp_act_cmd_opaque(&ctx, tb_mk_name2(S, &cn, "opNat", NULL), cn.sym_nil, eNat, n7, cn.sym_ff));
    CHK("opaque-no-unfold", !DEQ(
        tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "opNat", NULL), cn.sym_nil), n7));
    /* Quot rejected without canonical Eq / Eq.refl */
    CHK("quot-no-eq-rej", !lp_act_cmd_quot(&ctx, tb_mk_name2(S, &cn, "Quot", NULL),
        tb_mk2(S, cn.t_cons, nu, cn.sym_nil), type0, cn.sym_qk_type));
    /* String literal requires String, Char.ofNat, and String.ofList */
    TbTerm eStr = tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "String", NULL), cn.sym_nil);
    CHK("ax-String-ok", lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "String", NULL), cn.sym_nil, type0, cn.sym_ff));
    CHK("str-missing-char-rej", !lp_act_cmd_def(&ctx, tb_mk_name2(S, &cn, "badStr1", NULL),
        cn.sym_nil, eStr, sA, cn.sym_h_abbrev, cn.sym_s_safe));
    CHK("ax-Char-ofNat-ok", lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "Char", "ofNat"), cn.sym_nil, type0, cn.sym_ff));
    CHK("str-missing-oflist-rej", !lp_act_cmd_def(&ctx, tb_mk_name2(S, &cn, "badStr2", NULL),
        cn.sym_nil, eStr, sA, cn.sym_h_abbrev, cn.sym_s_safe));
    CHK("ax-String-ofList-ok", lp_act_cmd_axiom(&ctx, tb_mk_name2(S, &cn, "String", "ofList"), cn.sym_nil, type0, cn.sym_ff));
    CHK("str-all-deps-ok", lp_act_cmd_def(&ctx, tb_mk_name2(S, &cn, "goodStr", NULL),
        cn.sym_nil, eStr, sA, cn.sym_h_abbrev, cn.sym_s_safe));
    /* Undeclared eagerReduce does not reduce */
    TbTerm eEager0 = tb_mk2(S, cn.t_Const, tb_mk_name2(S, &cn, "eagerReduce", NULL), cn.sym_nil);
    CHK("eager-undef-no-red", !DEQ(tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_App, eEager0, eNat), n7), n7));
    /* Non-identity eagerReduce does not prove False */
    TbTerm pFalse = tb_mk2(S, cn.t_Pi, prop, tb_mk_lam(S, TB_BVAR(0u)));
    TbTerm p2p = tb_mk2(S, cn.t_Pi, prop, tb_mk_lam(S, prop));
    TbTerm p2p2p = tb_mk2(S, cn.t_Pi, prop, tb_mk_lam(S, p2p));
    TbTerm kFalse1 = tb_mk2(S, cn.t_Lam, prop, tb_mk_lam(S, pFalse));
    TbTerm kFalse2 = tb_mk2(S, cn.t_Lam, prop, tb_mk_lam(S, kFalse1));
    CHK("eager-bad-def-ok", lp_act_cmd_def(&ctx, tb_mk_name2(S, &cn, "eagerReduce", NULL),
        cn.sym_nil, p2p2p, kFalse2, tb_mk1(S, cn.t_h_reg, TB_INT(1u)), cn.sym_s_safe));
    CHK("eager-bad-no-id", !DEQ(tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_App, eEager0, pRefl), pRefl), pRefl));
    CHK("eager-bad-delta-false", DEQ(tb_mk2(S, cn.t_App, tb_mk2(S, cn.t_App, eEager0, pRefl), pRefl), pFalse));
    (void)eBool;
    #undef WHNF
    #undef DEQ
    #undef NB
    lp_free(&ctx);

    /* Fresh session: genuine 2-arg identity eagerReduce reduces eagerly */
    {
        lp_Ctx ectx;
        lp_init(&ectx, 1u << 11);
        CNames ecn;
        cnames_init(&ectx, &ecn);
        HostState ehs;
        wire_compiled_host(&ectx, &ehs, &ecn, LP_NAT_MAX_SIZE_DEFAULT);
        TbStore *ES = &ectx.S;
        TbTerm enu = tb_mk_name2(ES, &ecn, "u", NULL);
        TbTerm elu = tb_mk1(ES, ecn.t_l_param, enu);
        TbTerm el1 = tb_mk1(ES, ecn.t_l_succ, ecn.sym_l_zero);
        TbTerm eSu = tb_mk1(ES, ecn.t_Sort, elu);
        TbTerm eIdTy = tb_mk2(ES, ecn.t_Pi, eSu, tb_mk_lam(ES, tb_mk2(ES, ecn.t_Pi, TB_BVAR(0u), tb_mk_lam(ES, TB_BVAR(1u)))));
        TbTerm eIdVal = tb_mk2(ES, ecn.t_Lam, eSu, tb_mk_lam(ES, tb_mk2(ES, ecn.t_Lam, TB_BVAR(0u), tb_mk_lam(ES, TB_BVAR(0u)))));
        CHK("eager-id-init", lp_act_cmd_init_policy(&ectx, ecn.sym_ff, ecn.sym_ff, ecn.sym_ff));
        CHK("eager-id-def-ok", lp_act_cmd_def(&ectx, tb_mk_name2(ES, &ecn, "eagerReduce", NULL),
            tb_mk2(ES, ecn.t_cons, enu, ecn.sym_nil), eIdTy, eIdVal, ecn.sym_h_abbrev, ecn.sym_s_safe));
        TbTerm eEg1 = tb_mk2(ES, ecn.t_Const, tb_mk_name2(ES, &ecn, "eagerReduce", NULL),
            tb_mk2(ES, ecn.t_cons, el1, ecn.sym_nil));
        TbTerm eProp = tb_mk1(ES, ecn.t_Sort, ecn.sym_l_zero);
        CHK("eager-id-reduces", lp_fn_ask_defeq(&ectx, TB_INT(0u),
            tb_mk2(ES, ecn.t_App, tb_mk2(ES, ecn.t_App, eEg1, tb_mk1(ES, ecn.t_Sort, el1)), eProp), eProp));

        /* C7: user def/axiom named _nested.* allowed (matching Lean 4.36 F07b; nested aux picks fresh _nested.*.k);
           inductive rooted at _nested.* refused below (F07a) */
        TbTerm nNested = tb_mk2(ES, ecn.t_nm_num, tb_mk_name2(ES, &ecn, "_nested", "Foo"), TB_INT(1u));
        TbTerm eFalse = tb_mk2(ES, ecn.t_Pi, eProp, tb_mk_lam(ES, TB_BVAR(0u)));
        CHK("c7-nested-def-ok", lp_act_cmd_def(&ectx, nNested, ecn.sym_nil, eProp, eFalse,
            ecn.sym_h_abbrev, ecn.sym_s_safe));
        TbTerm nNonNest = tb_mk_name2(ES, &ecn, "MyMod", "_nested");
        CHK("c7-nonroot-nested-ok", lp_act_cmd_def(&ectx, nNonNest, ecn.sym_nil, eProp, eFalse,
            ecn.sym_h_abbrev, ecn.sym_s_safe));

        /* C1: imax 1 0 is Prop; projecting non-Prop field from imax-1-0 struct fails, Prop field ok */
        TbTerm eType0 = tb_mk1(ES, ecn.t_Sort, el1);
        TbTerm eImax10 = tb_mk1(ES, ecn.t_Sort, tb_mk2(ES, ecn.t_l_imax, el1, ecn.sym_l_zero));
        TbTerm nIP = tb_mk_name2(ES, &ecn, "IProp", NULL);
        TbTerm nIPmk = tb_mk_name2(ES, &ecn, "IProp", "mk");
        TbTerm eIP = tb_mk2(ES, ecn.t_Const, nIP, ecn.sym_nil);
        TbTerm ipCty = tb_mk2(ES, ecn.t_Pi, eType0, tb_mk_lam(ES,
            tb_mk2(ES, ecn.t_Pi, eFalse, tb_mk_lam(ES, eIP))));
        TbTerm ipAll = tb_mk2(ES, ecn.t_cons, nIP, ecn.sym_nil);
        TbTerm ipCs = tb_mk2(ES, ecn.t_cons, nIPmk, ecn.sym_nil);
        TbTerm ipIE = tb_mk3(ES, ecn.t_ind_entry, tb_mk3(ES, ecn.t_ihdr, nIP, ecn.sym_nil, eImax10),
            tb_mk3(ES, ecn.t_ind_counts, TB_INT(0u), TB_INT(0u), TB_INT(0u)),
            tb_mk3(ES, ecn.t_imeta, ipAll, ipCs, tb_mk3(ES, ecn.t_ind_flags, ecn.sym_ff, ecn.sym_ff, ecn.sym_ff)));
        TbTerm ipCE = tb_mk3(ES, ecn.t_ctor_entry, tb_mk3(ES, ecn.t_ihdr, nIPmk, ecn.sym_nil, ipCty),
            nIP, tb_mk3(ES, ecn.t_cinfo, TB_INT(0u), tb_mk2(ES, ecn.t_pair, TB_INT(0u), TB_INT(2u)), ecn.sym_ff));
        CHK("c1-iprop-begin", lp_act_cmd_begin_ind(&ectx, TB_INT(10u),
            tb_mk2(ES, ecn.t_cons, ipIE, ecn.sym_nil), tb_mk2(ES, ecn.t_cons, ipCE, ecn.sym_nil), ecn.sym_nil));
        CHK("c1-iprop-st", lp_act_cmd_step_ind_type(&ectx, TB_INT(10u), TB_INT(11u)));
        CHK("c1-iprop-sc", lp_act_cmd_step_ind_ctor(&ectx, TB_INT(11u), TB_INT(12u)));
        CHK("c1-iprop-sr", lp_act_cmd_step_ind_rec(&ectx, TB_INT(12u), TB_INT(13u)));
        CHK("c1-iprop-end", lp_act_cmd_end_ind(&ectx, TB_INT(13u)));
        CHK("c1-imax10-data-proj-rej", !lp_act_cmd_def(&ectx, tb_mk_name2(ES, &ecn, "badIP", NULL),
            ecn.sym_nil, tb_mk2(ES, ecn.t_Pi, eIP, tb_mk_lam(ES, eType0)),
            tb_mk2(ES, ecn.t_Lam, eIP, tb_mk_lam(ES, tb_mk3(ES, ecn.t_Proj, nIP, TB_INT(0u), TB_BVAR(0u)))),
            ecn.sym_h_abbrev, ecn.sym_s_safe));
        CHK("c1-imax10-prop-proj-ok", lp_act_cmd_def(&ectx, tb_mk_name2(ES, &ecn, "goodIP", NULL),
            ecn.sym_nil, tb_mk2(ES, ecn.t_Pi, eIP, tb_mk_lam(ES, eFalse)),
            tb_mk2(ES, ecn.t_Lam, eIP, tb_mk_lam(ES, tb_mk3(ES, ecn.t_Proj, nIP, TB_INT(1u), TB_BVAR(0u)))),
            ecn.sym_h_abbrev, ecn.sym_s_safe));

        /* C2 & C3: projection stuck on foreign ctor and refused on out-of-bounds idx (2^32) */
        TbTerm nOther = tb_mk_name2(ES, &ecn, "OtherS", NULL);
        TbTerm eIPVal = tb_mk2(ES, ecn.t_App, tb_mk2(ES, ecn.t_App,
            tb_mk2(ES, ecn.t_Const, nIPmk, ecn.sym_nil), eProp), eFalse);
        CHK("c2-cross-struct-proj-stuck", !lp_fn_ask_defeq(&ectx, TB_INT(0u),
            tb_mk3(ES, ecn.t_Proj, nOther, TB_INT(0u), eIPVal), eProp));
        CHK("c2-own-struct-proj-reduces", lp_fn_ask_defeq(&ectx, TB_INT(0u),
            tb_mk3(ES, ecn.t_Proj, nIP, TB_INT(0u), eIPVal), eProp));
        CHK("c3-proj-2p32-rej", !lp_act_cmd_def(&ectx, tb_mk_name2(ES, &ecn, "oobIP", NULL),
            ecn.sym_nil, tb_mk2(ES, ecn.t_Pi, eIP, tb_mk_lam(ES, eProp)),
            tb_mk2(ES, ecn.t_Lam, eIP, tb_mk_lam(ES,
                tb_mk3(ES, ecn.t_Proj, nIP, tb_encode_u64(ES, UINT64_C(4294967296)), TB_BVAR(0u)))),
            ecn.sym_h_abbrev, ecn.sym_s_safe));
        TbTerm eIPOver = tb_mk2(ES, ecn.t_App, eIPVal, eProp);
        CHK("c3-proj-overapp-stuck", !lp_fn_ask_defeq(&ectx, TB_INT(0u),
            tb_mk3(ES, ecn.t_Proj, nIP, TB_INT(2u), eIPOver), eProp));

        /* C5: non-uniform inductive occ hidden in erasing redex rejected; uniform accepted */
        TbTerm nBad = tb_mk_name2(ES, &ecn, "BadU", NULL);
        TbTerm nBadMk = tb_mk_name2(ES, &ecn, "BadU", "mk");
        TbTerm eBad = tb_mk2(ES, ecn.t_Const, nBad, ecn.sym_nil);
        TbTerm badTy = tb_mk2(ES, ecn.t_Pi, eProp, tb_mk_lam(ES, eType0));
        TbTerm eraseLam = tb_mk2(ES, ecn.t_Lam, eType0, tb_mk_lam(ES, eProp));
        TbTerm badCty = tb_mk2(ES, ecn.t_Pi, eProp, tb_mk_lam(ES,
            tb_mk2(ES, ecn.t_Pi, tb_mk2(ES, ecn.t_App, eraseLam, tb_mk2(ES, ecn.t_App, eBad, eFalse)),
                tb_mk_lam(ES, tb_mk2(ES, ecn.t_App, eBad, TB_BVAR(1u))))));
        TbTerm badIE = tb_mk3(ES, ecn.t_ind_entry, tb_mk3(ES, ecn.t_ihdr, nBad, ecn.sym_nil, badTy),
            tb_mk3(ES, ecn.t_ind_counts, TB_INT(1u), TB_INT(0u), TB_INT(0u)),
            tb_mk3(ES, ecn.t_imeta, tb_mk2(ES, ecn.t_cons, nBad, ecn.sym_nil),
                tb_mk2(ES, ecn.t_cons, nBadMk, ecn.sym_nil),
                tb_mk3(ES, ecn.t_ind_flags, ecn.sym_tt, ecn.sym_ff, ecn.sym_ff)));
        TbTerm badCE = tb_mk3(ES, ecn.t_ctor_entry, tb_mk3(ES, ecn.t_ihdr, nBadMk, ecn.sym_nil, badCty),
            nBad, tb_mk3(ES, ecn.t_cinfo, TB_INT(0u), tb_mk2(ES, ecn.t_pair, TB_INT(1u), TB_INT(1u)), ecn.sym_ff));
        CHK("c5-nonunif-erased-rej", !lp_act_cmd_begin_ind(&ectx, TB_INT(20u),
            tb_mk2(ES, ecn.t_cons, badIE, ecn.sym_nil), tb_mk2(ES, ecn.t_cons, badCE, ecn.sym_nil), ecn.sym_nil));
        TbTerm goodCty = tb_mk2(ES, ecn.t_Pi, eProp, tb_mk_lam(ES,
            tb_mk2(ES, ecn.t_Pi, tb_mk2(ES, ecn.t_App, eraseLam, tb_mk2(ES, ecn.t_App, eBad, TB_BVAR(0u))),
                tb_mk_lam(ES, tb_mk2(ES, ecn.t_App, eBad, TB_BVAR(1u))))));
        TbTerm goodCE = tb_mk3(ES, ecn.t_ctor_entry, tb_mk3(ES, ecn.t_ihdr, nBadMk, ecn.sym_nil, goodCty),
            nBad, tb_mk3(ES, ecn.t_cinfo, TB_INT(0u), tb_mk2(ES, ecn.t_pair, TB_INT(1u), TB_INT(1u)), ecn.sym_ff));
        CHK("c5-unif-erased-ok", lp_act_cmd_begin_ind(&ectx, TB_INT(21u),
            tb_mk2(ES, ecn.t_cons, badIE, ecn.sym_nil), tb_mk2(ES, ecn.t_cons, goodCE, ecn.sym_nil), ecn.sym_nil));
        CHK("c5-unif-st", lp_act_cmd_step_ind_type(&ectx, TB_INT(21u), TB_INT(22u)));
        CHK("c5-unif-sc", lp_act_cmd_step_ind_ctor(&ectx, TB_INT(22u), TB_INT(23u)));
        CHK("c5-unif-sr", lp_act_cmd_step_ind_rec(&ectx, TB_INT(23u), TB_INT(24u)));
        CHK("c5-unif-end", lp_act_cmd_end_ind(&ectx, TB_INT(24u)));

        /* C7: inductive rooted at _nested refused */
        TbTerm nNInd = tb_mk2(ES, ecn.t_nm_num, tb_mk_name2(ES, &ecn, "_nested", "Bar"), TB_INT(1u));
        TbTerm nNIE = tb_mk3(ES, ecn.t_ind_entry, tb_mk3(ES, ecn.t_ihdr, nNInd, ecn.sym_nil, eProp),
            tb_mk3(ES, ecn.t_ind_counts, TB_INT(0u), TB_INT(0u), TB_INT(0u)),
            tb_mk3(ES, ecn.t_imeta, tb_mk2(ES, ecn.t_cons, nNInd, ecn.sym_nil), ecn.sym_nil,
                tb_mk3(ES, ecn.t_ind_flags, ecn.sym_ff, ecn.sym_ff, ecn.sym_ff)));
        CHK("c7-nested-ind-rej", !lp_act_cmd_begin_ind(&ectx, TB_INT(30u),
            tb_mk2(ES, ecn.t_cons, nNIE, ecn.sym_nil), ecn.sym_nil, ecn.sym_nil));

        /* C9: user level param _elim.0 does not collide with synthesized elim level */
        TbTerm nElim0 = tb_mk2(ES, ecn.t_nm_num, tb_mk_name2(ES, &ecn, "_elim", NULL), TB_INT(0u));
        TbTerm lElim0 = tb_mk1(ES, ecn.t_l_param, nElim0);
        TbTerm nBox = tb_mk_name2(ES, &ecn, "BoxE", NULL);
        TbTerm nBoxMk = tb_mk_name2(ES, &ecn, "BoxE", "mk");
        TbTerm nBoxRec = tb_mk_name2(ES, &ecn, "BoxE", "rec");
        TbTerm boxLps = tb_mk2(ES, ecn.t_cons, nElim0, ecn.sym_nil);
        TbTerm recLps = tb_mk2(ES, ecn.t_cons, enu, boxLps);
        TbTerm eBoxE0 = tb_mk2(ES, ecn.t_Const, nBox, tb_mk2(ES, ecn.t_cons, lElim0, ecn.sym_nil));
        TbTerm eBoxMkE0 = tb_mk2(ES, ecn.t_Const, nBoxMk, tb_mk2(ES, ecn.t_cons, lElim0, ecn.sym_nil));
        TbTerm eBoxU = tb_mk2(ES, ecn.t_Const, nBox, tb_mk2(ES, ecn.t_cons, elu, ecn.sym_nil));
        TbTerm eBoxMkU = tb_mk2(ES, ecn.t_Const, nBoxMk, tb_mk2(ES, ecn.t_cons, elu, ecn.sym_nil));
        TbTerm boxIE = tb_mk3(ES, ecn.t_ind_entry,
            tb_mk3(ES, ecn.t_ihdr, nBox, boxLps, tb_mk1(ES, ecn.t_Sort, tb_mk1(ES, ecn.t_l_succ, lElim0))),
            tb_mk3(ES, ecn.t_ind_counts, TB_INT(0u), TB_INT(0u), TB_INT(0u)),
            tb_mk3(ES, ecn.t_imeta, tb_mk2(ES, ecn.t_cons, nBox, ecn.sym_nil),
                tb_mk2(ES, ecn.t_cons, nBoxMk, ecn.sym_nil),
                tb_mk3(ES, ecn.t_ind_flags, ecn.sym_ff, ecn.sym_ff, ecn.sym_ff)));
        TbTerm boxCE = tb_mk3(ES, ecn.t_ctor_entry,
            tb_mk3(ES, ecn.t_ihdr, nBoxMk, boxLps, eBoxE0), nBox,
            tb_mk3(ES, ecn.t_cinfo, TB_INT(0u), tb_mk2(ES, ecn.t_pair, TB_INT(0u), TB_INT(0u)), ecn.sym_ff));
        TbTerm boxShp = tb_mk3(ES, ecn.t_rshape, tb_mk2(ES, ecn.t_cons, nBox, ecn.sym_nil),
            tb_mk2(ES, ecn.t_pair, TB_INT(0u), TB_INT(0u)), tb_mk2(ES, ecn.t_pair, TB_INT(1u), TB_INT(1u)));
        TbTerm badMot = tb_mk2(ES, ecn.t_Pi, eBoxU, tb_mk_lam(ES, eSu));
        TbTerm badMin = tb_mk2(ES, ecn.t_App, TB_BVAR(0u), eBoxMkU);
        TbTerm badRecTy = tb_mk2(ES, ecn.t_Pi, badMot, tb_mk_lam(ES,
            tb_mk2(ES, ecn.t_Pi, badMin, tb_mk_lam(ES,
                tb_mk2(ES, ecn.t_Pi, eBoxU, tb_mk_lam(ES, tb_mk2(ES, ecn.t_App, TB_BVAR(2u), TB_BVAR(0u))))))));
        TbTerm badRecRhs = tb_mk2(ES, ecn.t_Lam, badMot, tb_mk_lam(ES,
            tb_mk2(ES, ecn.t_Lam, badMin, tb_mk_lam(ES, TB_BVAR(0u)))));
        TbTerm badRE = tb_mk3(ES, ecn.t_rec_entry, tb_mk3(ES, ecn.t_ihdr, nBoxRec, recLps, badRecTy), boxShp,
            tb_mk3(ES, ecn.t_rbody, tb_mk2(ES, ecn.t_cons,
                tb_mk3(ES, ecn.t_rec_rule, nBoxMk, TB_INT(0u), badRecRhs), ecn.sym_nil), ecn.sym_ff, ecn.sym_ff));
        CHK("c9-elim0-shadow-rej", !lp_act_cmd_begin_ind(&ectx, TB_INT(40u),
            tb_mk2(ES, ecn.t_cons, boxIE, ecn.sym_nil), tb_mk2(ES, ecn.t_cons, boxCE, ecn.sym_nil),
            tb_mk2(ES, ecn.t_cons, badRE, ecn.sym_nil)));
        TbTerm okMot = tb_mk2(ES, ecn.t_Pi, eBoxE0, tb_mk_lam(ES, eSu));
        TbTerm okMin = tb_mk2(ES, ecn.t_App, TB_BVAR(0u), eBoxMkE0);
        TbTerm okRecTy = tb_mk2(ES, ecn.t_Pi, okMot, tb_mk_lam(ES,
            tb_mk2(ES, ecn.t_Pi, okMin, tb_mk_lam(ES,
                tb_mk2(ES, ecn.t_Pi, eBoxE0, tb_mk_lam(ES, tb_mk2(ES, ecn.t_App, TB_BVAR(2u), TB_BVAR(0u))))))));
        TbTerm okRecRhs = tb_mk2(ES, ecn.t_Lam, okMot, tb_mk_lam(ES,
            tb_mk2(ES, ecn.t_Lam, okMin, tb_mk_lam(ES, TB_BVAR(0u)))));
        TbTerm okRE = tb_mk3(ES, ecn.t_rec_entry, tb_mk3(ES, ecn.t_ihdr, nBoxRec, recLps, okRecTy), boxShp,
            tb_mk3(ES, ecn.t_rbody, tb_mk2(ES, ecn.t_cons,
                tb_mk3(ES, ecn.t_rec_rule, nBoxMk, TB_INT(0u), okRecRhs), ecn.sym_nil), ecn.sym_ff, ecn.sym_ff));
        CHK("c9-elim0-valid-ok", lp_act_cmd_begin_ind(&ectx, TB_INT(41u),
            tb_mk2(ES, ecn.t_cons, boxIE, ecn.sym_nil), tb_mk2(ES, ecn.t_cons, boxCE, ecn.sym_nil),
            tb_mk2(ES, ecn.t_cons, okRE, ecn.sym_nil)));
        lp_free(&ectx);
    }

    /* Fresh standard-profile session: genuine canonical propext, Classical.choice, Quot.sound accepted */
    {
        lp_Ctx sctx;
        lp_init(&sctx, 1u << 12);
        CNames scn;
        cnames_init(&sctx, &scn);
        HostState shs;
        wire_compiled_host(&sctx, &shs, &scn, LP_NAT_MAX_SIZE_DEFAULT);
        TbStore *SS = &sctx.S;
        TbTerm snu = tb_mk_name2(SS, &scn, "u", NULL);
        TbTerm snv = tb_mk_name2(SS, &scn, "v", NULL);
        TbTerm slu = tb_mk1(SS, scn.t_l_param, snu);
        TbTerm slv = tb_mk1(SS, scn.t_l_param, snv);
        TbTerm sl1 = tb_mk1(SS, scn.t_l_succ, scn.sym_l_zero);
        TbTerm sProp = tb_mk1(SS, scn.t_Sort, scn.sym_l_zero);
        TbTerm sSu = tb_mk1(SS, scn.t_Sort, slu);
        TbTerm sSv = tb_mk1(SS, scn.t_Sort, slv);
        TbTerm sLpsU = tb_mk2(SS, scn.t_cons, snu, scn.sym_nil);
        TbTerm sLvlsU = tb_mk2(SS, scn.t_cons, slu, scn.sym_nil);
        TbTerm sLvls1 = tb_mk2(SS, scn.t_cons, sl1, scn.sym_nil);
        TbTerm sLpsUV = tb_mk2(SS, scn.t_cons, snu, tb_mk2(SS, scn.t_cons, snv, scn.sym_nil));
        TbTerm nEq = tb_mk_name2(SS, &scn, "Eq", NULL);
        TbTerm nEqR = tb_mk_name2(SS, &scn, "Eq", "refl");
        TbTerm nIff = tb_mk_name2(SS, &scn, "Iff", NULL);
        TbTerm nIffI = tb_mk_name2(SS, &scn, "Iff", "intro");
        TbTerm nNE = tb_mk_name2(SS, &scn, "Nonempty", NULL);
        TbTerm nNEI = tb_mk_name2(SS, &scn, "Nonempty", "intro");
        TbTerm nQ = tb_mk_name2(SS, &scn, "Quot", NULL);
        TbTerm nQmk = tb_mk_name2(SS, &scn, "Quot", "mk");
        TbTerm nQlift = tb_mk_name2(SS, &scn, "Quot", "lift");
        TbTerm nQind = tb_mk_name2(SS, &scn, "Quot", "ind");
        CHK("std-init", lp_act_cmd_init_policy(&sctx, scn.sym_ff, scn.sym_ff, scn.sym_tt));
        CHK("std-allow-pe", lp_act_cmd_allow_axiom(&sctx, tb_mk_name2(SS, &scn, "propext", NULL)));
        CHK("std-allow-ch", lp_act_cmd_allow_axiom(&sctx, tb_mk_name2(SS, &scn, "Classical", "choice")));
        CHK("std-allow-qs", lp_act_cmd_allow_axiom(&sctx, tb_mk_name2(SS, &scn, "Quot", "sound")));
        /* Eq.{u} : (a : Sort u) -> a -> a -> Prop | refl : (a : Sort u) -> (x : a) -> Eq a x x */
        TbTerm eqTy = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS,
            tb_mk2(SS, scn.t_Pi, TB_BVAR(0u), tb_mk_lam(SS,
                tb_mk2(SS, scn.t_Pi, TB_BVAR(1u), tb_mk_lam(SS, sProp))))));
        TbTerm eqCty = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS,
            tb_mk2(SS, scn.t_Pi, TB_BVAR(0u), tb_mk_lam(SS,
                tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                    tb_mk2(SS, scn.t_Const, nEq, sLvlsU), TB_BVAR(1u)), TB_BVAR(0u)), TB_BVAR(0u))))));
        TbTerm eqIE = tb_mk3(SS, scn.t_ind_entry, tb_mk3(SS, scn.t_ihdr, nEq, sLpsU, eqTy),
            tb_mk3(SS, scn.t_ind_counts, TB_INT(2u), TB_INT(1u), TB_INT(0u)),
            tb_mk3(SS, scn.t_imeta, tb_mk2(SS, scn.t_cons, nEq, scn.sym_nil),
                tb_mk2(SS, scn.t_cons, nEqR, scn.sym_nil),
                tb_mk3(SS, scn.t_ind_flags, scn.sym_ff, scn.sym_ff, scn.sym_ff)));
        TbTerm eqCE = tb_mk3(SS, scn.t_ctor_entry, tb_mk3(SS, scn.t_ihdr, nEqR, sLpsU, eqCty), nEq,
            tb_mk3(SS, scn.t_cinfo, TB_INT(0u), tb_mk2(SS, scn.t_pair, TB_INT(2u), TB_INT(0u)), scn.sym_ff));
        CHK("std-eq-ok", lp_act_cmd_begin_ind(&sctx, TB_INT(1u),
            tb_mk2(SS, scn.t_cons, eqIE, scn.sym_nil), tb_mk2(SS, scn.t_cons, eqCE, scn.sym_nil), scn.sym_nil) &&
            lp_act_cmd_step_ind_type(&sctx, TB_INT(1u), TB_INT(2u)) &&
            lp_act_cmd_step_ind_ctor(&sctx, TB_INT(2u), TB_INT(3u)) &&
            lp_act_cmd_step_ind_rec(&sctx, TB_INT(3u), TB_INT(4u)) &&
            lp_act_cmd_end_ind(&sctx, TB_INT(4u)));
        /* Iff : Prop -> Prop -> Prop | intro (a b : Prop) : (a -> b) -> (b -> a) -> Iff a b */
        TbTerm iffTy = tb_mk2(SS, scn.t_Pi, sProp, tb_mk_lam(SS, tb_mk2(SS, scn.t_Pi, sProp, tb_mk_lam(SS, sProp))));
        TbTerm iffCty = tb_mk2(SS, scn.t_Pi, sProp, tb_mk_lam(SS,
            tb_mk2(SS, scn.t_Pi, sProp, tb_mk_lam(SS,
                tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_Pi, TB_BVAR(1u), tb_mk_lam(SS, TB_BVAR(1u))), tb_mk_lam(SS,
                    tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_Pi, TB_BVAR(1u), tb_mk_lam(SS, TB_BVAR(3u))), tb_mk_lam(SS,
                        tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                            tb_mk2(SS, scn.t_Const, nIff, scn.sym_nil), TB_BVAR(3u)), TB_BVAR(2u))))))))));
        TbTerm iffIE = tb_mk3(SS, scn.t_ind_entry, tb_mk3(SS, scn.t_ihdr, nIff, scn.sym_nil, iffTy),
            tb_mk3(SS, scn.t_ind_counts, TB_INT(2u), TB_INT(0u), TB_INT(0u)),
            tb_mk3(SS, scn.t_imeta, tb_mk2(SS, scn.t_cons, nIff, scn.sym_nil),
                tb_mk2(SS, scn.t_cons, nIffI, scn.sym_nil),
                tb_mk3(SS, scn.t_ind_flags, scn.sym_ff, scn.sym_ff, scn.sym_ff)));
        TbTerm iffCE = tb_mk3(SS, scn.t_ctor_entry, tb_mk3(SS, scn.t_ihdr, nIffI, scn.sym_nil, iffCty), nIff,
            tb_mk3(SS, scn.t_cinfo, TB_INT(0u), tb_mk2(SS, scn.t_pair, TB_INT(2u), TB_INT(2u)), scn.sym_ff));
        CHK("std-iff-ok", lp_act_cmd_begin_ind(&sctx, TB_INT(10u),
            tb_mk2(SS, scn.t_cons, iffIE, scn.sym_nil), tb_mk2(SS, scn.t_cons, iffCE, scn.sym_nil), scn.sym_nil) &&
            lp_act_cmd_step_ind_type(&sctx, TB_INT(10u), TB_INT(11u)) &&
            lp_act_cmd_step_ind_ctor(&sctx, TB_INT(11u), TB_INT(12u)) &&
            lp_act_cmd_step_ind_rec(&sctx, TB_INT(12u), TB_INT(13u)) &&
            lp_act_cmd_end_ind(&sctx, TB_INT(13u)));
        /* Nonempty.{u} : Sort u -> Prop | intro (a : Sort u) : a -> Nonempty a */
        TbTerm neTy = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS, sProp));
        TbTerm neCty = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS,
            tb_mk2(SS, scn.t_Pi, TB_BVAR(0u), tb_mk_lam(SS,
                tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_Const, nNE, sLvlsU), TB_BVAR(1u))))));
        TbTerm neIE = tb_mk3(SS, scn.t_ind_entry, tb_mk3(SS, scn.t_ihdr, nNE, sLpsU, neTy),
            tb_mk3(SS, scn.t_ind_counts, TB_INT(1u), TB_INT(0u), TB_INT(0u)),
            tb_mk3(SS, scn.t_imeta, tb_mk2(SS, scn.t_cons, nNE, scn.sym_nil),
                tb_mk2(SS, scn.t_cons, nNEI, scn.sym_nil),
                tb_mk3(SS, scn.t_ind_flags, scn.sym_ff, scn.sym_ff, scn.sym_ff)));
        TbTerm neCE = tb_mk3(SS, scn.t_ctor_entry, tb_mk3(SS, scn.t_ihdr, nNEI, sLpsU, neCty), nNE,
            tb_mk3(SS, scn.t_cinfo, TB_INT(0u), tb_mk2(SS, scn.t_pair, TB_INT(1u), TB_INT(1u)), scn.sym_ff));
        CHK("std-nonempty-ok", lp_act_cmd_begin_ind(&sctx, TB_INT(20u),
            tb_mk2(SS, scn.t_cons, neIE, scn.sym_nil), tb_mk2(SS, scn.t_cons, neCE, scn.sym_nil), scn.sym_nil) &&
            lp_act_cmd_step_ind_type(&sctx, TB_INT(20u), TB_INT(21u)) &&
            lp_act_cmd_step_ind_ctor(&sctx, TB_INT(21u), TB_INT(22u)) &&
            lp_act_cmd_step_ind_rec(&sctx, TB_INT(22u), TB_INT(23u)) &&
            lp_act_cmd_end_ind(&sctx, TB_INT(23u)));
        /* Genuine propext and Classical.choice accepted */
        TbTerm peTy = tb_mk2(SS, scn.t_Pi, sProp, tb_mk_lam(SS,
            tb_mk2(SS, scn.t_Pi, sProp, tb_mk_lam(SS,
                tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                    tb_mk2(SS, scn.t_Const, nIff, scn.sym_nil), TB_BVAR(1u)), TB_BVAR(0u)), tb_mk_lam(SS,
                    tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                        tb_mk2(SS, scn.t_Const, nEq, sLvls1), sProp), TB_BVAR(2u)), TB_BVAR(1u))))))));
        TbTerm chTy = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS,
            tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_Const, nNE, sLvlsU), TB_BVAR(0u)),
                tb_mk_lam(SS, TB_BVAR(1u)))));
        CHK("f11-pos-propext-ok", lp_act_cmd_axiom(&sctx, tb_mk_name2(SS, &scn, "propext", NULL),
            scn.sym_nil, peTy, scn.sym_ff));
        CHK("f11-pos-choice-ok", lp_act_cmd_axiom(&sctx, tb_mk_name2(SS, &scn, "Classical", "choice"),
            sLpsU, chTy, scn.sym_ff));
        /* Canonical Quot, Quot.mk; Quot.ind rejected before Quot.lift; def Quot.lift rejected; full init + Quot.sound ok */
        TbTerm rel0 = tb_mk2(SS, scn.t_Pi, TB_BVAR(0u), tb_mk_lam(SS, tb_mk2(SS, scn.t_Pi, TB_BVAR(1u), tb_mk_lam(SS, sProp))));
        TbTerm qTy = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS, tb_mk2(SS, scn.t_Pi, rel0, tb_mk_lam(SS, sSu))));
        TbTerm qMkTy = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS,
            tb_mk2(SS, scn.t_Pi, rel0, tb_mk_lam(SS,
                tb_mk2(SS, scn.t_Pi, TB_BVAR(1u), tb_mk_lam(SS,
                    tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_Const, nQ, sLvlsU), TB_BVAR(2u)), TB_BVAR(1u))))))));
        TbTerm qIndTy = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS,
            tb_mk2(SS, scn.t_Pi, rel0, tb_mk_lam(SS,
                tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_Pi,
                    tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_Const, nQ, sLvlsU), TB_BVAR(1u)), TB_BVAR(0u)),
                    tb_mk_lam(SS, sProp)), tb_mk_lam(SS,
                    tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_Pi, TB_BVAR(2u), tb_mk_lam(SS,
                        tb_mk2(SS, scn.t_App, TB_BVAR(1u),
                            tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                                tb_mk2(SS, scn.t_Const, nQmk, sLvlsU), TB_BVAR(3u)), TB_BVAR(2u)), TB_BVAR(0u))))),
                        tb_mk_lam(SS, tb_mk2(SS, scn.t_Pi,
                            tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_Const, nQ, sLvlsU), TB_BVAR(3u)), TB_BVAR(2u)),
                            tb_mk_lam(SS, tb_mk2(SS, scn.t_App, TB_BVAR(2u), TB_BVAR(0u))))))))))));
        TbTerm sLvlsV = tb_mk2(SS, scn.t_cons, slv, scn.sym_nil);
        TbTerm qLiftTy = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS,
            tb_mk2(SS, scn.t_Pi, rel0, tb_mk_lam(SS,
                tb_mk2(SS, scn.t_Pi, sSv, tb_mk_lam(SS,
                    tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_Pi, TB_BVAR(2u), tb_mk_lam(SS, TB_BVAR(1u))), tb_mk_lam(SS,
                        tb_mk2(SS, scn.t_Pi,
                            tb_mk2(SS, scn.t_Pi, TB_BVAR(3u), tb_mk_lam(SS,
                                tb_mk2(SS, scn.t_Pi, TB_BVAR(4u), tb_mk_lam(SS,
                                    tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, TB_BVAR(4u), TB_BVAR(1u)), TB_BVAR(0u)),
                                        tb_mk_lam(SS, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                                            tb_mk2(SS, scn.t_Const, nEq, sLvlsV), TB_BVAR(4u)),
                                            tb_mk2(SS, scn.t_App, TB_BVAR(3u), TB_BVAR(2u))),
                                            tb_mk2(SS, scn.t_App, TB_BVAR(3u), TB_BVAR(1u))))))))),
                            tb_mk_lam(SS, tb_mk2(SS, scn.t_Pi,
                                tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_Const, nQ, sLvlsU), TB_BVAR(4u)), TB_BVAR(3u)),
                                tb_mk_lam(SS, TB_BVAR(3u)))))))))))));
        TbTerm qsTy = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS,
            tb_mk2(SS, scn.t_Pi, rel0, tb_mk_lam(SS,
                tb_mk2(SS, scn.t_Pi, TB_BVAR(1u), tb_mk_lam(SS,
                    tb_mk2(SS, scn.t_Pi, TB_BVAR(2u), tb_mk_lam(SS,
                        tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, TB_BVAR(2u), TB_BVAR(1u)), TB_BVAR(0u)),
                            tb_mk_lam(SS, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                                tb_mk2(SS, scn.t_Const, nEq, sLvlsU),
                                tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_Const, nQ, sLvlsU), TB_BVAR(4u)), TB_BVAR(3u))),
                                tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                                    tb_mk2(SS, scn.t_Const, nQmk, sLvlsU), TB_BVAR(4u)), TB_BVAR(3u)), TB_BVAR(2u))),
                                tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                                    tb_mk2(SS, scn.t_Const, nQmk, sLvlsU), TB_BVAR(4u)), TB_BVAR(3u)), TB_BVAR(1u)))))))))))));
        /* W4-02 syntactic level equality controls on Quot / Eq */
        {
            TbTerm sMaxUU = tb_mk2(SS, scn.t_l_max, slu, slu);
            TbTerm sSortMaxUU = tb_mk1(SS, scn.t_Sort, sMaxUU);
            TbTerm qTyBad = tb_mk2(SS, scn.t_Pi, sSortMaxUU, tb_mk_lam(SS,
                tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_Pi, TB_BVAR(0u), tb_mk_lam(SS,
                    tb_mk2(SS, scn.t_Pi, TB_BVAR(1u), tb_mk_lam(SS, sProp)))),
                    tb_mk_lam(SS, sSu))));
            CHK("w4-02-quot-max-u-u-rej", !lp_act_cmd_quot(&sctx, nQ, sLpsU, qTyBad, scn.sym_qk_type));
        }
        CHK("f01-quot-ok", lp_act_cmd_quot(&sctx, nQ, sLpsU, qTy, scn.sym_qk_type));
        CHK("f01-def-qmk-shadow-rej", !lp_act_cmd_def(&sctx, nQmk, scn.sym_nil, sProp,
            tb_mk2(SS, scn.t_Pi, sProp, tb_mk_lam(SS, TB_BVAR(0u))), scn.sym_h_abbrev, scn.sym_s_safe));
        {
            TbTerm sMaxUU = tb_mk2(SS, scn.t_l_max, slu, slu);
            TbTerm sSortMaxUU = tb_mk1(SS, scn.t_Sort, sMaxUU);
            TbTerm qMkBad = tb_mk2(SS, scn.t_Pi, sSortMaxUU, tb_mk_lam(SS,
                tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_Pi, TB_BVAR(0u), tb_mk_lam(SS,
                    tb_mk2(SS, scn.t_Pi, TB_BVAR(1u), tb_mk_lam(SS, sProp)))),
                    tb_mk_lam(SS, tb_mk2(SS, scn.t_Pi, TB_BVAR(1u), tb_mk_lam(SS,
                        tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                            tb_mk2(SS, scn.t_Const, nQ, sLvlsU), TB_BVAR(2u)), TB_BVAR(1u))))))));
            CHK("w4-02-qmk-max-u-u-rej", !lp_act_cmd_quot(&sctx, nQmk, sLpsU, qMkBad, scn.sym_qk_ctor));
        }
        CHK("f01-qmk-ok", lp_act_cmd_quot(&sctx, nQmk, sLpsU, qMkTy, scn.sym_qk_ctor));
        CHK("f01-qind-before-qlift-rej", !lp_act_cmd_quot(&sctx, nQind, sLpsU, qIndTy, scn.sym_qk_ind));
        CHK("f01-def-qlift-shadow-rej", !lp_act_cmd_def(&sctx, nQlift, scn.sym_nil, sProp,
            tb_mk2(SS, scn.t_Pi, sProp, tb_mk_lam(SS, TB_BVAR(0u))), scn.sym_h_abbrev, scn.sym_s_safe));
        CHK("f01-qlift-ok", lp_act_cmd_quot(&sctx, nQlift, sLpsUV, qLiftTy, scn.sym_qk_lift));
        {
            TbTerm sImax10 = tb_mk2(SS, scn.t_l_imax, tb_mk1(SS, scn.t_l_succ, scn.sym_l_zero), scn.sym_l_zero);
            TbTerm sPropImax = tb_mk1(SS, scn.t_Sort, sImax10);
            TbTerm qIndBad = tb_mk2(SS, scn.t_Pi, sSu, tb_mk_lam(SS,
                tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_Pi, TB_BVAR(0u), tb_mk_lam(SS,
                    tb_mk2(SS, scn.t_Pi, TB_BVAR(1u), tb_mk_lam(SS, sProp)))),
                    tb_mk_lam(SS, tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_Pi,
                        tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                            tb_mk2(SS, scn.t_Const, nQ, sLvlsU), TB_BVAR(1u)), TB_BVAR(0u)),
                        tb_mk_lam(SS, sPropImax)),
                        tb_mk_lam(SS, tb_mk2(SS, scn.t_Pi, tb_mk2(SS, scn.t_Pi, TB_BVAR(2u), tb_mk_lam(SS,
                            tb_mk2(SS, scn.t_App, TB_BVAR(1u),
                                tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                                    tb_mk2(SS, scn.t_Const, nQmk, sLvlsU), TB_BVAR(3u)), TB_BVAR(2u)), TB_BVAR(0u))))),
                            tb_mk_lam(SS, tb_mk2(SS, scn.t_Pi,
                                tb_mk2(SS, scn.t_App, tb_mk2(SS, scn.t_App,
                                    tb_mk2(SS, scn.t_Const, nQ, sLvlsU), TB_BVAR(3u)), TB_BVAR(2u)),
                                tb_mk_lam(SS, tb_mk2(SS, scn.t_App, TB_BVAR(2u), TB_BVAR(0u))))))))))));
            CHK("w4-02-qind-imax10-rej", !lp_act_cmd_quot(&sctx, nQind, sLpsU, qIndBad, scn.sym_qk_ind));
        }
        CHK("f01-qind-ok", lp_act_cmd_quot(&sctx, nQind, sLpsU, qIndTy, scn.sym_qk_ind));
        CHK("f11-pos-qsound-ok", lp_act_cmd_axiom(&sctx, tb_mk_name2(SS, &scn, "Quot", "sound"),
            sLpsU, qsTy, scn.sym_ff));
        lp_free(&sctx);
    }

    /* W4-01 strict NDJSON meta framing, blank-line, and SemVer 2.0.0 controls */
    {
#define LP_META(v) "{\"meta\":{\"exporter\":{\"name\":\"t\",\"version\":\"0\"},\"format\":{\"version\":\"" v "\"},\"lean\":{\"githash\":\"0\",\"version\":\"4.36.0\"}}}"
        static const struct { const char *name; const char *data; int exp; } w4_cases[] = {
            {"w4-01-meta-ok-310", LP_META("3.1.0") "\n{\"il\":1,\"succ\":0}\n", 0},
            {"w4-01-meta-300-decline", LP_META("3.0.0") "\n", 2},
            {"w4-01-meta-311-decline", LP_META("3.1.1") "\n", 2},
            {"w4-01-meta-320-decline", LP_META("3.2.0") "\n", 2},
            {"w4-01-meta-pre-decline", LP_META("3.1.0-rc1") "\n", 2},
            {"w4-01-meta-bld-decline", LP_META("3.1.0+abc") "\n", 2},
            {"w4-01-meta-missing-exp-lean-rej", "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n", 1},
            {"w4-01-empty-rej", "", 1},
            {"w4-01-missing-meta-rej", "{\"il\":1,\"succ\":0}\n", 1},
            {"w4-01-dup-meta-rej", LP_META("3.1.0") "\n" LP_META("3.1.0") "\n", 1},
            {"w4-01-late-meta-rej", "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"x\"}}\n" LP_META("3.1.0") "\n", 1},
            {"w4-01-blank-line-rej", LP_META("3.1.0") "\n\n{\"il\":1,\"succ\":0}\n", 1},
            {"w4-01-ws-line-rej", LP_META("3.1.0") "\n  \t \n{\"il\":1,\"succ\":0}\n", 1},
            {"w4-01-meta-extra-key-rej", "{\"meta\":{\"exporter\":{\"name\":\"t\",\"version\":\"0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0\",\"version\":\"4.36.0\"}},\"il\":1}\n", 1},
            {"w4-01-ver-31-rej", LP_META("3.1") "\n", 1},
            {"w4-01-ver-leadzero-rej", LP_META("3.01.0") "\n", 1},
            {"w4-01-ver-pre-leadzero-rej", LP_META("3.1.0-01") "\n", 1},
            {"w4-01-ver-empty-rej", LP_META("") "\n", 1},
            {"w4-01-ver-notsemver-rej", LP_META("not-semver") "\n", 1},
            {"w4-01-ver-200-decline", LP_META("2.0.0") "\n", 2},
            {"w4-01-ver-400-decline", LP_META("4.0.0") "\n", 2},
            /* Wave 5 strict NDJSON grammar controls */
            {"w5-01-lam-bi-nul-rej", LP_META("3.1.0") "\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"bvar\":0}\n{\"ie\":2,\"lam\":{\"name\":0,\"type\":0,\"body\":1,\"binderInfo\":\"default\\u0000evil\"}}\n", 1},
            {"w5-01-hints-nul-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"f\"}}\n{\"ie\":0,\"sort\":0}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"abbrev\\u0000x\",\"safety\":\"safe\",\"all\":[1]}}\n", 1},
            {"w5-01-safety-nul-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"f\"}}\n{\"ie\":0,\"sort\":0}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\\u0000unsafe\",\"all\":[1]}}\n", 1},
            {"w5-01-quot-kind-nul-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Q\"}}\n{\"ie\":0,\"sort\":0}\n{\"quot\":{\"name\":1,\"levelParams\":[],\"type\":0,\"kind\":\"type\\u0000x\"}}\n", 1},
            {"w5-02-hybrid-ax-def-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"b\"}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false},\"def\":{\"name\":2,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[2]}}\n", 1},
            {"w5-02-hybrid-il-rej", LP_META("3.1.0") "\n{\"il\":1,\"succ\":0,\"param\":0}\n", 1},
            {"w5-02-hybrid-ie-rej", LP_META("3.1.0") "\n{\"ie\":0,\"bvar\":0,\"sort\":0}\n", 1},
            {"w5-03-top-extra-in-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"},\"extra\":1}\n", 1},
            {"w5-03-nested-extra-ax-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\"}}\n{\"ie\":0,\"sort\":0}\n{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false,\"extra\":1}}\n", 1},
            {"w5-03-meta-extra-rej", "{\"meta\":{\"exporter\":{\"name\":\"t\",\"version\":\"0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0\",\"version\":\"4.36.0\"},\"extra\":1}}\n", 1},
            {"w5-03-meta-fmt-extra-rej", "{\"meta\":{\"exporter\":{\"name\":\"t\",\"version\":\"0\"},\"format\":{\"version\":\"3.1.0\",\"extra\":1},\"lean\":{\"githash\":\"0\",\"version\":\"4.36.0\"}}}\n", 1},
            {"w5-03-meta-exp-bad-rej", "{\"meta\":{\"exporter\":123,\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0\",\"version\":\"4.36.0\"}}}\n", 1},
            {"w5-04-def-no-hints-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"f\"}}\n{\"ie\":0,\"sort\":0}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"safety\":\"safe\",\"all\":[1]}}\n", 1},
            {"w5-04-def-no-all-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"f\"}}\n{\"ie\":0,\"sort\":0}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\"}}\n", 1},
            {"w5-04-def-dangling-all-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"f\"}}\n{\"ie\":0,\"sort\":0}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[99]}}\n", 1},
            {"w5-04-thm-no-all-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"t\"}}\n{\"ie\":0,\"sort\":0}\n{\"thm\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0}}\n", 1},
            {"w5-04-opaque-no-all-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"o\"}}\n{\"ie\":0,\"sort\":0}\n{\"opaque\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"isUnsafe\":false}}\n", 1},
            {"w5-04-ind-no-numnested-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"I\"}}\n{\"ie\":0,\"sort\":0}\n{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n", 1},
            {"w5-04-mdata-no-data-rej", LP_META("3.1.0") "\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"mdata\":{\"expr\":0}}\n", 1},
            {"w5-04-mdata-arr-data-rej", LP_META("3.1.0") "\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"mdata\":{\"expr\":0,\"data\":[]}}\n", 1},
            {"w5-04-mdata-ok", LP_META("3.1.0") "\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"mdata\":{\"expr\":0,\"data\":{}}}\n", 0},
            {"w5-07-leading-ws-ok", "  \t" LP_META("3.1.0") "\n {\"il\":1,\"succ\":0}\n", 0},
            {"w5-07-crlf-no-eof-nl-ok", LP_META("3.1.0") "\r\n{\"il\":2,\"succ\":0}\r\n{\"il\":1,\"succ\":2}", 0},
            {"w5-07-sparse-gap-ok", LP_META("3.1.0") "\n{\"in\":2,\"str\":{\"pre\":0,\"str\":\"foo\"}}\n{\"ie\":4,\"sort\":0}\n{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":4,\"isUnsafe\":false}}\n", 0},
            {"pol-hints-reg-u32max-ok", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"f\"}}\n{\"ie\":0,\"sort\":0}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":{\"regular\":4294967295},\"safety\":\"safe\",\"all\":[1]}}\n", 0},
            {"pol-hints-reg-2p32-rej", LP_META("3.1.0") "\n{\"in\":1,\"str\":{\"pre\":0,\"str\":\"f\"}}\n{\"ie\":0,\"sort\":0}\n{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":{\"regular\":4294967296},\"safety\":\"safe\",\"all\":[1]}}\n", 1},
            {"pol-bvar-max-ok", LP_META("3.1.0") "\n{\"ie\":0,\"bvar\":1048574}\n", 0},
            {"pol-bvar-over-rej", LP_META("3.1.0") "\n{\"ie\":0,\"bvar\":1048575}\n", 1},
            {"pol-natval-lead0-ok", LP_META("3.1.0") "\n{\"ie\":0,\"natVal\":\"00\"}\n{\"ie\":1,\"natVal\":\"000000000001\"}\n", 0},
            {"w5-10-ver-huge-minor-decline", LP_META("3.99999999999999999999.0") "\n", 2},
            {"w5-10-ver-huge-patch-decline", LP_META("3.1.99999999999999999999") "\n", 2},
        };
        for (size_t i = 0; i < sizeof w4_cases / sizeof w4_cases[0]; i++) {
            size_t len = strlen(w4_cases[i].data);
            char dummy = 0;
            FILE *mf = len ? fmemopen((void *)w4_cases[i].data, len, "rb")
                           : fmemopen(&dummy, 0u, "rb");
            ParsedStream mps;
            char merr[128] = {0};
            int mrc = mf ? parse_ndjson_fp(mf, &mps, merr, sizeof merr) : 3;
            if (mf) fclose(mf);
            ps_free(&mps);
            CHK(w4_cases[i].name, mrc == w4_cases[i].exp);
        }
        {
            /* stricter than the reference on names containing NUL (nu07 / nu10 / W5_01e) */
            const char *nul_doc = LP_META("3.1.0") "\n"
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"ax\\u0000a\"}}\n"
                "{\"ie\":0,\"sort\":0}\n"
                "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}\n";
            FILE *mf = fmemopen((void *)nul_doc, strlen(nul_doc), "rb");
            ParsedStream mps; char merr[128] = {0};
            int mrc = mf ? parse_ndjson_fp(mf, &mps, merr, sizeof merr) : 3;
            if (mf) fclose(mf);
            CHK("w5-01-name-nul-rej", mrc == 1);
            ps_free(&mps);
            const char *pnul_doc = LP_META("3.1.0") "\n"
                "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"a\\u0000b\"}}\n"
                "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"c\"}}\n";
            FILE *pf = fmemopen((void *)pnul_doc, strlen(pnul_doc), "rb");
            ParsedStream pps; char perr2[128] = {0};
            int prc2 = pf ? parse_ndjson_fp(pf, &pps, perr2, sizeof perr2) : 3;
            if (pf) fclose(pf);
            CHK("w5-01-prefix-nul-rej", prc2 == 1);
            ps_free(&pps);
        }
#undef LP_META
    }

#ifndef LEANP_COMPILED_ONLY
    if (test_ref) {
        tr_ctx *rc = tr_ctx_new();
        tr_state *rst = tr_state_new(rc);
        size_t rnrules = 0;
        tc_call_rule *rrules = lp_reference(rc, &rnrules);
        HostState rhs = {0};
        uint64_t rmax = TC_NAT_MAX_SIZE_DEFAULT;
        tc_call_provider rprovs[16];
        fill_ref_providers(rprovs, &rmax, &rhs);

        tr_term rnil = tr_const(rc, "nil");
        tr_term rtt = tr_const(rc, "tt"), rff = tr_const(rc, "ff");
        tr_term rpol[3] = {rff, rff, rtt};
        CHK("ref-init-policy", ref_admit(rst, rrules, rnrules, "cmd-init-policy", rpol, 3u, 20000u, rprovs, 16u, NULL) == TR_ADMITTED);

        tr_term rn_big100 = tr_encode_decimal(rc, "1267650600228229401496703205376", 31u);
        tr_term rn_big200 = tr_encode_decimal(rc, "1606938044258990275541962092341162602522202993782792835301376", 61u);
        tr_term rn_2p63   = tr_encode_u64(rc, UINT64_C(9223372036854775808));
        tr_term rn_2p64   = tr_encode_decimal(rc, "18446744073709551616", 20u);
        tr_term rn_2p64m1 = tr_encode_decimal(rc, "18446744073709551615", 20u);
        tr_term rn_2p64m2 = tr_encode_decimal(rc, "18446744073709551614", 20u);
        tr_term rn_2p128  = tr_encode_decimal(rc, "340282366920938463463374607431768211456", 39u);
        CHK("ref-bignat-kind-100", tr_term_kind(rc, rn_big100) == TR_BIGNAT);
        CHK("ref-bignat-kind-2p63", tr_term_kind(rc, rn_2p63) == TR_BIGNAT);
        CHK("ref-code-kind-max", tr_term_kind(rc, tr_encode_u64(rc, (uint64_t)INT64_MAX)) == TR_CODE);

        tr_term reTrue  = tr_mk2(rc, "Const", tr_mk_name2(rc, "Bool", "true"), rnil);
        tr_term reFalse = tr_mk2(rc, "Const", tr_mk_name2(rc, "Bool", "false"), rnil);
        tr_term reZero  = tr_mk2(rc, "Const", tr_mk_name2(rc, "Nat", "zero"), rnil);
        tr_term reSucc  = tr_mk2(rc, "Const", tr_mk_name2(rc, "Nat", "succ"), rnil);
        tr_term rn0 = tr_mk1(rc, "NatLit", tr_code(rc, 0));
        tr_term rn1 = tr_mk1(rc, "NatLit", tr_code(rc, 1));
        tr_term rn2 = tr_mk1(rc, "NatLit", tr_code(rc, 2));
        tr_term rn3 = tr_mk1(rc, "NatLit", tr_code(rc, 3));
        tr_term rn7 = tr_mk1(rc, "NatLit", tr_code(rc, 7));
        tr_term rn8 = tr_mk1(rc, "NatLit", tr_code(rc, 8));
        tr_term ru32 = tr_mk1(rc, "NatLit", tr_code(rc, INT64_C(1) << 32));
        tr_term rb100 = tr_mk1(rc, "NatLit", rn_big100);
        tr_term rb200 = tr_mk1(rc, "NatLit", rn_big200);
        tr_term r2p64 = tr_mk1(rc, "NatLit", rn_2p64);
        tr_term r2p64m1 = tr_mk1(rc, "NatLit", rn_2p64m1);
        tr_term r2p64m2 = tr_mk1(rc, "NatLit", rn_2p64m2);
        tr_term r2p128 = tr_mk1(rc, "NatLit", rn_2p128);
        #define RNB(op, x, y) tr_mk2(rc, "App", tr_mk2(rc, "App", tr_mk2(rc, "Const", tr_mk_name2(rc, "Nat", (op)), rnil), (x)), (y))
        #define RDEQ(x, y) (ref_call_defeq(rst, rrules, rnrules, (x), (y), rprovs, 16u) == TR_ADMITTED)
        #define RWHNF(x) ref_call_whnf(rst, rrules, rnrules, (x), rprovs, 16u, NULL)
        CHK("ref-nat-0-zero", RDEQ(rn0, reZero));
        CHK("ref-nat-succ", RDEQ(tr_mk2(rc, "App", reSucc, rn7), rn8));
        CHK("ref-nat-add", RDEQ(RNB("add", rn3, rn8), tr_mk1(rc, "NatLit", tr_code(rc, 11))));
        CHK("ref-nat-sub", RDEQ(RNB("sub", rn3, rn8), rn0));
        CHK("ref-nat-mul", RDEQ(RNB("mul", rn3, rn8), tr_mk1(rc, "NatLit", tr_code(rc, 24))));
        CHK("ref-nat-pow-0-0", RDEQ(RNB("pow", rn0, rn0), rn1));
        CHK("ref-nat-gcd-0-0", RDEQ(RNB("gcd", rn0, rn0), rn0));
        CHK("ref-nat-div-0", RDEQ(RNB("div", rn7, rn0), rn0));
        CHK("ref-nat-mod-0", RDEQ(RNB("mod", rn7, rn0), rn7));
        CHK("ref-nat-land", RDEQ(RNB("land", rn7, rn3), rn3));
        CHK("ref-nat-lor", RDEQ(RNB("lor", rn8, rn3), tr_mk1(rc, "NatLit", tr_code(rc, 11))));
        CHK("ref-nat-xor", RDEQ(RNB("xor", rn7, rn3), tr_mk1(rc, "NatLit", tr_code(rc, 4))));
        CHK("ref-nat-beq-t", RDEQ(RNB("beq", rn7, rn7), reTrue));
        CHK("ref-nat-beq-f", RDEQ(RNB("beq", rn7, rn8), reFalse));
        CHK("ref-nat-ble-t", RDEQ(RNB("ble", rn3, rn8), reTrue));
        CHK("ref-nat-ble-f", RDEQ(RNB("ble", rn8, rn3), reFalse));
        CHK("ref-nat-bignum-mul", RDEQ(RNB("mul", rb100, rb100), rb200));
        CHK("ref-nat-shl-0-huge", RDEQ(RNB("shiftLeft", rn0, rb100), rn0));
        CHK("ref-nat-shl-0-2p32", RDEQ(RNB("shiftLeft", rn0, ru32), rn0));
        CHK("ref-nat-shr-huge", RDEQ(RNB("shiftRight", rb200, rb100), rn0));
        CHK("ref-nat-shl-1-100", RDEQ(RNB("shiftLeft", rn1, tr_mk1(rc, "NatLit", tr_code(rc, 100))), rb100));
        CHK("ref-nat-pow-0-2p32-rej", RWHNF(RNB("pow", rn0, ru32)) == TR_REFUSED && !rhs.declined);
        CHK("ref-nat-pow-1-2p32-rej", RWHNF(RNB("pow", rn1, ru32)) == TR_REFUSED && !rhs.declined);
        CHK("ref-nat-shl-1-2p32-rej", RWHNF(RNB("shiftLeft", rn1, ru32)) == TR_REFUSED && !rhs.declined);

        rmax = 16u; fill_ref_providers(rprovs, &rmax, &rhs);
        CHK("ref-nat-mul-cap16-rej", RWHNF(RNB("mul", r2p64, r2p64)) == TR_REFUSED && !rhs.declined);
        CHK("ref-nat-sub-cap16-rej", RWHNF(RNB("sub", r2p128, rn0)) == TR_REFUSED && !rhs.declined);
        rmax = 24u; fill_ref_providers(rprovs, &rmax, &rhs);
        CHK("ref-nat-mul-cap24-ok", RDEQ(RNB("mul", r2p64, r2p64), r2p128));
        rmax = 8u; fill_ref_providers(rprovs, &rmax, &rhs);
        CHK("ref-nat-succ-cap8-rej", RWHNF(tr_mk2(rc, "App", reSucc, r2p64m1)) == TR_REFUSED && !rhs.declined);
        CHK("ref-nat-succ-cap8-ok", RDEQ(tr_mk2(rc, "App", reSucc, r2p64m2), r2p64m1));
        CHK("ref-nat-pow-cap8-rej", RWHNF(RNB("pow", rn2, rn2)) == TR_REFUSED && !rhs.declined);
        CHK("ref-nat-shl-cap8-rej", RWHNF(RNB("shiftLeft", rn1, rn1)) == TR_REFUSED && !rhs.declined);
        rmax = TC_NAT_MAX_SIZE_DEFAULT; fill_ref_providers(rprovs, &rmax, &rhs);

        rhs.declined = false;
        CHK("ref-dec-reduceBool",
            RWHNF(tr_mk2(rc, "App", tr_mk2(rc, "Const", tr_mk_name2(rc, "Lean", "reduceBool"), rnil), reTrue)) == TR_BUDGET_EXHAUSTED &&
            rhs.declined && strcmp(rhs.why, "dec-reduce-bool") == 0);
        rhs.declined = false;
        CHK("ref-dec-reduceNat",
            RWHNF(tr_mk2(rc, "App", tr_mk2(rc, "Const", tr_mk_name2(rc, "Lean", "reduceNat"), rnil), rn0)) == TR_BUDGET_EXHAUSTED &&
            rhs.declined && strcmp(rhs.why, "dec-reduce-nat") == 0);
        #undef RWHNF
        #undef RDEQ
        #undef RNB
        /* C6 & C8 direct ref-backend checks on check-recursors, rn-tail, recs-no-nested-const */
        {
            int j_rnt = lp_reference_judgment("rn-tail");
            int j_rnnc = lp_reference_judgment("recs-no-nested-const");
            int j_chkr = lp_reference_judgment("check-recursors");
            tr_term runit = tr_const(rc, "unit");
            tr_term rnone = tr_const(rc, "none");
            tr_term rprop = tr_mk1(rc, "Sort", tr_const(rc, "l-zero"));
            tr_term rtype0 = tr_mk1(rc, "Sort", tr_mk1(rc, "l-succ", tr_const(rc, "l-zero")));
            tr_term rtbl = tr_mk3(rc, "triple", rnil, rnil, rnil);
            tr_term rnNest = tr_mk2(rc, "nm-num", tr_mk_name2(rc, "_nested", "L"), tr_code(rc, 1));
            tr_term rNestC = tr_mk2(rc, "Const", rnNest, rnil);
            /* C8: under-applied rn-tail (none) must refuse */
            tr_term rnt_args[7] = {rnone, tr_code(rc, 1), rnil, rtbl, rprop, runit, rNestC};
            tc_call_report rep1 = tc_run_calls_with(rst, rrules, rnrules, (uint32_t)j_rnt,
                tr_app(rc, tr_symbol(rc, "arguments", 7u), rnt_args), NULL, 0u, 20000u, rprovs, 16u);
            CHK("ref-c8-rnt-underapp-rej", rep1.verdict == TR_REFUSED);
            tc_call_report_free(&rep1);
            /* C8: recs-no-nested-const refuses surviving _nested.* const in recursor type */
            tr_term rnU = tr_mk_name2(rc, "U", NULL);
            tr_term rnUmk = tr_mk_name2(rc, "U", "mk");
            tr_term rnUrec = tr_mk_name2(rc, "U", "rec");
            tr_term rUshp = tr_mk3(rc, "rshape", tr_mk2(rc, "cons", rnU, rnil),
                tr_mk2(rc, "pair", tr_code(rc, 0), tr_code(rc, 0)),
                tr_mk2(rc, "pair", tr_code(rc, 1), tr_code(rc, 1)));
            tr_term rBadNestRE = tr_mk3(rc, "rec-entry", tr_mk3(rc, "ihdr", rnUrec, rnil, rNestC),
                rUshp, tr_mk3(rc, "rbody", rnil, rff, rff));
            tr_term rnnc_a1[1] = {tr_mk2(rc, "cons", rBadNestRE, rnil)};
            tc_call_report rep2 = tc_run_calls_with(rst, rrules, rnrules, (uint32_t)j_rnnc,
                tr_app(rc, tr_symbol(rc, "arguments", 1u), rnnc_a1), NULL, 0u, 20000u, rprovs, 16u);
            CHK("ref-c8-nested-const-rej", rep2.verdict == TR_REFUSED);
            tc_call_report_free(&rep2);
            tr_term rCleanRE = tr_mk3(rc, "rec-entry", tr_mk3(rc, "ihdr", rnUrec, rnil, rprop),
                rUshp, tr_mk3(rc, "rbody", rnil, rff, rff));
            tr_term rnnc_a2[1] = {tr_mk2(rc, "cons", rCleanRE, rnil)};
            tc_call_report rep2ok = tc_run_calls_with(rst, rrules, rnrules, (uint32_t)j_rnnc,
                tr_app(rc, tr_symbol(rc, "arguments", 1u), rnnc_a2), NULL, 0u, 20000u, rprovs, 16u);
            CHK("ref-c8-clean-const-ok", rep2ok.verdict == TR_ADMITTED && rep2ok.nanswers > 0u);
            tc_call_report_free(&rep2ok);
            /* C6: check-recursors refuses ill-typed recursor type and ill-typed rec-rule RHS, accepts valid */
            tr_term rUC = tr_mk2(rc, "Const", rnU, rnil);
            tr_term rUmkC = tr_mk2(rc, "Const", rnUmk, rnil);
            tr_term rUIE = tr_mk3(rc, "ind-entry", tr_mk3(rc, "ihdr", rnU, rnil, rtype0),
                tr_mk3(rc, "ind-counts", tr_code(rc, 0), tr_code(rc, 0), tr_code(rc, 0)),
                tr_mk3(rc, "imeta", tr_mk2(rc, "cons", rnU, rnil), tr_mk2(rc, "cons", rnUmk, rnil),
                    tr_mk3(rc, "ind-flags", rff, rff, rff)));
            tr_term rUCE = tr_mk3(rc, "ctor-entry", tr_mk3(rc, "ihdr", rnUmk, rnil, rUC), rnU,
                tr_mk3(rc, "cinfo", tr_code(rc, 0), tr_mk2(rc, "pair", tr_code(rc, 0), tr_code(rc, 0)), rff));
            tr_term rMot = tr_mk2(rc, "Pi", rUC, tr_lam(rc, rprop));
            tr_term rMin = tr_mk2(rc, "App", tr_bvar(rc, 0), rUmkC);
            tr_term rOkTy = tr_mk2(rc, "Pi", rMot, tr_lam(rc,
                tr_mk2(rc, "Pi", rMin, tr_lam(rc,
                    tr_mk2(rc, "Pi", rUC, tr_lam(rc, tr_mk2(rc, "App", tr_bvar(rc, 2), tr_bvar(rc, 0))))))));
            tr_term rOkRhs = tr_mk2(rc, "Lam", rMot, tr_lam(rc,
                tr_mk2(rc, "Lam", rMin, tr_lam(rc, tr_bvar(rc, 0)))));
            tr_term rBadRhs = tr_mk2(rc, "Lam", rMot, tr_lam(rc,
                tr_mk2(rc, "Lam", rMin, tr_lam(rc, rprop))));
            tr_term rRsafe = tr_const(rc, "s-safe");
            tr_term rTs = tr_mk2(rc, "cons", rUIE, rnil);
            tr_term rCs = tr_mk2(rc, "cons", rUCE, rnil);
            tr_term rAll = tr_mk2(rc, "cons", rnU, rnil);
            tr_term rBadTyRE = tr_mk3(rc, "rec-entry", tr_mk3(rc, "ihdr", rnUrec, rnil, rUmkC),
                rUshp, tr_mk3(rc, "rbody", rnil, rff, rff));
            tr_term rBadRhsRE = tr_mk3(rc, "rec-entry", tr_mk3(rc, "ihdr", rnUrec, rnil, rOkTy),
                rUshp, tr_mk3(rc, "rbody", tr_mk2(rc, "cons",
                    tr_mk3(rc, "rec-rule", rnUmk, tr_code(rc, 0), rBadRhs), rnil), rff, rff));
            tr_term rOkRE = tr_mk3(rc, "rec-entry", tr_mk3(rc, "ihdr", rnUrec, rnil, rOkTy),
                rUshp, tr_mk3(rc, "rbody", tr_mk2(rc, "cons",
                    tr_mk3(rc, "rec-rule", rnUmk, tr_code(rc, 0), rOkRhs), rnil), rff, rff));
            tr_term c6a[6] = {rTs, rCs, tr_mk2(rc, "cons", rBadTyRE, rnil), rRsafe, rAll, tr_code(rc, 0)};
            tr_term c6b[6] = {rTs, rCs, tr_mk2(rc, "cons", rBadRhsRE, rnil), rRsafe, rAll, tr_code(rc, 0)};
            tr_term c6c[6] = {rTs, rCs, tr_mk2(rc, "cons", rOkRE, rnil), rRsafe, rAll, tr_code(rc, 0)};
            int j_csaf = lp_reference_judgment("cur-safety");
            tc_assumption saf_ctx = {
                .family = 1u,
                .judgment = (uint32_t)j_csaf,
                .input = tr_app(rc, tr_symbol(rc, "arguments", 1u), &runit),
                .output = tr_app(rc, tr_symbol(rc, "arguments", 1u), &rRsafe)
            };
            tc_call_report r6a = tc_run_calls_with(rst, rrules, rnrules, (uint32_t)j_chkr,
                tr_app(rc, tr_symbol(rc, "arguments", 6u), c6a), &saf_ctx, 1u, 200000u, rprovs, 16u);
            tc_call_report r6b = tc_run_calls_with(rst, rrules, rnrules, (uint32_t)j_chkr,
                tr_app(rc, tr_symbol(rc, "arguments", 6u), c6b), &saf_ctx, 1u, 200000u, rprovs, 16u);
            tc_call_report r6c = tc_run_calls_with(rst, rrules, rnrules, (uint32_t)j_chkr,
                tr_app(rc, tr_symbol(rc, "arguments", 6u), c6c), &saf_ctx, 1u, 200000u, rprovs, 16u);
            CHK("ref-c6-bad-rec-ty-rej", r6a.verdict == TR_REFUSED);
            CHK("ref-c6-bad-rr-rhs-rej", r6b.verdict == TR_REFUSED);
            CHK("ref-c6-valid-rec-ok", r6c.verdict == TR_ADMITTED && r6c.nanswers > 0u);
            tc_call_report_free(&r6a);
            tc_call_report_free(&r6b);
            tc_call_report_free(&r6c);
        }
        lp_reference_free(rrules, rnrules);
        tr_state_free(rst);
        tr_ctx_free(rc);
    }
#endif
    {
        char vbuf[128];
        const char raw_esc[] = "bad\x1b[2J\x07\\\x7f\xc2\x85\xe2\x80\xae\xff";
        lp_fmt_visible(vbuf, sizeof vbuf, raw_esc, sizeof raw_esc - 1u);
        CHK("diag-visible-escapes",
            strcmp(vbuf, "bad\\u001b[2J\\u0007\\\\\\u007f\\u0085\\u202e\\xff") == 0);
        const char raw_ok[] = "List.Perm.\xce\xb1";
        lp_fmt_visible(vbuf, sizeof vbuf, raw_ok, sizeof raw_ok - 1u);
        CHK("diag-visible-utf8-pass", strcmp(vbuf, raw_ok) == 0);
    }
    #undef CHK

    printf("unit_controls pass=%d fail=%d\n", pass, fail);
    return fail == 0 ? 0 : 1;
}

static int cmp_dbl(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return da < db ? -1 : da > db ? 1 : 0;
}

int main(int argc, char **argv) {
    const char *path = NULL;
    const char *mode = "compiled";
    RunCfg cfg = {false, false, false, NULL, LP_NAT_MAX_SIZE_DEFAULT, 0u};
    bool budget_explicit = false;
    int bench_iters = 1;
    bool run_ctrls = false;
    bool quiet = false;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--controls") == 0) run_ctrls = true;
        else if (strcmp(argv[i], "--allow-unsafe") == 0) cfg.allow_unsafe = true;
        else if (strcmp(argv[i], "--allow-partial") == 0) cfg.allow_partial = true;
        else if (strcmp(argv[i], "--quiet") == 0) quiet = true;
        else if (strcmp(argv[i], "--profile") == 0 && i + 1 < argc) {
            const char *p = argv[++i];
            if (strcmp(p, "open") == 0) cfg.standard_profile = false;
            else if (strcmp(p, "standard") == 0) cfg.standard_profile = true;
            else { fprintf(stderr, "unknown profile '%s'\n", p); return 3; }
        } else if (strcmp(argv[i], "--mode") == 0 && i + 1 < argc) {
            mode = argv[++i];
        } else if (strcmp(argv[i], "--root") == 0 && i + 1 < argc) {
            cfg.root = argv[++i];
        } else if ((strcmp(argv[i], "--work-budget") == 0 || strcmp(argv[i], "--max-steps") == 0) && i + 1 < argc) {
            cfg.work_budget = (size_t)strtoull(argv[++i], NULL, 10);
            budget_explicit = true;
        } else if (strcmp(argv[i], "--nat-max-bytes") == 0 && i + 1 < argc) {
            cfg.max_bytes = (uint64_t)strtoull(argv[++i], NULL, 10);
        } else if (strcmp(argv[i], "--bench-iters") == 0 && i + 1 < argc) {
            bench_iters = atoi(argv[++i]);
            if (bench_iters < 1) bench_iters = 1;
        } else if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            printf("usage: lean-paper-bench [FILE.ndjson] [--controls] [--mode compiled|ref|both]\n"
                   "       [--profile open|standard] [--allow-unsafe] [--allow-partial]\n"
                   "       [--root Name] [--work-budget N] [--nat-max-bytes N] [--bench-iters N] [--quiet]\n");
            return 0;
        } else if (argv[i][0] == '-') {
            fprintf(stderr, "unknown option '%s'\n", argv[i]); return 3;
        } else {
            path = argv[i];
        }
    }

    if (run_ctrls) {
        int crc = run_unit_controls(strcmp(mode, "ref") == 0 || strcmp(mode, "both") == 0);
        if (!path || crc != 0) return crc;
    }
    if (!path) {
        fprintf(stderr, "error: missing NDJSON file (or pass --controls)\n");
        return 3;
    }

    double t_start = now_ms();
    ParsedStream ps;
    char perr[256] = {0};
    int prc = parse_ndjson_file(path, &ps, perr, sizeof perr);
    double parse_ms = now_ms() - t_start;
    if (prc != 0) {
        if (!quiet) {
            const char *vs = prc == 1 ? "rejected" : prc == 2 ? "declined" : "fault";
            printf("verdict=%s stage=parse parse_ms=%.3f msg=", vs, parse_ms);
            lp_fprint_visible(stdout, perr);
            putchar('\n');
        }
        ps_free(&ps);
        return prc;
    }

    bool do_comp = strcmp(mode, "compiled") == 0 || strcmp(mode, "both") == 0;
    bool do_ref  = strcmp(mode, "ref") == 0 || strcmp(mode, "both") == 0;
    if (do_ref && !budget_explicit) cfg.work_budget = 50000000u;
    if (!do_comp && !do_ref) {
        fprintf(stderr, "unknown mode '%s'\n", mode);
        ps_free(&ps);
        return 3;
    }

    RunRes cres = {0}, rres = {0};
    double c_med_ms = 0.0, r_med_ms = 0.0;

    if (do_comp) {
        double *times = (double *)xmalloc((size_t)bench_iters * sizeof *times);
        for (int it = 0; it < bench_iters; it++) {
            cres = run_compiled_stream(&ps, &cfg, &times[it]);
        }
        qsort(times, (size_t)bench_iters, sizeof *times, cmp_dbl);
        c_med_ms = times[bench_iters / 2];
        free(times);
    }
    if (do_ref) {
#ifdef LEANP_COMPILED_ONLY
        fprintf(stderr, "built with -DLEANP_COMPILED_ONLY; ref mode unavailable\n");
        ps_free(&ps); return 3;
#else
        double *times = (double *)xmalloc((size_t)bench_iters * sizeof *times);
        for (int it = 0; it < bench_iters; it++) {
            rres = run_ref_stream(&ps, &cfg, &times[it]);
        }
        qsort(times, (size_t)bench_iters, sizeof *times, cmp_dbl);
        r_med_ms = times[bench_iters / 2];
        free(times);
#endif
    }

    int final_rc = do_comp ? cres.rc : rres.rc;
    if (do_comp && do_ref && cres.rc != rres.rc) {
        fprintf(stderr, "BACKEND DISAGREEMENT: compiled=%d (", cres.rc);
        lp_fprint_visible(stderr, cres.msg);
        fprintf(stderr, ") ref=%d (", rres.rc);
        lp_fprint_visible(stderr, rres.msg);
        fputs(")\n", stderr);
        ps_free(&ps);
        return 3;
    }

    if (!quiet) {
        const char *vs = final_rc == 0 ? "accepted" : final_rc == 1 ? "rejected"
                       : final_rc == 2 ? "declined" : "fault";
        double wall_ms = now_ms() - t_start;
        if (do_comp && do_ref) {
            printf("verdict=%s decls=%zu/%zu parse_ms=%.3f comp_inproc_ms=%.3f ref_inproc_ms=%.3f total_ms=%.3f nat_calls=%" PRIu64 " nat_guards=%" PRIu64,
                   vs, cres.decls_ok, ps.ndecls, parse_ms, c_med_ms, r_med_ms, wall_ms,
                   cres.nat_calls, cres.nat_guard_hits);
            if (cres.msg[0]) { fputs(" msg=", stdout); lp_fprint_visible(stdout, cres.msg); }
            putchar('\n');
        } else if (do_comp) {
            printf("verdict=%s mode=compiled decls=%zu/%zu parse_ms=%.3f inproc_check_ms=%.3f total_ms=%.3f nat_calls=%" PRIu64 " nat_guards=%" PRIu64,
                   vs, cres.decls_ok, ps.ndecls, parse_ms, c_med_ms, wall_ms,
                   cres.nat_calls, cres.nat_guard_hits);
            if (cres.msg[0]) { fputs(" msg=", stdout); lp_fprint_visible(stdout, cres.msg); }
            putchar('\n');
        } else {
            printf("verdict=%s mode=ref decls=%zu/%zu parse_ms=%.3f inproc_check_ms=%.3f total_ms=%.3f nat_calls=%" PRIu64 " nat_guards=%" PRIu64,
                   vs, rres.decls_ok, ps.ndecls, parse_ms, r_med_ms, wall_ms,
                   rres.nat_calls, rres.nat_guard_hits);
            if (rres.msg[0]) { fputs(" msg=", stdout); lp_fprint_visible(stdout, rres.msg); }
            putchar('\n');
        }
    }

    ps_free(&ps);
    return final_rc;
}
