/* lean_fast_explain.c - Explanations, canonical name display, root hashes,
 * transitive axiom collection, comparison head display, and runtime statistics
 * for the split-slab Lean kernel.
 *
 * Preserves the exact JSON schema, 64-bit FNV-1a display hashes, canonical
 * guillemet name quoting, and (LeanStats ...) format of lean_history.c. */
#define _GNU_SOURCE
#include "lean_fast.h"
#include "string_ops.h"
#include "unicode_category15.h"
#include "utf8.h"
#include "native/open_memstream_v1.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char FK_ANONYMOUS[] = "[anonymous]";

/* A character that shows as itself: no control or format character, no
 * unassigned one and no space but U+0020. */
static bool fk_printable(uint32_t scalar) {
    size_t low = 0, high = CETTA_UNICODE_CATEGORY15_RUNS;
    if (scalar < 0x7fu) return scalar >= ' ';
    while (high - low > 1u) {
        size_t mid = low + (high - low) / 2u;
        if (cetta_unicode_category15_starts[mid] <= scalar) low = mid;
        else high = mid;
    }
    const char *cat = cetta_unicode_category15_names[cetta_unicode_category15_values[low]];
    return cat[0] != 'C' && cat[0] != 'Z';
}

static bool fk_display_component(const FastKernel *k, FName id, CettaByteBuffer *out) {
    const FastName *fn = &k->names[id];
    char digits[32];
    if (fn->kind == FN_NUM) {
        uint64_t v = ((uint64_t)fn->len_hi << 32) | (uint64_t)fn->off;
        int n = snprintf(digits, sizeof digits, "%" PRIu64, v);
        return n > 0 && cetta_byte_buffer_append(out, digits, (size_t)n);
    }
    if (fn->kind == FN_BIGNUM) {
        return cetta_byte_buffer_append(out, fk_bytes_ptr(k, fn->off), fn->len_hi);
    }
    if (fn->kind != FN_STR) return false;
    const char *s = fk_bytes_ptr(k, fn->off);
    size_t n = fn->len_hi;
    uint32_t scalar = 0, bytes = 1;
    bool numeric = true;
    bool quote = (n == sizeof(FK_ANONYMOUS) - 1u && !memcmp(s, FK_ANONYMOUS, n));
    for (size_t i = 0; i < n; i += bytes) {
        if (!cetta_utf8_decode_one((const uint8_t *)s, n, i, &scalar, &bytes)) return false;
        numeric = numeric && scalar >= '0' && scalar <= '9';
        quote = quote || scalar == '.' || scalar == 0xABu || scalar == 0xBBu || !fk_printable(scalar);
    }
    if (!quote && !numeric) return cetta_byte_buffer_append(out, s, n);
    bool ok = cetta_byte_buffer_append(out, "\xC2\xAB", 2);
    for (size_t i = 0; ok && i < n; i += bytes) {
        ok = cetta_utf8_decode_one((const uint8_t *)s, n, i, &scalar, &bytes);
        if (ok && !fk_printable(scalar)) {
            int len = snprintf(digits, sizeof digits, "\\u{%" PRIx32 "}", scalar);
            ok = len > 0 && cetta_byte_buffer_append(out, digits, (size_t)len);
        } else {
            ok = ok &&
                 ((scalar != 0xBBu && scalar != '\\') || cetta_byte_buffer_append(out, s + i, bytes)) &&
                 cetta_byte_buffer_append(out, s + i, bytes);
        }
    }
    return ok && cetta_byte_buffer_append(out, "\xC2\xBB", 2);
}

char *fk_display_name(const FastKernel *k, FName x) {
    if (!x || x >= k->names_len) return NULL;
    if (x == FNAME_ANON) return strdup(FK_ANONYMOUS);
    size_t n = 0;
    for (FName it = x; it != FNAME_ANON; it = k->names[it].parent) {
        if (!it || it >= k->names_len) return NULL;
        uint8_t kind = k->names[it].kind;
        if (kind != FN_STR && kind != FN_NUM && kind != FN_BIGNUM) return NULL;
        ++n;
    }
    FName *comps = malloc(n * sizeof(*comps));
    if (!comps) return NULL;
    FName cur = x;
    for (size_t i = n; i > 0; --i) {
        comps[i - 1u] = cur;
        cur = k->names[cur].parent;
    }
    CettaByteBuffer res = {0};
    for (size_t i = 0; i < n; ++i) {
        if ((i && !cetta_byte_buffer_append_byte(&res, '.')) || !fk_display_component(k, comps[i], &res)) {
            cetta_byte_buffer_free(&res);
            break;
        }
    }
    free(comps);
    return res.bytes;
}

static bool fk_escaped(const char **at, CettaByteBuffer *out) {
    const char *s = *at;
    uint8_t bytes[4];
    uint32_t scalar = 0;
    if (*s == '\\') {
        *at = s + 1;
        return cetta_byte_buffer_append_byte(out, '\\');
    }
    if (strncmp(s, "u{", 2) || s[2] == '}') return false;
    for (s += 2; *s && *s != '}'; ++s) {
        int digit = (*s >= '0' && *s <= '9') ? *s - '0' :
                    (*s >= 'a' && *s <= 'f') ? *s - 'a' + 10 : -1;
        if (digit < 0 || scalar > 0x10ffffu) return false;
        scalar = 16u * scalar + (uint32_t)digit;
    }
    if (*s != '}') return false;
    *at = s + 1;
    return cetta_utf8_scalar_valid(scalar) &&
           cetta_byte_buffer_append(out, (const char *)bytes, cetta_utf8_encode(scalar, bytes));
}

static FName fk_dotted(FastKernel *k, const char *s) {
    FName name = FNAME_ANON;
    if (!strcmp(s, FK_ANONYMOUS)) return name;
    while (*s) {
        const char *begin = s;
        if (!strncmp(s, "\xC2\xAB", 2)) {
            CettaByteBuffer part = {0};
            bool ok = true, closed = false;
            s += 2;
            while (ok && *s) {
                if (!strncmp(s, "\xC2\xBB", 2)) {
                    s += 2;
                    if (strncmp(s, "\xC2\xBB", 2)) { closed = true; break; }
                }
                if (*s == '\\') {
                    ++s;
                    ok = fk_escaped(&s, &part);
                } else {
                    ok = cetta_byte_buffer_append_byte(&part, (uint8_t)*s++);
                }
            }
            if (!closed || !ok) { cetta_byte_buffer_free(&part); return FNAME_NONE; }
            name = fk_name_str(k, name, part.bytes ? part.bytes : "", part.len);
            cetta_byte_buffer_free(&part);
        } else {
            s += strcspn(s, ".");
            if (begin == s) return FNAME_NONE;
            size_t n = (size_t)(s - begin);
            if (strspn(begin, "0123456789") == n) {
                if (n > 1u && *begin == '0') return FNAME_NONE;
                name = fk_name_bignum(k, name, begin, n);
            } else {
                name = fk_name_str(k, name, begin, n);
            }
        }
        if (!name) return FNAME_NONE;
        if (*s && (*s++ != '.' || !*s)) return FNAME_NONE;
    }
    return name;
}

const FastDecl *fk_root_decl(FastKernel *k, const char *root) {
    FName x = (root && *root) ? fk_dotted(k, root) :
              (k->root_count ? k->roots[k->root_count - 1u] : FNAME_NONE);
    return x ? fk_find_decl(k, x) : NULL;
}

/* =========================================================================
 * Exact 64-bit FNV-1a display hashes matching lean_history.c
 * ========================================================================= */

static inline uint64_t fk_mix64(uint64_t a, uint64_t b) {
    return (a ^ b) * UINT64_C(1099511628211);
}

static uint64_t fk_bytes_hash64(uint64_t start, const char *s, size_t n) {
    const uint8_t *p = (const uint8_t *)s;
    for (size_t i = 0; i < n; ++i) start = fk_mix64(start, p[i]);
    return start;
}

static uint64_t fk_digits_low64(const char *s, size_t n) {
    uint64_t v = 0;
    for (size_t i = 0; i < n; ++i) v = 10u * v + (uint64_t)(unsigned char)(s[i] - '0');
    return v;
}

static uint64_t fk_big_low64(const CettaBigInteger *bi) {
    char *dec = cetta_big_text(bi);
    if (!dec) return 0;
    uint64_t v = fk_digits_low64(dec, strlen(dec));
    free(dec);
    return v;
}

typedef struct {
    uint64_t *nm_val;
    uint8_t  *nm_done;
    uint64_t *lv_val;
    uint8_t  *lv_done;
    uint64_t *ex_val[3];
    uint8_t  *ex_done[3];
    uint32_t  ex_len[3];
} FkHashMemo;

static bool fk_hash_memo_init(const FastKernel *k, FkHashMemo *m) {
    memset(m, 0, sizeof(*m));
    m->nm_val  = calloc(k->names_len, sizeof(uint64_t));
    m->nm_done = calloc(k->names_len, 1);
    m->lv_val  = calloc(k->levels_len, sizeof(uint64_t));
    m->lv_done = calloc(k->levels_len, 1);
    m->ex_len[0] = k->exp_len;
    m->ex_len[1] = k->pers_len;
    m->ex_len[2] = k->eph_len;
    if (!m->nm_val || !m->nm_done || !m->lv_val || !m->lv_done) return false;
    for (int s = 0; s < 3; ++s) {
        if (!m->ex_len[s]) continue;
        m->ex_val[s]  = calloc(m->ex_len[s], sizeof(uint64_t));
        m->ex_done[s] = calloc(m->ex_len[s], 1);
        if (!m->ex_val[s] || !m->ex_done[s]) return false;
    }
    return true;
}

static void fk_hash_memo_free(FkHashMemo *m) {
    free(m->nm_val);
    free(m->nm_done);
    free(m->lv_val);
    free(m->lv_done);
    for (int s = 0; s < 3; ++s) {
        free(m->ex_val[s]);
        free(m->ex_done[s]);
    }
    memset(m, 0, sizeof(*m));
}

static bool fk_push_u32(uint32_t **arr, size_t *len, size_t *cap, uint32_t v) {
    if (*len == *cap) {
        size_t ncap = *cap ? (*cap) * 2u : 64u;
        if (ncap > SIZE_MAX / sizeof(uint32_t)) return false;
        uint32_t *p = realloc(*arr, ncap * sizeof(uint32_t));
        if (!p) return false;
        *arr = p;
        *cap = ncap;
    }
    (*arr)[(*len)++] = v;
    return true;
}

static bool fk_hash_name(const FastKernel *k, FkHashMemo *m, FName x, uint64_t *out) {
    if (!x || x >= k->names_len) return false;
    if (m->nm_done[x]) { *out = m->nm_val[x]; return true; }
    uint32_t *st = NULL;
    size_t len = 0, cap = 0;
    bool ok = fk_push_u32(&st, &len, &cap, x);
    while (ok && len) {
        FName cur = st[len - 1u];
        if (m->nm_done[cur]) { --len; continue; }
        if (cur == FNAME_ANON) {
            m->nm_val[cur] = UINT64_C(14695981039346656037);
            m->nm_done[cur] = 1;
            --len;
            continue;
        }
        const FastName *fn = &k->names[cur];
        if (!fn->parent || fn->parent >= k->names_len) { ok = false; break; }
        if (!m->nm_done[fn->parent]) { ok = fk_push_u32(&st, &len, &cap, fn->parent); continue; }
        uint64_t ph = m->nm_val[fn->parent];
        uint64_t v = 0;
        if (fn->kind == FN_STR) {
            v = fk_bytes_hash64(fk_mix64(ph, 1u), fk_bytes_ptr(k, fn->off), fn->len_hi);
        } else if (fn->kind == FN_NUM) {
            uint64_t num = ((uint64_t)fn->len_hi << 32) | (uint64_t)fn->off;
            v = fk_mix64(fk_mix64(ph, 2u), num);
        } else if (fn->kind == FN_BIGNUM) {
            uint64_t low = fk_digits_low64(fk_bytes_ptr(k, fn->off), fn->len_hi);
            v = fk_mix64(fk_mix64(ph, 2u), low);
        } else {
            ok = false; break;
        }
        m->nm_val[cur] = v;
        m->nm_done[cur] = 1;
        --len;
    }
    free(st);
    if (ok) *out = m->nm_val[x];
    return ok;
}

static bool fk_hash_level(const FastKernel *k, FkHashMemo *m, FLevel u, uint64_t *out) {
    if (u >= k->levels_len) return false;
    if (m->lv_done[u]) { *out = m->lv_val[u]; return true; }
    uint32_t *st = NULL;
    size_t len = 0, cap = 0;
    bool ok = fk_push_u32(&st, &len, &cap, u);
    while (ok && len) {
        FLevel cur = st[len - 1u];
        if (m->lv_done[cur]) { --len; continue; }
        const FastLevel *lv = &k->levels[cur];
        uint64_t v = 0;
        switch ((FLevelTag)lv->tag) {
        case FL_ZERO:
            v = 0x11u;
            break;
        case FL_SUCC:
            if (!m->lv_done[lv->a]) { ok = fk_push_u32(&st, &len, &cap, lv->a); continue; }
            v = fk_mix64(0x22u, m->lv_val[lv->a]);
            break;
        case FL_MAX:
        case FL_IMAX: {
            size_t before = len;
            if (!m->lv_done[lv->a]) ok &= fk_push_u32(&st, &len, &cap, lv->a);
            if (!m->lv_done[lv->b]) ok &= fk_push_u32(&st, &len, &cap, lv->b);
            if (!ok || len != before) continue;
            v = fk_mix64(fk_mix64(lv->tag == FL_MAX ? 0x33u : 0x44u, m->lv_val[lv->a]), m->lv_val[lv->b]);
            break;
        }
        case FL_PARAM: {
            uint64_t nh = 0;
            if (!fk_hash_name(k, m, lv->a, &nh)) { ok = false; continue; }
            v = fk_mix64(0x55u, nh);
            break;
        }
        default:
            ok = false; continue;
        }
        m->lv_val[cur] = v;
        m->lv_done[cur] = 1;
        --len;
    }
    free(st);
    if (ok) *out = m->lv_val[u];
    return ok;
}

static inline int fk_expr_slab_slot(FExpr e, uint32_t *idx) {
    uint32_t s = e >> 30;
    *idx = e & FEXPR_IDX_MASK;
    return s >= 2u ? 2 : (int)s;
}

static bool fk_expr_is_done(const FkHashMemo *m, FExpr e) {
    uint32_t idx;
    int s = fk_expr_slab_slot(e, &idx);
    return idx < m->ex_len[s] && m->ex_done[s][idx];
}

static uint64_t fk_expr_get_hash(const FkHashMemo *m, FExpr e) {
    uint32_t idx;
    int s = fk_expr_slab_slot(e, &idx);
    return m->ex_val[s][idx];
}

static bool fk_hash_expr(const FastKernel *k, FkHashMemo *m, FExpr root, uint64_t *out) {
    if (!root) return false;
    uint32_t *st = NULL;
    size_t len = 0, cap = 0;
    bool ok = fk_push_u32(&st, &len, &cap, root);
    while (ok && len) {
        FExpr e = st[len - 1u];
        uint32_t idx;
        int s = fk_expr_slab_slot(e, &idx);
        if (idx >= m->ex_len[s]) { ok = false; break; }
        if (m->ex_done[s][idx]) { --len; continue; }
        const FastExpr *nd = fk_node(k, e);
        size_t before = len;
#define REQ_EXPR(t) do { FExpr _t = (t); if (!fk_expr_is_done(m, _t)) ok &= fk_push_u32(&st, &len, &cap, _t); } while (0)
        switch ((FExprTag)nd->tag) {
        case FE_BVAR: case FE_SORT: case FE_CONST: case FE_NAT: case FE_STR: case FE_BYTES:
            break;
        case FE_APP: case FE_LAM: case FE_PI:
            REQ_EXPR(nd->a);
            REQ_EXPR(nd->b);
            break;
        case FE_LET:
            REQ_EXPR(nd->a);
            REQ_EXPR(nd->b);
            REQ_EXPR(nd->extra);
            break;
        case FE_PROJ:
            REQ_EXPR(nd->extra);
            break;
        default:
            ok = false; break;
        }
#undef REQ_EXPR
        if (!ok || len != before) continue;
        uint64_t v = 0;
        switch ((FExprTag)nd->tag) {
        case FE_BVAR:
            v = fk_mix64(1u, nd->a);
            break;
        case FE_SORT: {
            uint64_t lh = 0;
            if (!fk_hash_level(k, m, nd->a, &lh)) { ok = false; continue; }
            v = fk_mix64(3u, lh);
            break;
        }
        case FE_CONST: {
            uint64_t nh = 0;
            if (!fk_hash_name(k, m, nd->a, &nh)) { ok = false; continue; }
            v = fk_mix64(4u, nh);
            FLevel ibuf;
            uint32_t uc = 0;
            const FLevel *us = fk_const_levels(k, nd, &ibuf, &uc);
            for (uint32_t j = 0; j < uc; ++j) {
                uint64_t lh = 0;
                if (!fk_hash_level(k, m, us[j], &lh)) { ok = false; break; }
                v = fk_mix64(v, lh);
            }
            if (!ok) continue;
            break;
        }
        case FE_APP:
            v = fk_mix64(fk_mix64(5u, fk_expr_get_hash(m, nd->a)), fk_expr_get_hash(m, nd->b));
            break;
        case FE_LAM:
        case FE_PI:
            v = fk_mix64(fk_mix64(nd->tag == FE_LAM ? 6u : 7u, fk_expr_get_hash(m, nd->a)),
                         fk_expr_get_hash(m, nd->b));
            break;
        case FE_LET:
            v = fk_mix64(fk_mix64(fk_mix64(8u, fk_expr_get_hash(m, nd->a)),
                                  fk_expr_get_hash(m, nd->b)),
                         fk_expr_get_hash(m, nd->extra));
            break;
        case FE_NAT: {
            uint64_t low = (nd->flags & FE_F_SMALL_NAT) ? (uint64_t)nd->a
                                                        : fk_big_low64(fk_big_ptr(k, nd->a));
            v = fk_mix64(9u, low);
            break;
        }
        case FE_STR:
            v = fk_bytes_hash64(10u, fk_bytes_ptr(k, nd->a), nd->b);
            break;
        case FE_BYTES:
            v = fk_bytes_hash64(12u, fk_bytes_ptr(k, nd->a), nd->b);
            break;
        case FE_PROJ: {
            uint64_t nh = 0;
            if (!fk_hash_name(k, m, nd->a, &nh)) { ok = false; continue; }
            v = fk_mix64(fk_mix64(fk_mix64(11u, nh), nd->b), fk_expr_get_hash(m, nd->extra));
            break;
        }
        default:
            ok = false; continue;
        }
        m->ex_val[s][idx] = v;
        m->ex_done[s][idx] = 1;
        --len;
    }
    free(st);
    if (ok) *out = fk_expr_get_hash(m, root);
    return ok;
}

bool fk_decl_hashes(const FastKernel *k, const FastDecl *d, uint64_t *type_h, uint64_t *val_h) {
    if (!d || !d->type) return false;
    FkHashMemo m;
    bool ok = fk_hash_memo_init(k, &m) &&
              fk_hash_expr(k, &m, d->type, type_h) &&
              (!d->value || fk_hash_expr(k, &m, d->value, val_h));
    if (ok && !d->value) *val_h = 0;
    fk_hash_memo_free(&m);
    return ok;
}

/* =========================================================================
 * Transitive axiom collection matching lean_history.c
 * ========================================================================= */

bool fk_collect_axioms(const FastKernel *k, const FastDecl *root,
                              char ***out_names, size_t *out_count) {
    *out_names = NULL;
    *out_count = 0;
    uint8_t *seen_nm = NULL, *seen_ex[3] = {NULL, NULL, NULL};
    uint32_t ex_len[3] = {k->exp_len, k->pers_len, k->eph_len};
    uint32_t *nm_st = NULL, *ex_st = NULL;
    size_t nm_len = 0, nm_cap = 0, ex_slen = 0, ex_scap = 0;
    bool ok = true;

    if (root) {
        seen_nm = calloc(k->names_len, 1);
        ok = (seen_nm != NULL);
        for (int s = 0; ok && s < 3; ++s) {
            if (ex_len[s]) {
                seen_ex[s] = calloc(ex_len[s], 1);
                if (!seen_ex[s]) ok = false;
            }
        }
        if (ok) ok = fk_push_u32(&nm_st, &nm_len, &nm_cap, root->name);

#define PUSH_NM(nm) do { \
    FName _n = (nm); \
    if (_n && _n < k->names_len && !seen_nm[_n]) { \
        seen_nm[_n] = 1; \
        ok &= fk_push_u32(&nm_st, &nm_len, &nm_cap, _n); \
    } \
} while (0)
#define PUSH_EX(ex) do { \
    FExpr _e = (ex); \
    if (_e) { \
        uint32_t _idx; int _s = fk_expr_slab_slot(_e, &_idx); \
        if (_idx < ex_len[_s] && !seen_ex[_s][_idx]) { \
            seen_ex[_s][_idx] = 1; \
            ok &= fk_push_u32(&ex_st, &ex_slen, &ex_scap, _e); \
        } \
    } \
} while (0)
        if (ok && root->name < k->names_len) seen_nm[root->name] = 1;
        while (ok && (nm_len || ex_slen)) {
            while (ok && nm_len) {
                FName nm = nm_st[--nm_len];
                const FastDecl *d = fk_find_decl(k, nm);
                if (!d) continue;
                PUSH_EX(d->type);
                PUSH_EX(d->value);
                for (uint32_t j = 0; j < d->ctors_count; ++j)
                    PUSH_NM(k->fn_pool[d->ctors_off + j]);
                for (uint32_t j = 0; j < d->rule_count; ++j) {
                    PUSH_NM(d->rules[j].constructor);
                    PUSH_EX(d->rules[j].value);
                }
            }
            while (ok && ex_slen) {
                FExpr e = ex_st[--ex_slen];
                const FastExpr *nd = fk_node(k, e);
                switch ((FExprTag)nd->tag) {
                case FE_CONST:
                    PUSH_NM(nd->a);
                    break;
                case FE_APP:
                case FE_LAM:
                case FE_PI:
                    PUSH_EX(nd->a);
                    PUSH_EX(nd->b);
                    break;
                case FE_LET:
                    PUSH_EX(nd->a);
                    PUSH_EX(nd->b);
                    PUSH_EX(nd->extra);
                    break;
                case FE_PROJ:
                    PUSH_NM(nd->a);
                    PUSH_EX(nd->extra);
                    break;
                case FE_STR:
                    PUSH_NM(k->n_string); PUSH_NM(k->n_string_of_list);
                    PUSH_NM(k->n_char);   PUSH_NM(k->n_char_of_nat);
                    PUSH_NM(k->n_list);   PUSH_NM(k->n_cons); PUSH_NM(k->n_nil);
                    /* fall through */
                case FE_BYTES:
                    if (nd->tag == FE_BYTES || (k->version && k->version->has_byte_arrays)) {
                        PUSH_NM(k->n_byte_array); PUSH_NM(k->n_array_of_list);
                        PUSH_NM(k->n_byte);       PUSH_NM(k->n_byte_of_nat);
                        PUSH_NM(k->n_list);       PUSH_NM(k->n_cons); PUSH_NM(k->n_nil);
                    }
                    /* fall through */
                case FE_NAT:
                    PUSH_NM(k->n_nat); PUSH_NM(k->n_nat_zero); PUSH_NM(k->n_nat_succ);
                    break;
                default:
                    break;
                }
            }
        }
#undef PUSH_NM
#undef PUSH_EX
    }

    size_t count = 0;
    for (uint32_t i = 0; ok && i < k->decl_count; ++i) {
        const FastDecl *d = &k->decls[i];
        if (d->kind == LD_AXIOM && (!root || (d->name < k->names_len && seen_nm[d->name])))
            ++count;
    }
    char **items = count ? calloc(count, sizeof(*items)) : NULL;
    if (count && !items) ok = false;
    size_t written = 0;
    for (uint32_t i = 0; ok && i < k->decl_count && written < count; ++i) {
        const FastDecl *d = &k->decls[i];
        if (d->kind == LD_AXIOM && (!root || (d->name < k->names_len && seen_nm[d->name]))) {
            items[written] = fk_display_name(k, d->name);
            ok = (items[written++] != NULL);
        }
    }
    free(nm_st);
    free(ex_st);
    free(seen_nm);
    for (int s = 0; s < 3; ++s) free(seen_ex[s]);
    if (!ok) {
        for (size_t i = 0; i < written; ++i) free(items[i]);
        free(items);
        return false;
    }
    *out_names = items;
    *out_count = count;
    return true;
}

/* =========================================================================
 * JSON & (LeanStats ...) output matching lean_history.c
 * ========================================================================= */

static void fk_json_text(FILE *f, const char *s) {
    if (!s) { fputs("null", f); return; }
    fputc('"', f);
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p < 32u) fprintf(f, "\\u%04x", (unsigned)*p);
        else {
            if (*p == '"' || *p == '\\') fputc('\\', f);
            fputc(*p, f);
        }
    }
    fputc('"', f);
}

static void fk_json_name(FILE *f, const FastKernel *k, FName x) {
    char *name = fk_display_name(k, x);
    fk_json_text(f, name);
    free(name);
}

static void fk_comparison_head(FILE *f, const FastKernel *k, FExpr x) {
    uint32_t n = 0;
    FExpr cur = x;
    while (cur) {
        const FastExpr *nd = fk_node(k, cur);
        if (nd->tag != FE_APP) break;
        cur = nd->a;
        ++n;
    }
    const FastExpr *nd = cur ? fk_node(k, cur) : NULL;
    fputc('{', f);
    if (!nd) {
        fputs("\"form\":\"term\"", f);
    } else {
        switch ((FExprTag)nd->tag) {
        case FE_CONST:
            fputs("\"constant\":", f);
            fk_json_name(f, k, nd->a);
            break;
        case FE_BVAR:
        case FE_FVAR:
            fprintf(f, "\"local\":%" PRIu32, nd->a);
            break;
        case FE_SORT: {
            FLevel lv = nd->a;
            uint32_t level = 0;
            while (lv < k->levels_len && k->levels[lv].tag == FL_SUCC) {
                lv = k->levels[lv].a;
                ++level;
            }
            if (lv == 0u) fprintf(f, "\"sort\":%" PRIu32, level);
            else fputs("\"sort\":\"symbolic\"", f);
            break;
        }
        case FE_NAT:
            fputs("\"nat\":\"", f);
            if (nd->flags & FE_F_SMALL_NAT) {
                fprintf(f, "%" PRIu32, nd->a);
            } else {
                char *dec = cetta_big_text(fk_big_ptr(k, nd->a));
                if (dec) { fputs(dec, f); free(dec); }
            }
            fputc('"', f);
            break;
        case FE_PROJ:
            fputs("\"family\":", f);
            fk_json_name(f, k, nd->a);
            fprintf(f, ",\"field\":%" PRIu32, nd->b);
            break;
        case FE_PI:
            fputs("\"form\":\"forall\"", f);
            break;
        case FE_LAM:
            fputs("\"form\":\"lambda\"", f);
            break;
        default:
            fputs("\"form\":\"term\"", f);
            break;
        }
    }
    if (n) fprintf(f, ",\"arguments\":%" PRIu32, n);
    fputc('}', f);
}

void fk_print_stats(FILE *f, const FastKernel *k) {
    size_t live = (size_t)k->exp_len + (size_t)k->pers_len + (size_t)k->eph_len;
    size_t peak = k->stats.peak_terms > live ? k->stats.peak_terms : live;
    fprintf(f, "(LeanStats declarations=%zu proofs=%" PRIu64 " work=%" PRIu64 " terms=%zu"
            " peak_terms=%zu collections=%zu max_block_proofs=%" PRIu64 " max_proofs_line=%zu"
            " max_block_work=%" PRIu64 " max_work_line=%zu max_work_name=",
            k->checked, fk_proof_steps(k), k->work, live, peak, (size_t)0,
            k->stats.max_proofs, k->stats.max_proofs_line,
            k->stats.max_work, k->stats.max_work_line);
    fk_json_name(f, k, k->stats.max_work_name);
    fputs(")\n", f);
}

char *fk_explain_json(FastKernel *k, const char *root, bool last_input, LeanVerdict *status) {
    static const char *const names[] = {"accepted", "rejected", "declined", "fault", "resource"};
    LeanVerdict verdict = last_input ? k->status : LEAN_ACCEPT;
    const char *reason = last_input ? k->reason : NULL;
    uint64_t type_h = 0, proof_h = 0;
    size_t naxioms = 0;
    char **axioms = NULL, *label = NULL;
    const FastDecl *d = NULL;

    if (verdict == LEAN_ACCEPT) {
        d = fk_root_decl(k, root);
        if (!d && root && *root) {
            verdict = LEAN_FAULT;
            reason = "requested root absent";
        } else if (d && (!(label = fk_display_name(k, d->name)) ||
                         !fk_decl_hashes(k, d, &type_h, &proof_h) ||
                         !fk_collect_axioms(k, d, &axioms, &naxioms))) {
            verdict = LEAN_RESOURCE;
            reason = "declaration observations";
        }
    }

    char *text = NULL;
    size_t length = 0;
    FILE *f = cetta_open_memstream_v1(&text, &length, NULL);
    if (f) {
        fprintf(f, "{\"verdict\":\"%s\",\"line\":%zu,\"checked\":%zu,\"proofs\":%" PRIu64
                ",\"reason\":", names[verdict], k->line, k->checked, fk_proof_steps(k));
        fk_json_text(f, reason ? reason : "checked");
        if (last_input && verdict && k->attempted_name) {
            fputs(",\"attempted\":", f);
            fk_json_name(f, k, k->attempted_name);
        }
        if (last_input && verdict == LEAN_REFUSE && k->diag_lhs && k->diag_rhs) {
            fputs(",\"comparison_heads\":[", f);
            fk_comparison_head(f, k, k->diag_lhs);
            fputc(',', f);
            fk_comparison_head(f, k, k->diag_rhs);
            fputc(']', f);
        }
        if (last_input && *k->digest) fprintf(f, ",\"input_sha256\":\"%s\"", k->digest);
        fputs(",\"root\":", f);
        fk_json_text(f, label);
        fputs(",\"root_type_hash\":", f);
        if (d && !verdict) fprintf(f, "\"%016" PRIx64 "\"", type_h); else fputs("null", f);
        fputs(",\"root_proof_hash\":", f);
        if (d && d->value && !verdict) fprintf(f, "\"%016" PRIx64 "\"", proof_h); else fputs("null", f);
        fprintf(f, ",\"decl_count\":%zu,\"work\":%" PRIu64 ",\"elapsed_ms\":%.3f,\"axioms\":[",
                (size_t)k->root_count, k->work, k->stats.total_ms);
        bool has_sorry = false, has_trust = false;
        for (size_t i = 0; i < naxioms; ++i) {
            has_sorry |= !strcmp(axioms[i], "sorryAx");
            has_trust |= !strcmp(axioms[i], "Lean.trustCompiler");
            if (i) fputc(',', f);
            fk_json_text(f, axioms[i]);
        }
        fprintf(f, "],\"has_sorryAx\":%s,\"has_trustCompiler\":%s}",
                has_sorry ? "true" : "false", has_trust ? "true" : "false");
        bool error = ferror(f);
        if (fclose(f) || error) { free(text); text = NULL; }
    }
    free(label);
    for (size_t i = 0; i < naxioms; ++i) free(axioms[i]);
    free(axioms);
    *status = text ? verdict : LEAN_RESOURCE;
    return text;
}
