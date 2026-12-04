/* lean_ndjson_facts.c - Shared strict RFC-8259 streaming lean4export NDJSON v3.1.0
 * decoder producing tcalc_ref terms matching TCalcSpec.LeanRules.Encoding 1-for-1.
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif

#include "lean_ndjson_facts.h"

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void *xrealloc(void *p, size_t n) {
  void *q = realloc(p, n ? n : 1);
  if (!q) { fputs("lean_ndjson_facts: out of memory\n", stderr); abort(); }
  return q;
}

static void set_err(char *dst, size_t cap, const char *msg) {
  if (dst && cap) snprintf(dst, cap, "%s", msg ? msg : "");
}

/* ── FIPS 180-4 SHA-256 ───────────────────────────────────────────────────── */

static const uint32_t SHA_K[64] = {
  0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
  0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
  0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
  0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
  0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
  0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
  0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
  0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffau,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); }

static void sha_block(nd_sha256 *s, const uint8_t b[64]) {
  uint32_t w[64];
  for (int i = 0; i < 16; ++i)
    w[i] = ((uint32_t)b[4*i]<<24) | ((uint32_t)b[4*i+1]<<16) | ((uint32_t)b[4*i+2]<<8) | (uint32_t)b[4*i+3];
  for (int i = 16; i < 64; ++i) {
    uint32_t s0 = rotr32(w[i-15],7) ^ rotr32(w[i-15],18) ^ (w[i-15]>>3);
    uint32_t s1 = rotr32(w[i-2],17) ^ rotr32(w[i-2],19) ^ (w[i-2]>>10);
    w[i] = w[i-16] + s0 + w[i-7] + s1;
  }
  uint32_t a=s->h[0],bb=s->h[1],c=s->h[2],d=s->h[3],e=s->h[4],f=s->h[5],g=s->h[6],hh=s->h[7];
  for (int i = 0; i < 64; ++i) {
    uint32_t S1 = rotr32(e,6) ^ rotr32(e,11) ^ rotr32(e,25);
    uint32_t ch = (e & f) ^ ((~e) & g);
    uint32_t t1 = hh + S1 + ch + SHA_K[i] + w[i];
    uint32_t S0 = rotr32(a,2) ^ rotr32(a,13) ^ rotr32(a,22);
    uint32_t maj = (a & bb) ^ (a & c) ^ (bb & c);
    uint32_t t2 = S0 + maj;
    hh=g; g=f; f=e; e=d+t1; d=c; c=bb; bb=a; a=t1+t2;
  }
  s->h[0]+=a; s->h[1]+=bb; s->h[2]+=c; s->h[3]+=d;
  s->h[4]+=e; s->h[5]+=f; s->h[6]+=g; s->h[7]+=hh;
}

void nd_sha256_init(nd_sha256 *s) {
  s->h[0]=0x6a09e667u; s->h[1]=0xbb67ae85u; s->h[2]=0x3c6ef372u; s->h[3]=0xa54ff53au;
  s->h[4]=0x510e527fu; s->h[5]=0x9b05688cu; s->h[6]=0x1f83d9abu; s->h[7]=0x5be0cd19u;
  s->buf_len = 0; s->total_len = 0;
}

void nd_sha256_update(nd_sha256 *s, const uint8_t *data, size_t len) {
  s->total_len += len;
  size_t off = 0;
  if (s->buf_len > 0) {
    size_t take = 64u - s->buf_len;
    if (take > len) take = len;
    memcpy(s->buf + s->buf_len, data, take);
    s->buf_len += (uint32_t)take;
    off += take;
    if (s->buf_len == 64u) { sha_block(s, s->buf); s->buf_len = 0; }
  }
  while (off + 64u <= len) { sha_block(s, data + off); off += 64u; }
  if (off < len) {
    memcpy(s->buf, data + off, len - off);
    s->buf_len = (uint32_t)(len - off);
  }
}

void nd_sha256_final_hex(const nd_sha256 *s_in, char out[65]) {
  nd_sha256 s = *s_in;
  uint64_t bits = s.total_len * 8u;
  uint8_t pad = 0x80u;
  nd_sha256_update(&s, &pad, 1u);
  uint8_t z = 0u;
  while (s.buf_len != 56u) nd_sha256_update(&s, &z, 1u);
  uint8_t lb[8];
  for (int i = 0; i < 8; ++i) lb[i] = (uint8_t)(bits >> (56 - 8*i));
  nd_sha256_update(&s, lb, 8u);
  static const char HEX[] = "0123456789abcdef";
  for (int i = 0; i < 8; ++i)
    for (int j = 0; j < 8; ++j)
      out[i*8 + j] = HEX[(s.h[i] >> (28 - 4*j)) & 0xfu];
  out[64] = '\0';
}

/* ── Term Encoding Helpers (exact mirror of TCalcSpec.LeanRules.Encoding) ── */

typedef struct {
  uint32_t bn_z, bn_0, bn_1;
  uint32_t b_false, b_true;
  uint32_t nil, cons;
  uint32_t nm_anon, nm_str, nm_num;
  uint32_t lvl_zero, lvl_succ, lvl_max, lvl_imax, lvl_param;
  uint32_t bi_def, bi_imp, bi_simp, bi_inst;
  uint32_t s_safe, s_unsafe, s_partial;
  uint32_t qk_type, qk_ctor, qk_lift, qk_ind;
  uint32_t h_opaque, h_abbrev, h_reg;
  uint32_t e_fvar, e_sort, e_const, e_app, e_lam, e_forall, e_let, e_nat, e_str, e_proj;
  uint32_t rec_rule, ind_type, ind_ctor, ind_rec;
  uint32_t decl_axiom, decl_def, decl_thm, decl_opaque, decl_quot, decl_ind;
} nd_syms;

static void init_syms(tr_ctx *c, nd_syms *s) {
  s->bn_z       = tr_symbol(c, "bn_z", 0);
  s->bn_0       = tr_symbol(c, "bn_0", 1);
  s->bn_1       = tr_symbol(c, "bn_1", 1);
  s->b_false    = tr_symbol(c, "b_false", 0);
  s->b_true     = tr_symbol(c, "b_true", 0);
  s->nil        = tr_symbol(c, "nil", 0);
  s->cons       = tr_symbol(c, "cons", 2);
  s->nm_anon    = tr_symbol(c, "nm_anon", 0);
  s->nm_str     = tr_symbol(c, "nm_str", 2);
  s->nm_num     = tr_symbol(c, "nm_num", 2);
  s->lvl_zero   = tr_symbol(c, "lvl_zero", 0);
  s->lvl_succ   = tr_symbol(c, "lvl_succ", 1);
  s->lvl_max    = tr_symbol(c, "lvl_max", 2);
  s->lvl_imax   = tr_symbol(c, "lvl_imax", 2);
  s->lvl_param  = tr_symbol(c, "lvl_param", 1);
  s->bi_def     = tr_symbol(c, "bi_def", 0);
  s->bi_imp     = tr_symbol(c, "bi_imp", 0);
  s->bi_simp    = tr_symbol(c, "bi_simp", 0);
  s->bi_inst    = tr_symbol(c, "bi_inst", 0);
  s->s_safe     = tr_symbol(c, "s_safe", 0);
  s->s_unsafe   = tr_symbol(c, "s_unsafe", 0);
  s->s_partial  = tr_symbol(c, "s_partial", 0);
  s->qk_type    = tr_symbol(c, "qk_type", 0);
  s->qk_ctor    = tr_symbol(c, "qk_ctor", 0);
  s->qk_lift    = tr_symbol(c, "qk_lift", 0);
  s->qk_ind     = tr_symbol(c, "qk_ind", 0);
  s->h_opaque   = tr_symbol(c, "h_opaque", 0);
  s->h_abbrev   = tr_symbol(c, "h_abbrev", 0);
  s->h_reg      = tr_symbol(c, "h_reg", 1);
  s->e_fvar     = tr_symbol(c, "e_fvar", 1);
  s->e_sort     = tr_symbol(c, "e_sort", 1);
  s->e_const    = tr_symbol(c, "e_const", 2);
  s->e_app      = tr_symbol(c, "e_app", 2);
  s->e_lam      = tr_symbol(c, "e_lam", 4);
  s->e_forall   = tr_symbol(c, "e_forall", 4);
  s->e_let      = tr_symbol(c, "e_let", 5);
  s->e_nat      = tr_symbol(c, "e_nat", 1);
  s->e_str      = tr_symbol(c, "e_str", 1);
  s->e_proj     = tr_symbol(c, "e_proj", 3);
  s->rec_rule   = tr_symbol(c, "rec_rule", 3);
  s->ind_type   = tr_symbol(c, "ind_type", 9);
  s->ind_ctor   = tr_symbol(c, "ind_ctor", 8);
  s->ind_rec    = tr_symbol(c, "ind_rec", 11);
  s->decl_axiom = tr_symbol(c, "decl_axiom", 4);
  s->decl_def   = tr_symbol(c, "decl_def", 6);
  s->decl_thm   = tr_symbol(c, "decl_thm", 4);
  s->decl_opaque= tr_symbol(c, "decl_opaque", 5);
  s->decl_quot  = tr_symbol(c, "decl_quot", 4);
  s->decl_ind   = tr_symbol(c, "decl_ind", 3);
}

static tr_term mk0(tr_ctx *c, uint32_t sym) { return tr_app(c, sym, NULL); }
static tr_term mk1(tr_ctx *c, uint32_t sym, tr_term a) { return tr_app(c, sym, &a); }
static tr_term mk2(tr_ctx *c, uint32_t sym, tr_term a, tr_term b) {
  tr_term xs[2] = {a, b}; return tr_app(c, sym, xs);
}
static tr_term mk3(tr_ctx *c, uint32_t sym, tr_term a, tr_term b, tr_term d) {
  tr_term xs[3] = {a, b, d}; return tr_app(c, sym, xs);
}
static tr_term mk4(tr_ctx *c, uint32_t sym, tr_term a, tr_term b, tr_term d, tr_term e) {
  tr_term xs[4] = {a, b, d, e}; return tr_app(c, sym, xs);
}
static tr_term mk5(tr_ctx *c, uint32_t sym, tr_term a, tr_term b, tr_term d, tr_term e, tr_term f) {
  tr_term xs[5] = {a, b, d, e, f}; return tr_app(c, sym, xs);
}
static tr_term mk6(tr_ctx *c, uint32_t sym, tr_term a, tr_term b, tr_term d, tr_term e, tr_term f, tr_term g) {
  tr_term xs[6] = {a, b, d, e, f, g}; return tr_app(c, sym, xs);
}

static tr_term enc_list_terms(tr_ctx *c, const nd_syms *s, const tr_term *xs, size_t n) {
  tr_term cur = mk0(c, s->nil);
  for (size_t i = n; i-- > 0;) cur = mk2(c, s->cons, xs[i], cur);
  return cur;
}

tr_term nd_encode_u64_bn(tr_ctx *c, uint64_t v) {
  uint32_t bn_z = tr_symbol(c, "bn_z", 0);
  uint32_t bn_0 = tr_symbol(c, "bn_0", 1);
  uint32_t bn_1 = tr_symbol(c, "bn_1", 1);
  if (v == 0u) return mk0(c, bn_z);
  uint8_t bits[64];
  int nb = 0;
  while (v > 0u) {
    bits[nb++] = (uint8_t)(v & 1u);
    v >>= 1u;
  }
  tr_term cur = mk0(c, bn_z);
  for (int i = nb - 1; i >= 0; --i)
    cur = mk1(c, bits[i] ? bn_1 : bn_0, cur);
  return cur;
}

tr_term nd_encode_decimal_bn(tr_ctx *c, const char *dec, size_t len) {
  if (!dec || len == 0) return TR_NONE;
  for (size_t i = 0; i < len; ++i)
    if (dec[i] < '0' || dec[i] > '9') return TR_NONE;
  /* Fast path for <= 18 digits */
  if (len <= 18u) {
    uint64_t v = 0;
    for (size_t i = 0; i < len; ++i) v = v * 10u + (uint64_t)(dec[i] - '0');
    return nd_encode_u64_bn(c, v);
  }
  /* Arbitrary-precision decimal -> base-2^32 limbs -> canonical binary Nat */
  uint32_t *limbs = NULL;
  size_t nlimbs = 0, cap = 0;
  for (size_t i = 0; i < len; ++i) {
    uint64_t carry = (uint64_t)(dec[i] - '0');
    for (size_t k = 0; k < nlimbs; ++k) {
      uint64_t prod = (uint64_t)limbs[k] * 10u + carry;
      limbs[k] = (uint32_t)(prod & 0xffffffffu);
      carry = prod >> 32u;
    }
    if (carry) {
      if (nlimbs >= cap) { cap = cap ? cap * 2 : 8; limbs = (uint32_t *)xrealloc(limbs, cap * sizeof *limbs); }
      limbs[nlimbs++] = (uint32_t)carry;
    }
  }
  while (nlimbs > 0 && limbs[nlimbs - 1] == 0u) nlimbs--;
  uint32_t bn_z = tr_symbol(c, "bn_z", 0);
  uint32_t bn_0 = tr_symbol(c, "bn_0", 1);
  uint32_t bn_1 = tr_symbol(c, "bn_1", 1);
  if (nlimbs == 0) { free(limbs); return mk0(c, bn_z); }

  /* Build from MSB down to LSB so top-most bit is innermost under bn_z */
  tr_term cur = mk0(c, bn_z);
  bool started = false;
  for (size_t k = nlimbs; k-- > 0;) {
    for (int b = 31; b >= 0; --b) {
      uint32_t bit = (limbs[k] >> b) & 1u;
      if (!started) {
        if (!bit) continue;
        started = true;
      }
      cur = mk1(c, bit ? bn_1 : bn_0, cur);
    }
  }
  free(limbs);
  return cur;
}

static tr_term encode_utf8_charlist(tr_ctx *c, const nd_syms *s, const char *bytes, size_t len, bool *ok) {
  *ok = true;
  tr_term *chars = NULL;
  size_t nchars = 0, cap = 0;
  size_t i = 0;
  while (i < len) {
    uint8_t b0 = (uint8_t)bytes[i];
    uint32_t cp = 0;
    if (b0 < 0x80u) {
      cp = b0; i += 1;
    } else if ((b0 & 0xe0u) == 0xc0u) {
      if (i + 1 >= len || (((uint8_t)bytes[i+1]) & 0xc0u) != 0x80u) { *ok = false; break; }
      cp = ((uint32_t)(b0 & 0x1fu) << 6) | ((uint32_t)bytes[i+1] & 0x3fu);
      if (cp < 0x80u) { *ok = false; break; }
      i += 2;
    } else if ((b0 & 0xf0u) == 0xe0u) {
      if (i + 2 >= len || (((uint8_t)bytes[i+1]) & 0xc0u) != 0x80u ||
          (((uint8_t)bytes[i+2]) & 0xc0u) != 0x80u) { *ok = false; break; }
      cp = ((uint32_t)(b0 & 0x0fu) << 12) | (((uint32_t)bytes[i+1] & 0x3fu) << 6) | ((uint32_t)bytes[i+2] & 0x3fu);
      if (cp < 0x800u || (cp >= 0xd800u && cp <= 0xdfffu)) { *ok = false; break; }
      i += 3;
    } else if ((b0 & 0xf8u) == 0xf0u) {
      if (i + 3 >= len || (((uint8_t)bytes[i+1]) & 0xc0u) != 0x80u ||
          (((uint8_t)bytes[i+2]) & 0xc0u) != 0x80u ||
          (((uint8_t)bytes[i+3]) & 0xc0u) != 0x80u) { *ok = false; break; }
      cp = ((uint32_t)(b0 & 0x07u) << 18) | (((uint32_t)bytes[i+1] & 0x3fu) << 12) |
           (((uint32_t)bytes[i+2] & 0x3fu) << 6) | ((uint32_t)bytes[i+3] & 0x3fu);
      if (cp < 0x10000u || cp > 0x10ffffu) { *ok = false; break; }
      i += 4;
    } else {
      *ok = false; break;
    }
    if (nchars >= cap) { cap = cap ? cap * 2 : 16; chars = (tr_term *)xrealloc(chars, cap * sizeof *chars); }
    chars[nchars++] = nd_encode_u64_bn(c, cp);
  }
  tr_term res = *ok ? enc_list_terms(c, s, chars, nchars) : TR_NONE;
  free(chars);
  return res;
}

tr_term nd_encode_dotted_name(tr_ctx *c, const char *name) {
  nd_syms s; init_syms(c, &s);
  tr_term cur = mk0(c, s.nm_anon);
  if (!name || !name[0]) return cur;
  char *buf = (char *)xrealloc(NULL, strlen(name) + 1);
  size_t blen = 0;
  bool quoted = false;
  const unsigned char *p = (const unsigned char *)name;
  for (;;) {
    bool is_end = (*p == '\0');
    bool is_lguil = (!is_end && p[0] == 0xc2u && p[1] == 0xabu);
    bool is_rguil = (!is_end && p[0] == 0xc2u && p[1] == 0xbbu);
    if (is_lguil) { quoted = true; p += 2; continue; }
    if (is_rguil) { quoted = false; p += 2; continue; }
    if (is_end || (*p == '.' && !quoted)) {
      if (blen > 0) {
        buf[blen] = '\0';
        bool all_digits = true;
        for (size_t k = 0; k < blen; ++k) if (buf[k] < '0' || buf[k] > '9') { all_digits = false; break; }
        if (all_digits) {
          tr_term bn = nd_encode_decimal_bn(c, buf, blen);
          cur = mk2(c, s.nm_num, cur, bn);
        } else {
          cur = mk2(c, s.nm_str, cur, tr_string(c, buf, blen));
        }
        blen = 0;
      }
      if (is_end) break;
      p++;
      continue;
    }
    buf[blen++] = (char)*p++;
  }
  free(buf);
  return cur;
}

static uint64_t fnv_mix(uint64_t h, uint64_t x) {
  return (h ^ x) * 1099511628211ULL;
}

/* Receipt hashes take the low word. Validate every remaining digit even
 * after its place value has wrapped to zero. */
static bool bn_to_u64(const tr_ctx *c, tr_term t, uint64_t *out) {
  uint64_t value = 0, place = 1;
  while (tr_term_kind(c, t) == TR_APP) {
    const char *name = tr_symbol_name(c, tr_term_symbol(c, t));
    if (strcmp(name, "bn_z") == 0) {
      *out = value;
      return true;
    }
    if (strcmp(name, "bn_1") == 0) value |= place;
    else if (strcmp(name, "bn_0") != 0) return false;
    place <<= 1;
    t = tr_term_arg(c, t, 0);
  }
  return false;
}

static void fmt_name_rec(const tr_ctx *c, tr_term t, char **buf, size_t *len, size_t *cap) {
  if (tr_term_kind(c, t) != TR_APP) return;
  const char *nm = tr_symbol_name(c, tr_term_symbol(c, t));
  if (strcmp(nm, "nm_anon") == 0) return;
  tr_term pre = tr_term_arg(c, t, 0);
  size_t before = *len;
  fmt_name_rec(c, pre, buf, len, cap);
  if (*len > before) {
    if (*len + 2 >= *cap) { *cap = *cap ? *cap * 2 : 64; *buf = (char *)xrealloc(*buf, *cap); }
    (*buf)[(*len)++] = '.';
  }
  if (strcmp(nm, "nm_str") == 0) {
    size_t slen = 0;
    const char *s = tr_term_string(c, tr_term_arg(c, t, 1), &slen);
    while (*len + slen + 2 >= *cap) { *cap = *cap ? *cap * 2 : 64; *buf = (char *)xrealloc(*buf, *cap); }
    memcpy(*buf + *len, s, slen);
    *len += slen;
  } else if (strcmp(nm, "nm_num") == 0) {
    uint64_t v = 0;
    bn_to_u64(c, tr_term_arg(c, t, 1), &v);
    char nb[32];
    int nlen = snprintf(nb, sizeof nb, "%llu", (unsigned long long)v);
    while (*len + (size_t)nlen + 2 >= *cap) { *cap = *cap ? *cap * 2 : 64; *buf = (char *)xrealloc(*buf, *cap); }
    memcpy(*buf + *len, nb, (size_t)nlen);
    *len += (size_t)nlen;
  }
}

char *nd_format_name_term(const tr_ctx *c, tr_term nm_term) {
  char *buf = (char *)xrealloc(NULL, 64);
  size_t len = 0, cap = 64;
  fmt_name_rec(c, nm_term, &buf, &len, &cap);
  if (len == 0) { memcpy(buf, "[anonymous]", 12); return buf; }
  buf[len] = '\0';
  return buf;
}

static uint64_t hash_name_term(const tr_ctx *c, tr_term t) {
  if (tr_term_kind(c, t) != TR_APP) return 14695981039346656037ULL;
  const char *nm = tr_symbol_name(c, tr_term_symbol(c, t));
  if (strcmp(nm, "nm_anon") == 0) return 14695981039346656037ULL;
  if (strcmp(nm, "nm_str") == 0) {
    uint64_t h = fnv_mix(hash_name_term(c, tr_term_arg(c, t, 0)), 1ULL);
    size_t slen = 0;
    const char *s = tr_term_string(c, tr_term_arg(c, t, 1), &slen);
    for (size_t i = 0; i < slen; ++i) h = fnv_mix(h, (uint8_t)s[i]);
    return h;
  }
  if (strcmp(nm, "nm_num") == 0) {
    uint64_t v = 0;
    bn_to_u64(c, tr_term_arg(c, t, 1), &v);
    return fnv_mix(fnv_mix(hash_name_term(c, tr_term_arg(c, t, 0)), 2ULL), v);
  }
  return 14695981039346656037ULL;
}

static uint64_t hash_level_term(const tr_ctx *c, tr_term t) {
  if (tr_term_kind(c, t) != TR_APP) return 0x11ULL;
  const char *nm = tr_symbol_name(c, tr_term_symbol(c, t));
  if (strcmp(nm, "lvl_zero") == 0) return 0x11ULL;
  if (strcmp(nm, "lvl_succ") == 0) return fnv_mix(0x22ULL, hash_level_term(c, tr_term_arg(c, t, 0)));
  if (strcmp(nm, "lvl_max") == 0)
    return fnv_mix(fnv_mix(0x33ULL, hash_level_term(c, tr_term_arg(c, t, 0))),
                   hash_level_term(c, tr_term_arg(c, t, 1)));
  if (strcmp(nm, "lvl_imax") == 0)
    return fnv_mix(fnv_mix(0x44ULL, hash_level_term(c, tr_term_arg(c, t, 0))),
                   hash_level_term(c, tr_term_arg(c, t, 1)));
  if (strcmp(nm, "lvl_param") == 0) return fnv_mix(0x55ULL, hash_name_term(c, tr_term_arg(c, t, 0)));
  return 0x11ULL;
}

typedef struct { bool used; tr_term key; uint64_t val; } hash_memo_slot;
typedef struct { hash_memo_slot *slots; size_t cap, count; } hash_memo;

static bool hm_get(const hash_memo *m, tr_term k, uint64_t *out) {
  if (!m->cap) return false;
  size_t mask = m->cap - 1u;
  size_t i = ((size_t)k * 2654435761u) & mask;
  for (;;) {
    if (!m->slots[i].used) return false;
    if (m->slots[i].key == k) { *out = m->slots[i].val; return true; }
    i = (i + 1u) & mask;
  }
}

static void hm_put(hash_memo *m, tr_term k, uint64_t v) {
  if ((m->count + 1u) * 2u >= m->cap) {
    size_t ncap = m->cap ? m->cap * 2u : 256u;
    hash_memo_slot *ns = (hash_memo_slot *)calloc(ncap, sizeof *ns);
    size_t mask = ncap - 1u;
    for (size_t i = 0; i < m->cap; ++i) {
      if (!m->slots[i].used) continue;
      size_t j = ((size_t)m->slots[i].key * 2654435761u) & mask;
      while (ns[j].used) j = (j + 1u) & mask;
      ns[j] = m->slots[i];
    }
    free(m->slots);
    m->slots = ns;
    m->cap = ncap;
  }
  size_t mask = m->cap - 1u;
  size_t i = ((size_t)k * 2654435761u) & mask;
  while (m->slots[i].used && m->slots[i].key != k) i = (i + 1u) & mask;
  if (!m->slots[i].used) m->count++;
  m->slots[i] = (hash_memo_slot){true, k, v};
}

static uint64_t hash_expr_memo(const tr_ctx *c, tr_term root, hash_memo *m) {
  uint64_t cached = 0;
  if (hm_get(m, root, &cached)) return cached;
  typedef struct { tr_term t; uint8_t state; } hm_frame;
  size_t cap = 64u, sp = 0;
  hm_frame *stk = (hm_frame *)xrealloc(NULL, cap * sizeof *stk);
  stk[sp++] = (hm_frame){root, 0};
  while (sp > 0) {
    hm_frame *fr = &stk[sp - 1];
    tr_term t = fr->t;
    if (fr->state == 0 && hm_get(m, t, &cached)) { sp--; continue; }
    tr_kind k = tr_term_kind(c, t);
    if (k == TR_BVAR) {
      hm_put(m, t, fnv_mix(1ULL, (uint64_t)tr_term_index(c, t)));
      sp--;
      continue;
    }
    if (k == TR_LAM) {
      tr_term sub = tr_term_arg(c, t, 0);
      if (fr->state == 0) {
        fr->state = 1;
        if (!hm_get(m, sub, &cached)) {
          if (sp >= cap) { cap *= 2u; stk = (hm_frame *)xrealloc(stk, cap * sizeof *stk); }
          stk[sp++] = (hm_frame){sub, 0};
        }
      } else {
        uint64_t hs = 0;
        hm_get(m, sub, &hs);
        hm_put(m, t, hs);
        sp--;
      }
      continue;
    }
    if (k != TR_APP) {
      hm_put(m, t, 0ULL);
      sp--;
      continue;
    }
    const char *nm = tr_symbol_name(c, tr_term_symbol(c, t));
    if (strcmp(nm, "e_app") == 0) {
      tr_term f = tr_term_arg(c, t, 0), x = tr_term_arg(c, t, 1);
      if (fr->state == 0) {
        fr->state = 1;
        if (sp + 2u > cap) { cap *= 2u; stk = (hm_frame *)xrealloc(stk, cap * sizeof *stk); }
        if (!hm_get(m, x, &cached)) stk[sp++] = (hm_frame){x, 0};
        if (!hm_get(m, f, &cached)) stk[sp++] = (hm_frame){f, 0};
      } else {
        uint64_t hf = 0, hx = 0;
        hm_get(m, f, &hf); hm_get(m, x, &hx);
        hm_put(m, t, fnv_mix(fnv_mix(5ULL, hf), hx));
        sp--;
      }
    } else if (strcmp(nm, "e_lam") == 0 || strcmp(nm, "e_forall") == 0) {
      uint64_t tag = (nm[2] == 'l') ? 6ULL : 7ULL;
      tr_term ty = tr_term_arg(c, t, 2), b = tr_term_arg(c, t, 3);
      if (tr_term_kind(c, b) == TR_LAM) b = tr_term_arg(c, b, 0);
      if (fr->state == 0) {
        fr->state = 1;
        if (sp + 2u > cap) { cap *= 2u; stk = (hm_frame *)xrealloc(stk, cap * sizeof *stk); }
        if (!hm_get(m, b, &cached)) stk[sp++] = (hm_frame){b, 0};
        if (!hm_get(m, ty, &cached)) stk[sp++] = (hm_frame){ty, 0};
      } else {
        uint64_t ht = 0, hb = 0;
        hm_get(m, ty, &ht); hm_get(m, b, &hb);
        hm_put(m, t, fnv_mix(fnv_mix(tag, ht), hb));
        sp--;
      }
    } else if (strcmp(nm, "e_let") == 0) {
      tr_term ty = tr_term_arg(c, t, 2), val = tr_term_arg(c, t, 3), b = tr_term_arg(c, t, 4);
      if (tr_term_kind(c, b) == TR_LAM) b = tr_term_arg(c, b, 0);
      if (fr->state == 0) {
        fr->state = 1;
        if (sp + 3u > cap) { cap *= 2u; stk = (hm_frame *)xrealloc(stk, cap * sizeof *stk); }
        if (!hm_get(m, b, &cached)) stk[sp++] = (hm_frame){b, 0};
        if (!hm_get(m, val, &cached)) stk[sp++] = (hm_frame){val, 0};
        if (!hm_get(m, ty, &cached)) stk[sp++] = (hm_frame){ty, 0};
      } else {
        uint64_t ht = 0, hv = 0, hb = 0;
        hm_get(m, ty, &ht); hm_get(m, val, &hv); hm_get(m, b, &hb);
        hm_put(m, t, fnv_mix(fnv_mix(fnv_mix(8ULL, ht), hv), hb));
        sp--;
      }
    } else if (strcmp(nm, "e_proj") == 0) {
      tr_term sub = tr_term_arg(c, t, 2);
      if (fr->state == 0) {
        fr->state = 1;
        if (!hm_get(m, sub, &cached)) {
          if (sp >= cap) { cap *= 2u; stk = (hm_frame *)xrealloc(stk, cap * sizeof *stk); }
          stk[sp++] = (hm_frame){sub, 0};
        }
      } else {
        uint64_t ht = hash_name_term(c, tr_term_arg(c, t, 0));
        uint64_t idx = 0;
        bn_to_u64(c, tr_term_arg(c, t, 1), &idx);
        uint64_t hs = 0;
        hm_get(m, sub, &hs);
        hm_put(m, t, fnv_mix(fnv_mix(fnv_mix(11ULL, ht), idx), hs));
        sp--;
      }
    } else {
      uint64_t h = 0;
      if (strcmp(nm, "e_fvar") == 0) {
        tr_term fv = tr_term_arg(c, t, 0);
        uint64_t fid = (tr_term_kind(c, fv) == TR_NAME) ? (uint64_t)tr_term_index(c, fv) : (uint64_t)fv;
        h = fnv_mix(2ULL, fid);
      } else if (strcmp(nm, "e_sort") == 0) {
        h = fnv_mix(3ULL, hash_level_term(c, tr_term_arg(c, t, 0)));
      } else if (strcmp(nm, "e_const") == 0) {
        h = fnv_mix(4ULL, hash_name_term(c, tr_term_arg(c, t, 0)));
        tr_term ls = tr_term_arg(c, t, 1);
        while (tr_term_kind(c, ls) == TR_APP && tr_term_arity(c, ls) == 2u) {
          h = fnv_mix(h, hash_level_term(c, tr_term_arg(c, ls, 0)));
          ls = tr_term_arg(c, ls, 1);
        }
      } else if (strcmp(nm, "e_nat") == 0) {
        uint64_t v = 0;
        bn_to_u64(c, tr_term_arg(c, t, 0), &v);
        h = fnv_mix(9ULL, v);
      } else if (strcmp(nm, "e_str") == 0) {
        h = 10ULL;
        tr_term cs = tr_term_arg(c, t, 0);
        while (tr_term_kind(c, cs) == TR_APP && tr_term_arity(c, cs) == 2u) {
          uint64_t cp = 0;
          bn_to_u64(c, tr_term_arg(c, cs, 0), &cp);
          if (cp < 0x80u) {
            h = fnv_mix(h, cp);
          } else if (cp < 0x800u) {
            h = fnv_mix(h, 0xc0u | (cp >> 6));
            h = fnv_mix(h, 0x80u | (cp & 0x3fu));
          } else if (cp < 0x10000u) {
            h = fnv_mix(h, 0xe0u | (cp >> 12));
            h = fnv_mix(h, 0x80u | ((cp >> 6) & 0x3fu));
            h = fnv_mix(h, 0x80u | (cp & 0x3fu));
          } else {
            h = fnv_mix(h, 0xf0u | (cp >> 18));
            h = fnv_mix(h, 0x80u | ((cp >> 12) & 0x3fu));
            h = fnv_mix(h, 0x80u | ((cp >> 6) & 0x3fu));
            h = fnv_mix(h, 0x80u | (cp & 0x3fu));
          }
          cs = tr_term_arg(c, cs, 1);
        }
      }
      hm_put(m, t, h);
      sp--;
    }
  }
  free(stk);
  uint64_t out = 0;
  hm_get(m, root, &out);
  return out;
}

uint64_t nd_expr_alpha_hash(const tr_ctx *c, tr_term t) {
  hash_memo m = {0};
  uint64_t h = hash_expr_memo(c, t, &m);
  free(m.slots);
  return h;
}

/* ── Strict RFC-8259 JSON Value DOM (per line) ────────────────────────────── */

typedef enum { JV_NULL, JV_BOOL, JV_NUM, JV_STR, JV_ARR, JV_OBJ } jv_kind;

typedef struct jv jv;
typedef struct { char *k; size_t klen; jv *v; } jkv;
struct jv {
  jv_kind kind;
  bool    bval;
  char   *sval; /* JV_STR bytes or JV_NUM raw token */
  size_t  slen;
  jv    **arr;  size_t narr;
  jkv    *obj;  size_t nobj;
};

static void jv_free(jv *v) {
  if (!v) return;
  free(v->sval);
  for (size_t i = 0; i < v->narr; ++i) jv_free(v->arr[i]);
  free(v->arr);
  for (size_t i = 0; i < v->nobj; ++i) { free(v->obj[i].k); jv_free(v->obj[i].v); }
  free(v->obj);
  free(v);
}

typedef struct {
  const char *p, *end;
  char *err; size_t ecap;
  bool bad;
} jparse;

static void jfail(jparse *jp, const char *msg) {
  if (!jp->bad) { jp->bad = true; set_err(jp->err, jp->ecap, msg); }
}
static void jskip(jparse *jp) {
  while (jp->p < jp->end && (*jp->p == ' ' || *jp->p == '\t' || *jp->p == '\r' || *jp->p == '\n')) jp->p++;
}

static bool hex4(const char *p, uint32_t *out) {
  uint32_t v = 0;
  for (int i = 0; i < 4; ++i) {
    char c = p[i];
    v <<= 4;
    if (c >= '0' && c <= '9') v |= (uint32_t)(c - '0');
    else if (c >= 'a' && c <= 'f') v |= (uint32_t)(c - 'a' + 10);
    else if (c >= 'A' && c <= 'F') v |= (uint32_t)(c - 'A' + 10);
    else return false;
  }
  *out = v;
  return true;
}

static void push_utf8(char **buf, size_t *len, size_t *cap, uint32_t cp) {
  if (*len + 5 >= *cap) { *cap = *cap ? *cap * 2 : 32; *buf = (char *)xrealloc(*buf, *cap); }
  if (cp < 0x80u) {
    (*buf)[(*len)++] = (char)cp;
  } else if (cp < 0x800u) {
    (*buf)[(*len)++] = (char)(0xc0u | (cp >> 6));
    (*buf)[(*len)++] = (char)(0x80u | (cp & 0x3fu));
  } else if (cp < 0x10000u) {
    (*buf)[(*len)++] = (char)(0xe0u | (cp >> 12));
    (*buf)[(*len)++] = (char)(0x80u | ((cp >> 6) & 0x3fu));
    (*buf)[(*len)++] = (char)(0x80u | (cp & 0x3fu));
  } else {
    (*buf)[(*len)++] = (char)(0xf0u | (cp >> 18));
    (*buf)[(*len)++] = (char)(0x80u | ((cp >> 12) & 0x3fu));
    (*buf)[(*len)++] = (char)(0x80u | ((cp >> 6) & 0x3fu));
    (*buf)[(*len)++] = (char)(0x80u | (cp & 0x3fu));
  }
}

static bool jparse_string_raw(jparse *jp, char **out_s, size_t *out_len) {
  if (jp->p >= jp->end || *jp->p != '"') { jfail(jp, "expected JSON string"); return false; }
  jp->p++;
  char *buf = (char *)xrealloc(NULL, 32);
  size_t len = 0, cap = 32;
  while (jp->p < jp->end) {
    unsigned char ch = (unsigned char)*jp->p++;
    if (ch == '"') { buf[len] = '\0'; *out_s = buf; *out_len = len; return true; }
    if (ch < 0x20u) { free(buf); jfail(jp, "unescaped control character in JSON string"); return false; }
    if (ch == '\\') {
      if (jp->p >= jp->end) { free(buf); jfail(jp, "truncated JSON escape"); return false; }
      char e = *jp->p++;
      if (e == '"' || e == '\\' || e == '/') { push_utf8(&buf, &len, &cap, (unsigned char)e); }
      else if (e == 'b') push_utf8(&buf, &len, &cap, '\b');
      else if (e == 'f') push_utf8(&buf, &len, &cap, '\f');
      else if (e == 'n') push_utf8(&buf, &len, &cap, '\n');
      else if (e == 'r') push_utf8(&buf, &len, &cap, '\r');
      else if (e == 't') push_utf8(&buf, &len, &cap, '\t');
      else if (e == 'u') {
        if (jp->p + 4 > jp->end) { free(buf); jfail(jp, "truncated \\u escape"); return false; }
        uint32_t u1 = 0;
        if (!hex4(jp->p, &u1)) { free(buf); jfail(jp, "invalid \\u hex"); return false; }
        jp->p += 4;
        if (u1 >= 0xd800u && u1 <= 0xdbffu) {
          if (jp->p + 6 > jp->end || jp->p[0] != '\\' || jp->p[1] != 'u') {
            free(buf); jfail(jp, "unpaired high surrogate"); return false;
          }
          uint32_t u2 = 0;
          if (!hex4(jp->p + 2, &u2) || u2 < 0xdc00u || u2 > 0xdfffu) {
            free(buf); jfail(jp, "invalid low surrogate"); return false;
          }
          jp->p += 6;
          uint32_t cp = 0x10000u + (((u1 - 0xd800u) << 10) | (u2 - 0xdc00u));
          push_utf8(&buf, &len, &cap, cp);
        } else if (u1 >= 0xdc00u && u1 <= 0xdfffu) {
          free(buf); jfail(jp, "unpaired low surrogate"); return false;
        } else {
          push_utf8(&buf, &len, &cap, u1);
        }
      } else {
        free(buf); jfail(jp, "invalid JSON escape"); return false;
      }
    } else if (ch < 0x80u) {
      if (len + 2 >= cap) { cap *= 2; buf = (char *)xrealloc(buf, cap); }
      buf[len++] = (char)ch;
    } else {
      /* Validate multi-byte UTF-8 */
      const char *start = jp->p - 1;
      size_t nbytes = 0;
      uint32_t cp = 0;
      if ((ch & 0xe0u) == 0xc0u) {
        if (jp->p >= jp->end || (((uint8_t)jp->p[0]) & 0xc0u) != 0x80u) { free(buf); jfail(jp, "bad UTF-8"); return false; }
        cp = ((uint32_t)(ch & 0x1fu) << 6) | ((uint32_t)jp->p[0] & 0x3fu);
        if (cp < 0x80u) { free(buf); jfail(jp, "overlong UTF-8"); return false; }
        nbytes = 2; jp->p += 1;
      } else if ((ch & 0xf0u) == 0xe0u) {
        if (jp->p + 1 >= jp->end || (((uint8_t)jp->p[0]) & 0xc0u) != 0x80u || (((uint8_t)jp->p[1]) & 0xc0u) != 0x80u) {
          free(buf); jfail(jp, "bad UTF-8"); return false;
        }
        cp = ((uint32_t)(ch & 0x0fu) << 12) | (((uint32_t)jp->p[0] & 0x3fu) << 6) | ((uint32_t)jp->p[1] & 0x3fu);
        if (cp < 0x800u || (cp >= 0xd800u && cp <= 0xdfffu)) { free(buf); jfail(jp, "invalid UTF-8 scalar"); return false; }
        nbytes = 3; jp->p += 2;
      } else if ((ch & 0xf8u) == 0xf0u) {
        if (jp->p + 2 >= jp->end || (((uint8_t)jp->p[0]) & 0xc0u) != 0x80u ||
            (((uint8_t)jp->p[1]) & 0xc0u) != 0x80u || (((uint8_t)jp->p[2]) & 0xc0u) != 0x80u) {
          free(buf); jfail(jp, "bad UTF-8"); return false;
        }
        cp = ((uint32_t)(ch & 0x07u) << 18) | (((uint32_t)jp->p[0] & 0x3fu) << 12) |
             (((uint32_t)jp->p[1] & 0x3fu) << 6) | ((uint32_t)jp->p[2] & 0x3fu);
        if (cp < 0x10000u || cp > 0x10ffffu) { free(buf); jfail(jp, "invalid UTF-8 scalar"); return false; }
        nbytes = 4; jp->p += 3;
      } else {
        free(buf); jfail(jp, "invalid UTF-8 lead byte"); return false;
      }
      if (len + nbytes + 1 >= cap) { while (len + nbytes + 1 >= cap) cap *= 2; buf = (char *)xrealloc(buf, cap); }
      memcpy(buf + len, start, nbytes);
      len += nbytes;
    }
  }
  free(buf);
  jfail(jp, "unterminated JSON string");
  return false;
}

static jv *jparse_val(jparse *jp, int depth) {
  if (depth > 256) { jfail(jp, "JSON nesting too deep"); return NULL; }
  jskip(jp);
  if (jp->p >= jp->end) { jfail(jp, "unexpected EOF in JSON"); return NULL; }
  char ch = *jp->p;
  if (ch == '{') {
    jp->p++;
    jv *v = (jv *)calloc(1, sizeof *v);
    v->kind = JV_OBJ;
    size_t cap = 0;
    jskip(jp);
    if (jp->p < jp->end && *jp->p == '}') { jp->p++; return v; }
    for (;;) {
      jskip(jp);
      char *k = NULL; size_t klen = 0;
      if (!jparse_string_raw(jp, &k, &klen)) { jv_free(v); return NULL; }
      for (size_t i = 0; i < v->nobj; ++i) {
        if (v->obj[i].klen == klen && memcmp(v->obj[i].k, k, klen) == 0) {
          free(k); jv_free(v); jfail(jp, "duplicate JSON object key"); return NULL;
        }
      }
      jskip(jp);
      if (jp->p >= jp->end || *jp->p != ':') { free(k); jv_free(v); jfail(jp, "expected ':'"); return NULL; }
      jp->p++;
      jv *val = jparse_val(jp, depth + 1);
      if (!val) { free(k); jv_free(v); return NULL; }
      if (v->nobj >= cap) { cap = cap ? cap * 2 : 8; v->obj = (jkv *)xrealloc(v->obj, cap * sizeof(jkv)); }
      v->obj[v->nobj++] = (jkv){k, klen, val};
      jskip(jp);
      if (jp->p < jp->end && *jp->p == ',') { jp->p++; continue; }
      if (jp->p < jp->end && *jp->p == '}') { jp->p++; return v; }
      jv_free(v); jfail(jp, "expected ',' or '}'"); return NULL;
    }
  }
  if (ch == '[') {
    jp->p++;
    jv *v = (jv *)calloc(1, sizeof *v);
    v->kind = JV_ARR;
    size_t cap = 0;
    jskip(jp);
    if (jp->p < jp->end && *jp->p == ']') { jp->p++; return v; }
    for (;;) {
      jv *el = jparse_val(jp, depth + 1);
      if (!el) { jv_free(v); return NULL; }
      if (v->narr >= cap) { cap = cap ? cap * 2 : 8; v->arr = (jv **)xrealloc(v->arr, cap * sizeof(jv *)); }
      v->arr[v->narr++] = el;
      jskip(jp);
      if (jp->p < jp->end && *jp->p == ',') { jp->p++; continue; }
      if (jp->p < jp->end && *jp->p == ']') { jp->p++; return v; }
      jv_free(v); jfail(jp, "expected ',' or ']'"); return NULL;
    }
  }
  if (ch == '"') {
    char *s = NULL; size_t slen = 0;
    if (!jparse_string_raw(jp, &s, &slen)) return NULL;
    jv *v = (jv *)calloc(1, sizeof *v);
    v->kind = JV_STR; v->sval = s; v->slen = slen;
    return v;
  }
  if (ch == 't' && jp->p + 4 <= jp->end && memcmp(jp->p, "true", 4) == 0) {
    jp->p += 4; jv *v = (jv *)calloc(1, sizeof *v); v->kind = JV_BOOL; v->bval = true; return v;
  }
  if (ch == 'f' && jp->p + 5 <= jp->end && memcmp(jp->p, "false", 5) == 0) {
    jp->p += 5; jv *v = (jv *)calloc(1, sizeof *v); v->kind = JV_BOOL; v->bval = false; return v;
  }
  if (ch == 'n' && jp->p + 4 <= jp->end && memcmp(jp->p, "null", 4) == 0) {
    jp->p += 4; jv *v = (jv *)calloc(1, sizeof *v); v->kind = JV_NULL; return v;
  }
  if (ch >= '0' && ch <= '9') {
    const char *s = jp->p;
    if (ch == '0') {
      jp->p++;
      if (jp->p < jp->end && *jp->p >= '0' && *jp->p <= '9') {
        jfail(jp, "leading zero in JSON number"); return NULL;
      }
    } else {
      while (jp->p < jp->end && *jp->p >= '0' && *jp->p <= '9') jp->p++;
    }
    if (jp->p < jp->end && (*jp->p == '.' || *jp->p == 'e' || *jp->p == 'E')) {
      jfail(jp, "floating-point numbers not permitted in NDJSON export"); return NULL;
    }
    size_t len = (size_t)(jp->p - s);
    jv *v = (jv *)calloc(1, sizeof *v);
    v->kind = JV_NUM;
    v->sval = (char *)xrealloc(NULL, len + 1);
    memcpy(v->sval, s, len); v->sval[len] = '\0'; v->slen = len;
    return v;
  }
  jfail(jp, "unexpected JSON token");
  return NULL;
}

static const jv *jobj_get(const jv *o, const char *k) {
  if (!o || o->kind != JV_OBJ) return NULL;
  size_t kl = strlen(k);
  for (size_t i = 0; i < o->nobj; ++i)
    if (o->obj[i].klen == kl && memcmp(o->obj[i].k, k, kl) == 0) return o->obj[i].v;
  return NULL;
}

static bool jv_u64(const jv *v, uint64_t *out) {
  if (!v || v->kind != JV_NUM || !v->sval || !v->slen) return false;
  uint64_t x = 0;
  for (size_t i = 0; i < v->slen; ++i) {
    uint64_t d = (uint64_t)(v->sval[i] - '0');
    if (x > (UINT64_MAX - d) / 10u) return false;
    x = x * 10u + d;
  }
  *out = x;
  return true;
}

/* ── Hybrid Dense+Sparse Index Table (uint64 -> tr_term) ──────────────────── */

typedef struct { uint64_t k; tr_term v; bool used; } sp_slot;
typedef struct {
  tr_term *dense; size_t dcap;
  sp_slot *sparse; size_t scap, scnt;
} id_map;

static void idm_free(id_map *m) { free(m->dense); free(m->sparse); memset(m, 0, sizeof *m); }

static bool idm_get(const id_map *m, uint64_t k, tr_term *out) {
  if (k < m->dcap) {
    if (m->dense[k] == TR_NONE) return false;
    *out = m->dense[k]; return true;
  }
  if (!m->scap) return false;
  size_t mask = m->scap - 1, pos = (size_t)fnv_mix(1u, k) & mask;
  for (;;) {
    if (!m->sparse[pos].used) return false;
    if (m->sparse[pos].k == k) { *out = m->sparse[pos].v; return true; }
    pos = (pos + 1) & mask;
  }
}

static bool idm_put_fresh(id_map *m, uint64_t k, tr_term v) {
  /* Stay in compact dense array up to 2^28 (~268M) for sequential exports (e.g. Mathlib),
   * while sending huge sparse indices straight to the hash table without huge allocation.
   * Once any key enters sparse (scnt > 0), dcap stops growing so [0, dcap) and sparse stay disjoint. */
  bool can_dense = (k < m->dcap) ||
                   (m->scnt == 0 && k < (1u << 28) &&
                    (k < (1u << 20) || (m->dcap > 0 && k <= m->dcap * 2u)));
  if (can_dense) {
    if (k >= m->dcap) {
      size_t nc = m->dcap ? m->dcap * 2 : 256;
      while (nc <= k) nc *= 2;
      tr_term *nd = (tr_term *)xrealloc(m->dense, nc * sizeof *nd);
      memset(nd + m->dcap, 0, (nc - m->dcap) * sizeof *nd);
      m->dense = nd; m->dcap = nc;
    }
    if (m->dense[k] != TR_NONE) return false;
    m->dense[k] = v;
    return true;
  }
  if ((m->scnt + 1) * 10 >= m->scap * 7) {
    size_t nc = m->scap ? m->scap * 2 : 64;
    sp_slot *ns = (sp_slot *)calloc(nc, sizeof *ns);
    size_t mask = nc - 1;
    for (size_t i = 0; i < m->scap; ++i) {
      if (!m->sparse[i].used) continue;
      size_t pos = (size_t)fnv_mix(1u, m->sparse[i].k) & mask;
      while (ns[pos].used) pos = (pos + 1) & mask;
      ns[pos] = m->sparse[i];
    }
    free(m->sparse); m->sparse = ns; m->scap = nc;
  }
  size_t mask = m->scap - 1, pos = (size_t)fnv_mix(1u, k) & mask;
  for (;;) {
    if (!m->sparse[pos].used) { m->sparse[pos] = (sp_slot){k, v, true}; m->scnt++; return true; }
    if (m->sparse[pos].k == k) return false;
    pos = (pos + 1) & mask;
  }
}

typedef struct {
  tr_ctx  *ctx;
  nd_syms  s;
  id_map   names;
  id_map   levels;
  id_map   exprs;
  nd_decoded_stream *out;
} dec_state;

static bool lookup_name(const dec_state *d, const jv *v, tr_term *out) {
  uint64_t idx = 0;
  return jv_u64(v, &idx) && idm_get(&d->names, idx, out);
}
static bool lookup_level(const dec_state *d, const jv *v, tr_term *out) {
  uint64_t idx = 0;
  return jv_u64(v, &idx) && idm_get(&d->levels, idx, out);
}
static bool lookup_expr(const dec_state *d, const jv *v, tr_term *out) {
  uint64_t idx = 0;
  return jv_u64(v, &idx) && idm_get(&d->exprs, idx, out);
}

static bool decode_name_list(const dec_state *d, const jv *arr, tr_term *out) {
  if (!arr || arr->kind != JV_ARR) return false;
  tr_term *xs = arr->narr ? (tr_term *)xrealloc(NULL, arr->narr * sizeof *xs) : NULL;
  for (size_t i = 0; i < arr->narr; ++i) {
    if (!lookup_name(d, arr->arr[i], &xs[i])) { free(xs); return false; }
  }
  *out = enc_list_terms(d->ctx, &d->s, xs, arr->narr);
  free(xs);
  return true;
}

static bool decode_level_list(const dec_state *d, const jv *arr, tr_term *out) {
  if (!arr || arr->kind != JV_ARR) return false;
  tr_term *xs = arr->narr ? (tr_term *)xrealloc(NULL, arr->narr * sizeof *xs) : NULL;
  for (size_t i = 0; i < arr->narr; ++i) {
    if (!lookup_level(d, arr->arr[i], &xs[i])) { free(xs); return false; }
  }
  *out = enc_list_terms(d->ctx, &d->s, xs, arr->narr);
  free(xs);
  return true;
}

static tr_term decode_bi(const dec_state *d, const jv *v, bool *ok) {
  *ok = true;
  if (!v || v->kind != JV_STR) { *ok = false; return TR_NONE; }
  if (strcmp(v->sval, "default") == 0) return mk0(d->ctx, d->s.bi_def);
  if (strcmp(v->sval, "implicit") == 0) return mk0(d->ctx, d->s.bi_imp);
  if (strcmp(v->sval, "strictImplicit") == 0) return mk0(d->ctx, d->s.bi_simp);
  if (strcmp(v->sval, "instImplicit") == 0) return mk0(d->ctx, d->s.bi_inst);
  *ok = false; return TR_NONE;
}

static tr_term decode_hints(const dec_state *d, const jv *v, bool *ok) {
  *ok = true;
  if (!v) return mk0(d->ctx, d->s.h_opaque);
  if (v->kind == JV_STR) {
    if (strcmp(v->sval, "opaque") == 0) return mk0(d->ctx, d->s.h_opaque);
    if (strcmp(v->sval, "abbrev") == 0) return mk0(d->ctx, d->s.h_abbrev);
    *ok = false; return TR_NONE;
  }
  if (v->kind == JV_OBJ) {
    const jv *reg = jobj_get(v, "regular");
    uint64_t h = 0;
    if (reg && jv_u64(reg, &h)) return mk1(d->ctx, d->s.h_reg, nd_encode_u64_bn(d->ctx, h));
  }
  *ok = false; return TR_NONE;
}

static tr_term decode_safety(const dec_state *d, const jv *v, bool *ok) {
  *ok = true;
  if (!v || v->kind != JV_STR) { *ok = false; return TR_NONE; }
  if (strcmp(v->sval, "safe") == 0) return mk0(d->ctx, d->s.s_safe);
  if (strcmp(v->sval, "unsafe") == 0) return mk0(d->ctx, d->s.s_unsafe);
  if (strcmp(v->sval, "partial") == 0) return mk0(d->ctx, d->s.s_partial);
  *ok = false; return TR_NONE;
}

static void push_decl(dec_state *d, tr_term fact, tr_term lead_nm, tr_term ty,
                      bool has_val, tr_term val, const char *kind) {
  nd_decoded_stream *o = d->out;
  if (o->count >= o->cap) {
    o->cap = o->cap ? o->cap * 2 : 64;
    o->items = (nd_decl_fact *)xrealloc(o->items, o->cap * sizeof *o->items);
  }
  nd_decl_fact df = {0};
  df.fact = fact;
  df.lead_name = lead_nm;
  df.lead_str = nd_format_name_term(d->ctx, lead_nm);
  df.type_hash = nd_expr_alpha_hash(d->ctx, ty);
  df.has_val = has_val;
  df.val_hash = has_val ? nd_expr_alpha_hash(d->ctx, val) : 0u;
  snprintf(df.kind, sizeof df.kind, "%s", kind);
  o->items[o->count++] = df;
}

static nd_status decode_line(dec_state *d, const char *line, size_t len, char *err, size_t ecap) {
  /* Trim trailing CR/whitespace */
  while (len > 0 && (line[len-1] == '\r' || line[len-1] == ' ' || line[len-1] == '\t')) len--;
  size_t off = 0;
  while (off < len && (line[off] == ' ' || line[off] == '\t')) off++;
  if (off == len) return ND_OK;

  jparse jp = {line + off, line + len, err, ecap, false};
  jv *root = jparse_val(&jp, 0);
  if (!root) return ND_REJECTED;
  jskip(&jp);
  if (jp.p < jp.end) { jv_free(root); set_err(err, ecap, "trailing garbage on NDJSON line"); return ND_REJECTED; }
  if (root->kind != JV_OBJ) { jv_free(root); set_err(err, ecap, "NDJSON line must be JSON object"); return ND_REJECTED; }

  nd_status st = ND_OK;
  const jv *v = NULL;

  /* 1. Metadata header */
  if ((v = jobj_get(root, "meta")) != NULL) {
    const jv *fmt = jobj_get(v, "format");
    const jv *ver = fmt ? jobj_get(fmt, "version") : NULL;
    if (!ver || ver->kind != JV_STR) { set_err(err, ecap, "malformed meta.format.version"); st = ND_REJECTED; goto done; }
    snprintf(d->out->format_ver, sizeof d->out->format_ver, "%s", ver->sval);
    d->out->has_meta = true;
    /* Major version must be 3 (lean4export 3.x.x) */
    if (ver->sval[0] != '3' || ver->sval[1] != '.') {
      set_err(err, ecap, "unsupported lean4export NDJSON format version");
      st = ND_DECLINED;
      goto done;
    }
    goto done;
  }

  /* 2. Name record: {"in": idx, "str": {"pre": p, "str": s}} | {"in": idx, "num": {"pre": p, "i": n}} */
  if ((v = jobj_get(root, "in")) != NULL) {
    uint64_t idx = 0;
    if (!jv_u64(v, &idx) || idx == 0) { set_err(err, ecap, "invalid name index"); st = ND_REJECTED; goto done; }
    const jv *sv = jobj_get(root, "str");
    const jv *nv = jobj_get(root, "num");
    tr_term pre = TR_NONE, nm = TR_NONE;
    if (sv && sv->kind == JV_OBJ && !nv) {
      const jv *sstr = jobj_get(sv, "str");
      if (!lookup_name(d, jobj_get(sv, "pre"), &pre) || !sstr || sstr->kind != JV_STR) {
        set_err(err, ecap, "malformed name.str record"); st = ND_REJECTED; goto done;
      }
      nm = mk2(d->ctx, d->s.nm_str, pre, tr_string(d->ctx, sstr->sval, sstr->slen));
    } else if (nv && nv->kind == JV_OBJ && !sv) {
      const jv *iv = jobj_get(nv, "i");
      if (!lookup_name(d, jobj_get(nv, "pre"), &pre) || !iv || iv->kind != JV_NUM) {
        set_err(err, ecap, "malformed name.num record"); st = ND_REJECTED; goto done;
      }
      tr_term bn = nd_encode_decimal_bn(d->ctx, iv->sval, iv->slen);
      if (bn == TR_NONE) { set_err(err, ecap, "bad numeric name"); st = ND_REJECTED; goto done; }
      nm = mk2(d->ctx, d->s.nm_num, pre, bn);
    } else {
      set_err(err, ecap, "unknown name record shape"); st = ND_REJECTED; goto done;
    }
    if (!idm_put_fresh(&d->names, idx, nm)) { set_err(err, ecap, "duplicate name index"); st = ND_REJECTED; goto done; }
    d->out->names_count++;
    goto done;
  }

  /* 3. Level record: {"il": idx, "succ"|"max"|"imax"|"param": ...} */
  if ((v = jobj_get(root, "il")) != NULL) {
    uint64_t idx = 0;
    if (!jv_u64(v, &idx) || idx == 0) { set_err(err, ecap, "invalid level index"); st = ND_REJECTED; goto done; }
    tr_term lv = TR_NONE;
    const jv *k = NULL;
    if ((k = jobj_get(root, "succ")) != NULL) {
      tr_term sub = TR_NONE;
      if (!lookup_level(d, k, &sub)) { set_err(err, ecap, "dangling level succ"); st = ND_REJECTED; goto done; }
      lv = mk1(d->ctx, d->s.lvl_succ, sub);
    } else if ((k = jobj_get(root, "max")) != NULL && k->kind == JV_ARR && k->narr == 2) {
      tr_term a = TR_NONE, b = TR_NONE;
      if (!lookup_level(d, k->arr[0], &a) || !lookup_level(d, k->arr[1], &b)) {
        set_err(err, ecap, "dangling level max"); st = ND_REJECTED; goto done;
      }
      lv = mk2(d->ctx, d->s.lvl_max, a, b);
    } else if ((k = jobj_get(root, "imax")) != NULL && k->kind == JV_ARR && k->narr == 2) {
      tr_term a = TR_NONE, b = TR_NONE;
      if (!lookup_level(d, k->arr[0], &a) || !lookup_level(d, k->arr[1], &b)) {
        set_err(err, ecap, "dangling level imax"); st = ND_REJECTED; goto done;
      }
      lv = mk2(d->ctx, d->s.lvl_imax, a, b);
    } else if ((k = jobj_get(root, "param")) != NULL) {
      tr_term nm = TR_NONE;
      if (!lookup_name(d, k, &nm)) { set_err(err, ecap, "dangling level param"); st = ND_REJECTED; goto done; }
      lv = mk1(d->ctx, d->s.lvl_param, nm);
    } else {
      set_err(err, ecap, "unknown level record shape"); st = ND_REJECTED; goto done;
    }
    if (!idm_put_fresh(&d->levels, idx, lv)) { set_err(err, ecap, "duplicate level index"); st = ND_REJECTED; goto done; }
    d->out->levels_count++;
    goto done;
  }

  /* 4. Expression record: {"ie": idx, ...} */
  if ((v = jobj_get(root, "ie")) != NULL) {
    uint64_t idx = 0;
    if (!jv_u64(v, &idx)) { set_err(err, ecap, "invalid expr index"); st = ND_REJECTED; goto done; }
    tr_term ex = TR_NONE;
    const jv *k = NULL;
    if ((k = jobj_get(root, "bvar")) != NULL) {
      uint64_t bi = 0;
      if (!jv_u64(k, &bi) || bi > UINT32_MAX) { set_err(err, ecap, "invalid bvar"); st = ND_REJECTED; goto done; }
      ex = tr_bvar(d->ctx, (uint32_t)bi);
    } else if ((k = jobj_get(root, "sort")) != NULL) {
      tr_term lv = TR_NONE;
      if (!lookup_level(d, k, &lv)) { set_err(err, ecap, "dangling sort level"); st = ND_REJECTED; goto done; }
      ex = mk1(d->ctx, d->s.e_sort, lv);
    } else if ((k = jobj_get(root, "const")) != NULL && k->kind == JV_OBJ) {
      tr_term nm = TR_NONE, us = TR_NONE;
      if (!lookup_name(d, jobj_get(k, "name"), &nm) || !decode_level_list(d, jobj_get(k, "us"), &us)) {
        set_err(err, ecap, "malformed expr.const"); st = ND_REJECTED; goto done;
      }
      ex = mk2(d->ctx, d->s.e_const, nm, us);
    } else if ((k = jobj_get(root, "app")) != NULL && k->kind == JV_OBJ) {
      tr_term fn = TR_NONE, arg = TR_NONE;
      if (!lookup_expr(d, jobj_get(k, "fn"), &fn) || !lookup_expr(d, jobj_get(k, "arg"), &arg)) {
        set_err(err, ecap, "malformed expr.app"); st = ND_REJECTED; goto done;
      }
      ex = mk2(d->ctx, d->s.e_app, fn, arg);
    } else if ((k = jobj_get(root, "lam")) != NULL && k->kind == JV_OBJ) {
      tr_term nm = TR_NONE, ty = TR_NONE, body = TR_NONE;
      bool bi_ok = false;
      tr_term bi = decode_bi(d, jobj_get(k, "binderInfo"), &bi_ok);
      if (!bi_ok || !lookup_name(d, jobj_get(k, "name"), &nm) ||
          !lookup_expr(d, jobj_get(k, "type"), &ty) || !lookup_expr(d, jobj_get(k, "body"), &body)) {
        set_err(err, ecap, "malformed expr.lam"); st = ND_REJECTED; goto done;
      }
      ex = mk4(d->ctx, d->s.e_lam, nm, bi, ty, tr_lam(d->ctx, body));
    } else if ((k = jobj_get(root, "forallE")) != NULL && k->kind == JV_OBJ) {
      tr_term nm = TR_NONE, ty = TR_NONE, body = TR_NONE;
      bool bi_ok = false;
      tr_term bi = decode_bi(d, jobj_get(k, "binderInfo"), &bi_ok);
      if (!bi_ok || !lookup_name(d, jobj_get(k, "name"), &nm) ||
          !lookup_expr(d, jobj_get(k, "type"), &ty) || !lookup_expr(d, jobj_get(k, "body"), &body)) {
        set_err(err, ecap, "malformed expr.forallE"); st = ND_REJECTED; goto done;
      }
      ex = mk4(d->ctx, d->s.e_forall, nm, bi, ty, tr_lam(d->ctx, body));
    } else if ((k = jobj_get(root, "letE")) != NULL && k->kind == JV_OBJ) {
      tr_term nm = TR_NONE, ty = TR_NONE, val = TR_NONE, body = TR_NONE;
      const jv *nd = jobj_get(k, "nonDep");
      bool nd_val = (nd && nd->kind == JV_BOOL) ? nd->bval : false;
      if (!lookup_name(d, jobj_get(k, "name"), &nm) || !lookup_expr(d, jobj_get(k, "type"), &ty) ||
          !lookup_expr(d, jobj_get(k, "value"), &val) || !lookup_expr(d, jobj_get(k, "body"), &body)) {
        set_err(err, ecap, "malformed expr.letE"); st = ND_REJECTED; goto done;
      }
      ex = mk5(d->ctx, d->s.e_let, nm, mk0(d->ctx, nd_val ? d->s.b_true : d->s.b_false),
               ty, val, tr_lam(d->ctx, body));
    } else if ((k = jobj_get(root, "natVal")) != NULL && k->kind == JV_STR) {
      tr_term bn = nd_encode_decimal_bn(d->ctx, k->sval, k->slen);
      if (bn == TR_NONE) { set_err(err, ecap, "malformed natVal"); st = ND_REJECTED; goto done; }
      ex = mk1(d->ctx, d->s.e_nat, bn);
    } else if ((k = jobj_get(root, "strVal")) != NULL && k->kind == JV_STR) {
      bool uok = false;
      tr_term cs = encode_utf8_charlist(d->ctx, &d->s, k->sval, k->slen, &uok);
      if (!uok) { set_err(err, ecap, "invalid UTF-8 in strVal"); st = ND_REJECTED; goto done; }
      ex = mk1(d->ctx, d->s.e_str, cs);
    } else if ((k = jobj_get(root, "proj")) != NULL && k->kind == JV_OBJ) {
      tr_term tn = TR_NONE, sr = TR_NONE;
      uint64_t pidx = 0;
      if (!lookup_name(d, jobj_get(k, "typeName"), &tn) || !jv_u64(jobj_get(k, "idx"), &pidx) ||
          !lookup_expr(d, jobj_get(k, "struct"), &sr)) {
        set_err(err, ecap, "malformed expr.proj"); st = ND_REJECTED; goto done;
      }
      ex = mk3(d->ctx, d->s.e_proj, tn, nd_encode_u64_bn(d->ctx, pidx), sr);
    } else if ((k = jobj_get(root, "mdata")) != NULL && k->kind == JV_OBJ) {
      /* Official lean4export strips mdata transparently in the kernel */
      if (!lookup_expr(d, jobj_get(k, "expr"), &ex)) {
        set_err(err, ecap, "malformed expr.mdata"); st = ND_REJECTED; goto done;
      }
    } else {
      set_err(err, ecap, "unknown expression record shape"); st = ND_REJECTED; goto done;
    }
    if (!idm_put_fresh(&d->exprs, idx, ex)) { set_err(err, ecap, "duplicate expr index"); st = ND_REJECTED; goto done; }
    d->out->exprs_count++;
    goto done;
  }

  /* 5. Declaration records */
  if ((v = jobj_get(root, "axiom")) != NULL && v->kind == JV_OBJ) {
    tr_term nm = TR_NONE, lps = TR_NONE, ty = TR_NONE;
    const jv *iu = jobj_get(v, "isUnsafe");
    if (!lookup_name(d, jobj_get(v, "name"), &nm) || !decode_name_list(d, jobj_get(v, "levelParams"), &lps) ||
        !lookup_expr(d, jobj_get(v, "type"), &ty) || !iu || iu->kind != JV_BOOL) {
      set_err(err, ecap, "malformed axiom declaration"); st = ND_REJECTED; goto done;
    }
    tr_term fact = mk4(d->ctx, d->s.decl_axiom, nm, lps, ty,
                       mk0(d->ctx, iu->bval ? d->s.b_true : d->s.b_false));
    push_decl(d, fact, nm, ty, false, TR_NONE, "axiom");
    goto done;
  }
  if ((v = jobj_get(root, "def")) != NULL && v->kind == JV_OBJ) {
    tr_term nm = TR_NONE, lps = TR_NONE, ty = TR_NONE, val = TR_NONE;
    bool hok = false, sok = false;
    tr_term hints = decode_hints(d, jobj_get(v, "hints"), &hok);
    tr_term safety = decode_safety(d, jobj_get(v, "safety"), &sok);
    if (!hok || !sok || !lookup_name(d, jobj_get(v, "name"), &nm) ||
        !decode_name_list(d, jobj_get(v, "levelParams"), &lps) ||
        !lookup_expr(d, jobj_get(v, "type"), &ty) || !lookup_expr(d, jobj_get(v, "value"), &val)) {
      set_err(err, ecap, "malformed def declaration"); st = ND_REJECTED; goto done;
    }
    tr_term fact = mk6(d->ctx, d->s.decl_def, nm, lps, ty, val, hints, safety);
    push_decl(d, fact, nm, ty, true, val, "def");
    goto done;
  }
  if ((v = jobj_get(root, "thm")) != NULL && v->kind == JV_OBJ) {
    tr_term nm = TR_NONE, lps = TR_NONE, ty = TR_NONE, val = TR_NONE;
    if (!lookup_name(d, jobj_get(v, "name"), &nm) ||
        !decode_name_list(d, jobj_get(v, "levelParams"), &lps) ||
        !lookup_expr(d, jobj_get(v, "type"), &ty) || !lookup_expr(d, jobj_get(v, "value"), &val)) {
      set_err(err, ecap, "malformed thm declaration"); st = ND_REJECTED; goto done;
    }
    tr_term fact = mk4(d->ctx, d->s.decl_thm, nm, lps, ty, val);
    push_decl(d, fact, nm, ty, true, val, "thm");
    goto done;
  }
  if ((v = jobj_get(root, "opaque")) != NULL && v->kind == JV_OBJ) {
    tr_term nm = TR_NONE, lps = TR_NONE, ty = TR_NONE, val = TR_NONE;
    const jv *iu = jobj_get(v, "isUnsafe");
    if (!lookup_name(d, jobj_get(v, "name"), &nm) ||
        !decode_name_list(d, jobj_get(v, "levelParams"), &lps) ||
        !lookup_expr(d, jobj_get(v, "type"), &ty) || !lookup_expr(d, jobj_get(v, "value"), &val) ||
        !iu || iu->kind != JV_BOOL) {
      set_err(err, ecap, "malformed opaque declaration"); st = ND_REJECTED; goto done;
    }
    tr_term fact = mk5(d->ctx, d->s.decl_opaque, nm, lps, ty, val,
                       mk0(d->ctx, iu->bval ? d->s.b_true : d->s.b_false));
    push_decl(d, fact, nm, ty, true, val, "opaque");
    goto done;
  }
  if ((v = jobj_get(root, "quot")) != NULL && v->kind == JV_OBJ) {
    tr_term nm = TR_NONE, lps = TR_NONE, ty = TR_NONE;
    const jv *qk = jobj_get(v, "kind");
    if (!lookup_name(d, jobj_get(v, "name"), &nm) ||
        !decode_name_list(d, jobj_get(v, "levelParams"), &lps) ||
        !lookup_expr(d, jobj_get(v, "type"), &ty) || !qk || qk->kind != JV_STR) {
      set_err(err, ecap, "malformed quot declaration"); st = ND_REJECTED; goto done;
    }
    uint32_t qsym = 0;
    if (strcmp(qk->sval, "type") == 0) qsym = d->s.qk_type;
    else if (strcmp(qk->sval, "ctor") == 0) qsym = d->s.qk_ctor;
    else if (strcmp(qk->sval, "lift") == 0) qsym = d->s.qk_lift;
    else if (strcmp(qk->sval, "ind") == 0) qsym = d->s.qk_ind;
    else { set_err(err, ecap, "unknown quot kind"); st = ND_REJECTED; goto done; }
    tr_term fact = mk4(d->ctx, d->s.decl_quot, nm, lps, ty, mk0(d->ctx, qsym));
    push_decl(d, fact, nm, ty, false, TR_NONE, "quot");
    goto done;
  }
  if ((v = jobj_get(root, "inductive")) != NULL && v->kind == JV_OBJ) {
    const jv *types = jobj_get(v, "types");
    const jv *ctors = jobj_get(v, "ctors");
    const jv *recs  = jobj_get(v, "recs");
    if (!types || types->kind != JV_ARR || types->narr == 0 ||
        !ctors || ctors->kind != JV_ARR || !recs || recs->kind != JV_ARR) {
      set_err(err, ecap, "malformed inductive block"); st = ND_REJECTED; goto done;
    }
    tr_term *t_arr = (tr_term *)xrealloc(NULL, types->narr * sizeof *t_arr);
    tr_term *c_arr = ctors->narr ? (tr_term *)xrealloc(NULL, ctors->narr * sizeof *c_arr) : NULL;
    tr_term *r_arr = recs->narr ? (tr_term *)xrealloc(NULL, recs->narr * sizeof *r_arr) : NULL;
    tr_term lead_nm = TR_NONE, lead_ty = TR_NONE;

    for (size_t i = 0; i < types->narr; ++i) {
      const jv *it = types->arr[i];
      tr_term nm = TR_NONE, lps = TR_NONE, ty = TR_NONE, all = TR_NONE, cs = TR_NONE;
      uint64_t np = 0, ni = 0, nn = 0;
      const jv *ir = jobj_get(it, "isRec"), *ix = jobj_get(it, "isReflexive"), *iu = jobj_get(it, "isUnsafe");
      if (!lookup_name(d, jobj_get(it, "name"), &nm) ||
          !decode_name_list(d, jobj_get(it, "levelParams"), &lps) ||
          !lookup_expr(d, jobj_get(it, "type"), &ty) ||
          !jv_u64(jobj_get(it, "numParams"), &np) || !jv_u64(jobj_get(it, "numIndices"), &ni) ||
          !decode_name_list(d, jobj_get(it, "all"), &all) ||
          !decode_name_list(d, jobj_get(it, "ctors"), &cs) ||
          !ir || ir->kind != JV_BOOL || !ix || ix->kind != JV_BOOL || !iu || iu->kind != JV_BOOL) {
        free(t_arr); free(c_arr); free(r_arr);
        set_err(err, ecap, "malformed inductive type entry"); st = ND_REJECTED; goto done;
      }
      const jv *nnv = jobj_get(it, "numNested");
      if (nnv && !jv_u64(nnv, &nn)) {
        free(t_arr); free(c_arr); free(r_arr);
        set_err(err, ecap, "malformed numNested"); st = ND_REJECTED; goto done;
      }
      if (i == 0) { lead_nm = nm; lead_ty = ty; }
      tr_term args[9] = {
        nm, lps, ty,
        nd_encode_u64_bn(d->ctx, np), nd_encode_u64_bn(d->ctx, ni), nd_encode_u64_bn(d->ctx, nn),
        all, cs,
        mk3(d->ctx, tr_symbol(d->ctx, "ind_flags", 3),
            mk0(d->ctx, ir->bval ? d->s.b_true : d->s.b_false),
            mk0(d->ctx, ix->bval ? d->s.b_true : d->s.b_false),
            mk0(d->ctx, iu->bval ? d->s.b_true : d->s.b_false))
      };
      t_arr[i] = tr_app(d->ctx, d->s.ind_type, args);
    }
    for (size_t i = 0; i < ctors->narr; ++i) {
      const jv *ic = ctors->arr[i];
      tr_term nm = TR_NONE, lps = TR_NONE, ty = TR_NONE, ind = TR_NONE;
      uint64_t cidx = 0, np = 0, nf = 0;
      const jv *iu = jobj_get(ic, "isUnsafe");
      if (!lookup_name(d, jobj_get(ic, "name"), &nm) ||
          !decode_name_list(d, jobj_get(ic, "levelParams"), &lps) ||
          !lookup_expr(d, jobj_get(ic, "type"), &ty) ||
          !lookup_name(d, jobj_get(ic, "induct"), &ind) ||
          !jv_u64(jobj_get(ic, "cidx"), &cidx) || !jv_u64(jobj_get(ic, "numParams"), &np) ||
          !jv_u64(jobj_get(ic, "numFields"), &nf) || !iu || iu->kind != JV_BOOL) {
        free(t_arr); free(c_arr); free(r_arr);
        set_err(err, ecap, "malformed inductive ctor entry"); st = ND_REJECTED; goto done;
      }
      tr_term args[8] = {
        nm, lps, ty, ind,
        nd_encode_u64_bn(d->ctx, cidx), nd_encode_u64_bn(d->ctx, np), nd_encode_u64_bn(d->ctx, nf),
        mk0(d->ctx, iu->bval ? d->s.b_true : d->s.b_false)
      };
      c_arr[i] = tr_app(d->ctx, d->s.ind_ctor, args);
    }
    for (size_t i = 0; i < recs->narr; ++i) {
      const jv *ir = recs->arr[i];
      tr_term nm = TR_NONE, lps = TR_NONE, ty = TR_NONE, all = TR_NONE;
      uint64_t np = 0, ni = 0, nmot = 0, nmin = 0;
      const jv *rules = jobj_get(ir, "rules"), *kv = jobj_get(ir, "k"), *iu = jobj_get(ir, "isUnsafe");
      if (!lookup_name(d, jobj_get(ir, "name"), &nm) ||
          !decode_name_list(d, jobj_get(ir, "levelParams"), &lps) ||
          !lookup_expr(d, jobj_get(ir, "type"), &ty) ||
          !decode_name_list(d, jobj_get(ir, "all"), &all) ||
          !jv_u64(jobj_get(ir, "numParams"), &np) || !jv_u64(jobj_get(ir, "numIndices"), &ni) ||
          !jv_u64(jobj_get(ir, "numMotives"), &nmot) || !jv_u64(jobj_get(ir, "numMinors"), &nmin) ||
          !rules || rules->kind != JV_ARR || !kv || kv->kind != JV_BOOL || !iu || iu->kind != JV_BOOL) {
        free(t_arr); free(c_arr); free(r_arr);
        set_err(err, ecap, "malformed inductive rec entry"); st = ND_REJECTED; goto done;
      }
      tr_term *rr_arr = rules->narr ? (tr_term *)xrealloc(NULL, rules->narr * sizeof *rr_arr) : NULL;
      for (size_t j = 0; j < rules->narr; ++j) {
        const jv *rr = rules->arr[j];
        tr_term cnm = TR_NONE, rhs = TR_NONE; uint64_t nf = 0;
        if (!lookup_name(d, jobj_get(rr, "ctor"), &cnm) ||
            !jv_u64(jobj_get(rr, "nfields"), &nf) ||
            !lookup_expr(d, jobj_get(rr, "rhs"), &rhs)) {
          free(rr_arr); free(t_arr); free(c_arr); free(r_arr);
          set_err(err, ecap, "malformed rec rule"); st = ND_REJECTED; goto done;
        }
        rr_arr[j] = mk3(d->ctx, d->s.rec_rule, cnm, nd_encode_u64_bn(d->ctx, nf), rhs);
      }
      tr_term rr_list = enc_list_terms(d->ctx, &d->s, rr_arr, rules->narr);
      free(rr_arr);
      tr_term args[11] = {
        nm, lps, ty, all,
        nd_encode_u64_bn(d->ctx, np), nd_encode_u64_bn(d->ctx, ni),
        nd_encode_u64_bn(d->ctx, nmot), nd_encode_u64_bn(d->ctx, nmin),
        rr_list,
        mk0(d->ctx, kv->bval ? d->s.b_true : d->s.b_false),
        mk0(d->ctx, iu->bval ? d->s.b_true : d->s.b_false)
      };
      r_arr[i] = tr_app(d->ctx, d->s.ind_rec, args);
    }
    tr_term fact = mk3(d->ctx, d->s.decl_ind,
                       enc_list_terms(d->ctx, &d->s, t_arr, types->narr),
                       enc_list_terms(d->ctx, &d->s, c_arr, ctors->narr),
                       enc_list_terms(d->ctx, &d->s, r_arr, recs->narr));
    free(t_arr); free(c_arr); free(r_arr);
    push_decl(d, fact, lead_nm, lead_ty, false, TR_NONE, "inductive");
    goto done;
  }

  set_err(err, ecap, "unknown NDJSON record type");
  st = ND_REJECTED;

done:
  jv_free(root);
  return st;
}

void nd_decoded_stream_free(nd_decoded_stream *ds) {
  if (!ds) return;
  for (size_t i = 0; i < ds->count; ++i) free(ds->items[i].lead_str);
  free(ds->items);
  memset(ds, 0, sizeof *ds);
}

static void dec_state_init(dec_state *d, tr_ctx *ctx, nd_decoded_stream *out) {
  memset(d, 0, sizeof *d);
  memset(out, 0, sizeof *out);
  d->ctx = ctx;
  d->out = out;
  init_syms(ctx, &d->s);
  idm_put_fresh(&d->names, 0u, mk0(ctx, d->s.nm_anon));
  idm_put_fresh(&d->levels, 0u, mk0(ctx, d->s.lvl_zero));
}

static void dec_state_free(dec_state *d) {
  idm_free(&d->names);
  idm_free(&d->levels);
  idm_free(&d->exprs);
}

nd_status nd_decode_buffer(tr_ctx *ctx, const char *data, size_t len,
                           nd_decoded_stream *out, char *err_buf, size_t err_cap) {
  dec_state d;
  dec_state_init(&d, ctx, out);
  nd_sha256 sha; nd_sha256_init(&sha);
  if (len > 0) nd_sha256_update(&sha, (const uint8_t *)data, len);
  nd_sha256_final_hex(&sha, out->input_sha256);

  nd_status st = ND_OK;
  size_t pos = 0;
  while (pos < len) {
    size_t nl = pos;
    while (nl < len && data[nl] != '\n') nl++;
    out->lines_read++;
    st = decode_line(&d, data + pos, nl - pos, err_buf, err_cap);
    if (st != ND_OK) break;
    pos = (nl < len) ? nl + 1 : len;
  }
  dec_state_free(&d);
  if (st != ND_OK) nd_decoded_stream_free(out);
  return st;
}

nd_status nd_decode_file(tr_ctx *ctx, const char *path,
                         nd_decoded_stream *out, char *err_buf, size_t err_cap) {
  FILE *f = fopen(path, "rb");
  if (!f) { set_err(err_buf, err_cap, "cannot open input file"); return ND_IO_ERROR; }
  dec_state d;
  dec_state_init(&d, ctx, out);
  nd_sha256 sha; nd_sha256_init(&sha);

  size_t lcap = 65536u, llen = 0u;
  char *lbuf = (char *)xrealloc(NULL, lcap);
  uint8_t chunk[65536];
  nd_status st = ND_OK;

  for (;;) {
    size_t got = fread(chunk, 1u, sizeof chunk, f);
    if (got == 0u) {
      if (ferror(f)) { set_err(err_buf, err_cap, "read error"); st = ND_IO_ERROR; }
      break;
    }
    nd_sha256_update(&sha, chunk, got);
    size_t off = 0u;
    while (off < got) {
      const uint8_t *nl = (const uint8_t *)memchr(chunk + off, '\n', got - off);
      size_t seg = nl ? (size_t)(nl - (chunk + off)) : (got - off);
      if (llen + seg + 1u > lcap) {
        while (llen + seg + 1u > lcap) lcap *= 2u;
        lbuf = (char *)xrealloc(lbuf, lcap);
      }
      if (seg > 0u) memcpy(lbuf + llen, chunk + off, seg);
      llen += seg;
      if (nl) {
        lbuf[llen] = '\0';
        out->lines_read++;
        st = decode_line(&d, lbuf, llen, err_buf, err_cap);
        llen = 0u;
        if (st != ND_OK) break;
        off += seg + 1u;
      } else {
        off += seg;
      }
    }
    if (st != ND_OK) break;
  }
  if (st == ND_OK && llen > 0u) {
    lbuf[llen] = '\0';
    out->lines_read++;
    st = decode_line(&d, lbuf, llen, err_buf, err_cap);
  }
  free(lbuf);
  fclose(f);
  nd_sha256_final_hex(&sha, out->input_sha256);
  dec_state_free(&d);
  if (st != ND_OK) nd_decoded_stream_free(out);
  return st;
}
