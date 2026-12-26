#include "swi_term_hash.h"
#include "decimal_integer.h"
#include "symbol.h"
#include "utf8.h"

#include <stdlib.h>
#include <string.h>

/* MurmurHash2 over the bytes of a single part of a public term key. */
static uint32_t mix(const void *key, size_t len, uint32_t seed) {
    const uint32_t m = 0x5bd1e995u;
    const unsigned char *data = key;
    uint32_t h = seed ^ (uint32_t)len;
    while (len >= 4u) {
        uint32_t k = (uint32_t)data[0] | (uint32_t)data[1] << 8 |
                     (uint32_t)data[2] << 16 | (uint32_t)data[3] << 24;
        k *= m;
        k ^= k >> 24;
        k *= m;
        h *= m;
        h ^= k;
        data += 4;
        len -= 4u;
    }
    switch (len) {
    case 3: h ^= (uint32_t)data[2] << 16; /* fall through */
    case 2: h ^= (uint32_t)data[1] << 8;  /* fall through */
    case 1: h ^= data[0]; h *= m;
    default: break;
    }
    h ^= h >> 13;
    h *= m;
    h ^= h >> 15;
    return h;
}

/* A narrow string consists of Latin-1 bytes. Above that range a
 * string uses UTF-8 and a symbol uses 32-bit little-endian characters. */
static bool text_hash(const char *text, size_t n, bool string, uint32_t seed, uint32_t *out) {
    const uint8_t *bytes = (const uint8_t *)text;
    size_t i = 0;
    while (i < n && bytes[i] < 128)
        i++;
    if (i == n) {
        *out = mix(bytes, n, seed);
        return true;
    }
    bool wide = false;
    size_t points = i;
    uint32_t code, width;
    for (; i < n; i += width, points++) {
        if (!cetta_utf8_decode_one(bytes, n, i, &code, &width))
            return false;
        wide |= code > 255;
    }
    if (wide && string) {
        *out = mix(bytes, n, seed);
        return true;
    }
    uint32_t stride = wide ? 4u : 1u;
    if (points > SIZE_MAX / stride)
        return false;
    uint8_t local[128];
    uint8_t *data = points * stride > sizeof(local) ? malloc(points * stride) : local;
    if (!data)
        return false;
    size_t k = 0;
    for (i = 0; i < n; i += width) {
        if (!cetta_utf8_decode_one(bytes, n, i, &code, &width)) {
            if (data != local)
                free(data);
            return false;
        }
        for (uint32_t j = 0; j < stride; ++j)
            data[k++] = (uint8_t)(code >> (8u*j));
    }
    *out = mix(data, k, seed);
    if (data != local)
        free(data);
    return true;
}

bool cetta_swi_name_hash(const char *text, size_t length, uint32_t *out) {
    return text_hash(text, length, false, CETTA_SWI_HASH_SEED, out);
}
bool cetta_swi_fold_atom(const char *text, size_t length, uint32_t *h) {
    uint32_t name;
    if (!cetta_swi_name_hash(text, length, &name))
        return false;
    cetta_swi_fold_hash(name, h);
    return true;
}

void cetta_swi_fold_word(uint64_t word, uint32_t *h) {
    unsigned char bytes[8];
    for (int k = 0; k < 8; k++)
        bytes[k] = (unsigned char)(word >> (8 * k));
    *h = mix(bytes, 8u, *h);
}

void cetta_swi_fold_hash(uint32_t child, uint32_t *h) {
    unsigned char bytes[4] = {
        (unsigned char)child, (unsigned char)(child >> 8),
        (unsigned char)(child >> 16), (unsigned char)(child >> 24),
    };
    *h = mix(bytes, 4u, *h);
}

/* The bounded hash has its own public representation. Signed widths
 * precede the little-endian magnitude words. No host limb or pointer
 * representation is exposed. */
static void little_word(uint8_t *bytes, uint64_t word) {
    for (unsigned i = 0; i < 8; ++i)
        bytes[i] = (uint8_t)(word >> (8u*i));
}

static void fold_integer(int64_t value, bool bounded, uint32_t *h) {
    if (!bounded || (value >= -CETTA_SWI_TAGGED_MAX - 1 && value <= CETTA_SWI_TAGGED_MAX)) {
        cetta_swi_fold_word((uint64_t)value, h);
        return;
    }
    uint8_t bytes[16];
    little_word(bytes, value < 0 ? UINT64_MAX : 1);
    little_word(bytes + 8, value < 0 ? -(uint64_t)value : (uint64_t)value);
    *h = mix(bytes, sizeof(bytes), *h);
}

/* The public encoding has no dependence on the host's limb width.
 * Keep a borrowed GMP value or the portable backend's word vector
 * until its bytes have been written into the common representation. */
typedef struct {
    size_t bytes;
    bool negative;
#if CETTA_BUILD_WITH_GMP
    mpz_srcptr value;
#else
    uint32_t *words;
#endif
} Magnitude;

#if CETTA_BUILD_WITH_GMP
static Magnitude magnitude(mpz_srcptr value) {
    return (Magnitude){(mpz_sizeinbase(value, 2) + 7) / 8, mpz_sgn(value) < 0, value};
}
#else
static bool magnitude(const CettaDecInt *value, Magnitude *out) {
    size_t n;
    if (!cetta_decint_words(value, &out->words, &n) || n > SIZE_MAX / 4u)
        return false;
    out->negative = value->neg;
    out->bytes = 4 * n;
    if (n) {
        uint32_t last = out->words[n-1];
        while (last && last < UINT32_C(0x1000000)) {
            --out->bytes;
            last <<= 8;
        }
    }
    return true;
}
#endif

static void put_magnitude(const Magnitude *x, uint8_t *dst, bool little) {
#if CETTA_BUILD_WITH_GMP
    mpz_export(dst, NULL, little ? -1 : 1, 1, 0, 0, x->value);
#else
    for (size_t i = 0; i < x->bytes; i++) {
        uint8_t byte = (uint8_t)(x->words[i / 4] >> (8 * (i % 4)));
        dst[little ? i : x->bytes - 1 - i] = byte;
    }
#endif
}

/* The bounded operation observes a pair of word counts before the
 * payload of a rational. An integer has just the signed first count. */
static bool bounded_number(const Magnitude *num, const Magnitude *den, uint32_t *h) {
    size_t a = (num->bytes + 7) / 8;
    size_t b = den ? (den->bytes + 7) / 8 : 0;
    size_t header = den ? 2 : 1;
    if (b > SIZE_MAX / 8 - header || a > SIZE_MAX / 8 - header - b)
        return false;
    size_t words = header + a + b;
    uint8_t *bytes = calloc(words, 8);
    if (!bytes)
        return false;
    little_word(bytes, num->negative ? -(uint64_t)a : a);
    if (den)
        little_word(bytes + 8, b);
    put_magnitude(num, bytes + 8 * header, true);
    if (den)
        put_magnitude(den, bytes + 8 * (header + a), true);
    *h = mix(bytes, 8 * words, *h);
    free(bytes);
    return true;
}

/* Since SWI 10.1.21 the unbounded operation observes mathematical
 * integers. A rational contributes both signed magnitudes in one block. */
static uint8_t *signed_magnitude(uint8_t *out, const Magnitude *x) {
    *out++ = x->negative ? '-' : '+';
    little_word(out, x->bytes);
    put_magnitude(x, out + 8, false);
    return out + 8 + x->bytes;
}

static bool exact_number(const Magnitude *num, const Magnitude *den, bool bounded, uint32_t *h) {
    if (!den && num->bytes <= 8) {
        uint8_t bytes[8] = {0};
        put_magnitude(num, bytes, true);
        uint64_t value = 0;
        for (size_t i = 8; i--;)
            value = (value << 8) | bytes[i];
        if (value <= (uint64_t)INT64_MAX + num->negative) {
            fold_integer(num->negative ? (int64_t)-value : (int64_t)value, bounded, h);
            return true;
        }
    }
    if (bounded)
        return bounded_number(num, den, h);
    size_t b = den ? den->bytes : 0;
    if (b > SIZE_MAX - 18 || num->bytes > SIZE_MAX - 18 - b)
        return false;
    size_t length = num->bytes + 9 + (den ? b + 9 : 0);
    uint8_t *data = malloc(length);
    if (!data)
        return false;
    uint8_t *next = signed_magnitude(data, num);
    if (den)
        signed_magnitude(next, den);
    *h = mix(data, length, *h);
    free(data);
    return true;
}

static bool exact_value(Atom *value, bool bounded, uint32_t *h) {
    bool rational = value->ground.gkind == GV_RATIONAL;
#if CETTA_BUILD_WITH_GMP
    mpq_t q;
    mpq_init(q);
    bool ok = rational ? atom_rational_get_mpq(value, q)
                       : atom_bigint_get_mpz(value, mpq_numref(q));
    if (ok) {
        Magnitude num = magnitude(mpq_numref(q)), den = magnitude(mpq_denref(q));
        ok = exact_number(&num, rational ? &den : NULL, bounded, h);
    }
    mpq_clear(q);
#else
    Magnitude num = {0}, den = {0};
    CettaDecRat q;
    cetta_decrat_init(&q);
    bool ok = cetta_decrat_set_atom(&q, value) && magnitude(&q.num, &num) &&
              (!rational || magnitude(&q.den, &den)) &&
              exact_number(&num, rational ? &den : NULL, bounded, h);
    free(num.words);
    free(den.words);
    cetta_decrat_free(&q);
#endif
    return ok;
}

bool cetta_swi_fold_value(Atom *value, bool bounded, uint32_t *h) {
    if (value->kind == ATOM_SYMBOL)
        return cetta_swi_fold_atom(symbol_bytes(g_symbols, value->sym_id),
                                   symbol_len(g_symbols, value->sym_id), h);
    if (value->kind != ATOM_GROUNDED)
        return false;
    switch (value->ground.gkind) {
    case GV_INT:
        fold_integer(value->ground.ival, bounded, h);
        return true;
    case GV_FLOAT: {
        uint64_t bits;
        memcpy(&bits, &value->ground.fval, sizeof(bits));
        cetta_swi_fold_word(bits, h);
        return true;
    }
    case GV_STRING:
        return text_hash(value->ground.sval, value->ground.slen, true, *h, h);
    case GV_BIGINT:
    case GV_RATIONAL: return exact_value(value, bounded, h);
    default: return false;
    }
}
