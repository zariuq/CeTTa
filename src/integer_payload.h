#ifndef CETTA_INTEGER_PAYLOAD_H
#define CETTA_INTEGER_PAYLOAD_H

#include "atom.h"
#include <string.h>

enum { CETTA_BIGINT_SHARED_BYTES = 2048u };

/* Large numeric leaves and the in-memory records of a TermUniverse share
 * one magnitude representation. A record contains only bytes, never a
 * pointer to GMP storage. The view here is valid only for the lifetime
 * of its source integer. */
#if CETTA_BUILD_WITH_GMP && GMP_NAIL_BITS == 0 && defined(__BYTE_ORDER__) && \
        (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__) && \
        ((__GNU_MP_VERSION > 6) || (__GNU_MP_VERSION == 6 && __GNU_MP_VERSION_MINOR >= 1))
#define CETTA_PACK_NUMERALS 1
/* 8192 bits require more than 2400 decimal digits. The text bound only
 * avoids parsing small inputs. Magnitude determines the representation. */
enum { CETTA_PACK_MIN_BITS = 8192, CETTA_PACK_MIN_TEXT = 2400 };

/* Compact owners share an unchanged high part or omit zero limbs.
 * Callers needing a temporary dense operand use atom_bigint_get_mpz. */
bool atom_bigint_is_compact(const Atom *);
Atom *atom_bigint_try_compact(Arena *, mpz_srcptr, const Atom *);

static inline size_t integer_payload_size(mpz_srcptr value) {
    if (!value) return 0;
    size_t bits = mpz_sizeinbase(value, 2);
    return bits >= CETTA_PACK_MIN_BITS ? (bits - 1) / 8 + 1 : 0;
}

static inline const uint8_t *integer_magnitude(mpz_srcptr value) {
    return (const uint8_t *)mpz_limbs_read(value);
}

/* This chooses a candidate. Equality always checks all bytes. */
static inline uint32_t integer_magnitude_mix(uint32_t hash, mpz_srcptr value, size_t bytes) {
    const uint8_t *p = integer_magnitude(value);
    hash = (hash * 33u) ^ (uint32_t)(mpz_sgn(value) < 0);
    hash = (hash * 33u) ^ (uint32_t)bytes;
    while (bytes >= 4u) {
        uint32_t chunk;
        memcpy(&chunk, p, sizeof(chunk));
        hash = (hash * 33u) ^ chunk;
        p += 4u;
        bytes -= 4u;
    }
    while (bytes--) hash = (hash * 33u) ^ *p++;
    return hash;
}

static inline bool integer_payload_matches(const Atom *value, const uint8_t *payload,
                                            size_t bytes) {
    if (atom_bigint_is_compact(value)) {
        mpz_t number;
        mpz_init(number);
        bool equal = atom_bigint_get_mpz(value, number) &&
                     integer_payload_size(number) == bytes &&
                     payload[0] == (uint8_t)(mpz_sgn(number) < 0) &&
                     !memcmp(payload + 1, integer_magnitude(number), bytes);
        mpz_clear(number);
        return equal;
    }
    mpz_srcptr integer = atom_bigint_mpz_view(value);
    return bytes && integer_payload_size(integer) == bytes &&
           payload[0] == (uint8_t)(mpz_sgn(integer) < 0) &&
           !memcmp(payload + 1, integer_magnitude(integer), bytes);
}

static inline Atom *integer_payload_read(Arena *dst, const uint8_t *payload, size_t bytes) {
    if (!bytes || payload[0] > 1 || !payload[bytes]) return NULL;
    mpz_t n;
    mpz_init(n);
    mp_size_t count = (mp_size_t)((bytes - 1) / sizeof(mp_limb_t) + 1);
    mp_limb_t *words = mpz_limbs_write(n, count);
    words[count - 1] = 0;
    memcpy(words, payload + 1, bytes);
    mpz_limbs_finish(n, payload[0] ? -count : count);
    Atom *out = atom_bigint_take_mpz(dst, n);
    mpz_clear(n);
    return out;
}
#else
#define CETTA_PACK_NUMERALS 0
#endif
#endif
