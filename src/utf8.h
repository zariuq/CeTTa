#ifndef CETTA_UTF8_H
#define CETTA_UTF8_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Strict UTF-8: a scalar value is at most U+10FFFF and never a surrogate, and
 * a sequence is the shortest encoding of its scalar.  NUL is a scalar. */

static inline bool cetta_utf8_scalar_valid(uint32_t scalar) {
    return scalar <= UINT32_C(0x10ffff) &&
        !(scalar >= UINT32_C(0xd800) && scalar <= UINT32_C(0xdfff));
}

/* One code point of `bytes` at `pos`, shortest encoding only.  Strict UTF-8
 * refuses a surrogate; generalized UTF-8 reads one (U+D800..U+DFFF in UTF-8's
 * bit pattern, the text of a language whose strings are code point
 * sequences), and is strict UTF-8 on every text that holds none. */
static inline bool cetta_utf8_decode_one_in(const uint8_t *bytes,
                                            size_t len,
                                            size_t pos,
                                            uint32_t *scalar,
                                            uint32_t *width,
                                            bool generalized) {
    uint8_t first;

    if (!bytes || !scalar || !width || pos >= len)
        return false;
    first = bytes[pos];
    if (first <= UINT8_C(0x7f)) {
        *scalar = first;
        *width = 1u;
        return true;
    }
    if (first >= UINT8_C(0xc2) && first <= UINT8_C(0xdf)) {
        uint8_t second;
        if (pos + 1u >= len)
            return false;
        second = bytes[pos + 1u];
        if ((second & UINT8_C(0xc0)) != UINT8_C(0x80))
            return false;
        *scalar = ((uint32_t)(first & UINT8_C(0x1f)) << 6) |
            (uint32_t)(second & UINT8_C(0x3f));
        *width = 2u;
        return true;
    }
    if (first >= UINT8_C(0xe0) && first <= UINT8_C(0xef)) {
        uint8_t second;
        uint8_t third;
        if (pos + 2u >= len)
            return false;
        second = bytes[pos + 1u];
        third = bytes[pos + 2u];
        if ((third & UINT8_C(0xc0)) != UINT8_C(0x80) ||
            (first == UINT8_C(0xe0) &&
             (second < UINT8_C(0xa0) || second > UINT8_C(0xbf))) ||
            (first == UINT8_C(0xed) &&
             (second < UINT8_C(0x80) ||
              second > (generalized ? UINT8_C(0xbf) : UINT8_C(0x9f)))) ||
            ((first != UINT8_C(0xe0) && first != UINT8_C(0xed)) &&
             (second & UINT8_C(0xc0)) != UINT8_C(0x80))) {
            return false;
        }
        *scalar = ((uint32_t)(first & UINT8_C(0x0f)) << 12) |
            ((uint32_t)(second & UINT8_C(0x3f)) << 6) |
            (uint32_t)(third & UINT8_C(0x3f));
        *width = 3u;
        return generalized || cetta_utf8_scalar_valid(*scalar);
    }
    if (first >= UINT8_C(0xf0) && first <= UINT8_C(0xf4)) {
        uint8_t second;
        uint8_t third;
        uint8_t fourth;
        if (pos + 3u >= len)
            return false;
        second = bytes[pos + 1u];
        third = bytes[pos + 2u];
        fourth = bytes[pos + 3u];
        if ((third & UINT8_C(0xc0)) != UINT8_C(0x80) ||
            (fourth & UINT8_C(0xc0)) != UINT8_C(0x80) ||
            (first == UINT8_C(0xf0) &&
             (second < UINT8_C(0x90) || second > UINT8_C(0xbf))) ||
            (first == UINT8_C(0xf4) &&
             (second < UINT8_C(0x80) || second > UINT8_C(0x8f))) ||
            ((first != UINT8_C(0xf0) && first != UINT8_C(0xf4)) &&
             (second & UINT8_C(0xc0)) != UINT8_C(0x80))) {
            return false;
        }
        *scalar = ((uint32_t)(first & UINT8_C(0x07)) << 18) |
            ((uint32_t)(second & UINT8_C(0x3f)) << 12) |
            ((uint32_t)(third & UINT8_C(0x3f)) << 6) |
            (uint32_t)(fourth & UINT8_C(0x3f));
        *width = 4u;
        return cetta_utf8_scalar_valid(*scalar);
    }
    return false;
}

static inline bool cetta_utf8_decode_one(const uint8_t *bytes, size_t len,
                                         size_t pos, uint32_t *scalar,
                                         uint32_t *width) {
    return cetta_utf8_decode_one_in(bytes, len, pos, scalar, width, false);
}

static inline bool cetta_utf8_decode_generalized(const uint8_t *bytes, size_t len,
                                                 size_t pos, uint32_t *codepoint,
                                                 uint32_t *width) {
    return cetta_utf8_decode_one_in(bytes, len, pos, codepoint, width, true);
}

/* A walk over generalized UTF-8: the width of the code point at `pos`
 * (pos < len), the code point in *codepoint.  A byte that begins no
 * well-formed sequence reads as one code point of its own value, so a walk
 * over any bytes moves on; the walk's length is the text's code points. */
static inline uint32_t cetta_utf8_step_generalized(const uint8_t *bytes, size_t len,
                                                   size_t pos, uint32_t *codepoint) {
    uint32_t width;
    if (cetta_utf8_decode_generalized(bytes, len, pos, codepoint, &width))
        return width;
    *codepoint = bytes[pos];
    return 1u;
}

static inline size_t cetta_utf8_length_generalized(const uint8_t *bytes, size_t len) {
    size_t count = 0u;
    uint32_t codepoint;
    for (size_t pos = 0u; pos < len; count++)
        pos += cetta_utf8_step_generalized(bytes, len, pos, &codepoint);
    return count;
}

/* A proper prefix of one valid scalar at the end of a buffer. Malformed
 * prefixes are refused now, not retained waiting for another chunk. */
static inline bool cetta_utf8_incomplete_prefix(const uint8_t *bytes, size_t len) {
    if (!bytes || !len || len > 3u) return false;
    uint8_t first = bytes[0];
    size_t needed = first >= 0xc2u && first <= 0xdfu ? 2u :
        first >= 0xe0u && first <= 0xefu ? 3u :
        first >= 0xf0u && first <= 0xf4u ? 4u : 0u;
    if (!needed || len >= needed) return false;
    for (size_t i = 1u; i < len; i++)
        if ((bytes[i] & 0xc0u) != 0x80u) return false;
    if (len > 1u && ((first == 0xe0u && bytes[1] < 0xa0u) ||
        (first == 0xedu && bytes[1] > 0x9fu) ||
        (first == 0xf0u && bytes[1] < 0x90u) ||
        (first == 0xf4u && bytes[1] > 0x8fu))) return false;
    return true;
}

/* The length of the maximal subpart at an ill-formed position (Unicode 3.9,
 * "U+FFFD Substitution of Maximal Subparts", as WHATWG decoders and Python's
 * errors='replace' apply it): the longest proper prefix of a well-formed
 * sequence starting there, or one byte when no well-formed sequence can
 * start there. Each maximal subpart becomes one U+FFFD. */
static inline size_t cetta_utf8_maximal_subpart(const uint8_t *bytes, size_t len, size_t pos) {
    size_t best = 1u;
    if (!bytes || pos >= len) return best;
    for (size_t k = 2u; k <= 3u && pos + k <= len; k++) {
        if (!cetta_utf8_incomplete_prefix(bytes + pos, k)) break;
        best = k;
    }
    return best;
}

/* The UTF-8 encoding of a scalar value, NUL included, into four bytes; a
 * surrogate code point is written in the same bit pattern (generalized
 * UTF-8). */
static inline size_t cetta_utf8_encode(uint32_t scalar, uint8_t out[4]) {
    if (scalar < 0x80u) {
        out[0] = (uint8_t)scalar;
        return 1u;
    }
    if (scalar < 0x800u) {
        out[0] = (uint8_t)(0xc0u | (scalar >> 6));
        out[1] = (uint8_t)(0x80u | (scalar & 0x3fu));
        return 2u;
    }
    if (scalar < 0x10000u) {
        out[0] = (uint8_t)(0xe0u | (scalar >> 12));
        out[1] = (uint8_t)(0x80u | ((scalar >> 6) & 0x3fu));
        out[2] = (uint8_t)(0x80u | (scalar & 0x3fu));
        return 3u;
    }
    out[0] = (uint8_t)(0xf0u | (scalar >> 18));
    out[1] = (uint8_t)(0x80u | ((scalar >> 12) & 0x3fu));
    out[2] = (uint8_t)(0x80u | ((scalar >> 6) & 0x3fu));
    out[3] = (uint8_t)(0x80u | (scalar & 0x3fu));
    return 4u;
}

/* One code point of UTF-8 extended as Python's surrogatepass error handler
 * extends it: a surrogate U+D800..U+DFFF is the three bytes cetta_utf8_encode
 * gives it, so a Python text holding lone surrogates keeps every code point.
 * Everything else must be well-formed UTF-8. */
static inline bool cetta_utf8_decode_surrogatepass(const uint8_t *bytes, size_t len,
                                                   size_t pos, uint32_t *code,
                                                   uint32_t *width) {
    if (bytes && pos < len && len - pos >= 3u && bytes[pos] == 0xedu &&
        bytes[pos + 1u] >= 0xa0u && bytes[pos + 1u] <= 0xbfu &&
        (bytes[pos + 2u] & 0xc0u) == 0x80u) {
        *code = 0xd000u | ((uint32_t)(bytes[pos + 1u] & 0x3fu) << 6) |
                (uint32_t)(bytes[pos + 2u] & 0x3fu);
        *width = 3u;
        return true;
    }
    return cetta_utf8_decode_one(bytes, len, pos, code, width);
}

#endif
