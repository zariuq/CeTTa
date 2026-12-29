#ifndef CETTA_MAM_DECIMAL_H
#define CETTA_MAM_DECIMAL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>

/* The caller supplies eight readable bytes. Input order is low byte
 * first. A valid digit cannot propagate a carry or borrow, so the first
 * high bit marks the first non-digit. Later flag bits are immaterial.
 * See Machines.Cursor.DecimalWindow for the flag and value laws. */
static inline uint64_t cetta_mam_decimal_word(const char *p, uint64_t *low) {
    uint64_t word = 0;
#if defined(__BYTE_ORDER__) && defined(__ORDER_LITTLE_ENDIAN__) && __BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__
    memcpy(&word, p, sizeof word);
#else
    for (unsigned i = 0; i < 8; ++i) word |= (uint64_t)(unsigned char)p[i] << (8 * i);
#endif
    const uint64_t digits = word - UINT64_C(0x3030303030303030);
    uint64_t stop = (digits | (word + UINT64_C(0x4646464646464646))) & UINT64_C(0x8080808080808080);
    *low = digits;
    return stop;
}

/* Fold adjacent groups of one, two, then four decimal digits.
 * Unused high lanes must have been discarded before this point. */
static inline uint32_t cetta_mam_decimal_fold(uint64_t aligned) {
    uint64_t pairs = (aligned * 10u + (aligned >> 8u)) & UINT64_C(0x00ff00ff00ff00ff);
    uint64_t groups = (pairs * 100u + (pairs >> 16u)) & UINT64_C(0x0000ffff0000ffff);
    return (uint32_t)groups * 10000u + (uint32_t)(groups >> 32u);
}

/* Every 19-digit magnitude fits in a uint64_t. A signed consumer
 * admits 18 digits outright and checks its own limit at 19.
 * Leading zeroes are digits. The caller owns all lexical policy. */
static inline bool cetta_mam_decimal19(const char *p, size_t length, uint64_t *value) {
    if (!length || length > 19u) return false;
    uint64_t v = 0;
    size_t i = 0;
    for (; i + 8u <= length; i += 8u) {
        uint64_t digits;
        if (cetta_mam_decimal_word(p + i, &digits)) return false;
        v = v * UINT64_C(100000000) + cetta_mam_decimal_fold(digits);
    }
    for (; i < length; ++i) {
        uint32_t digit = (uint32_t)(p[i] - '0');
        if (digit > 9u) return false;
        v = v * 10u + digit;
    }
    *value = v;
    return true;
}

typedef enum {
    CETTA_DECIMAL_OTHER, CETTA_DECIMAL_SMALL, CETTA_DECIMAL_LARGE
} CettaDecimalKind;

/* A minus sign and decimal digits. A lexer can impose stricter
 * conditions, such as JSON's single zero, before using this view.
 * The output is written only on a complete small integer. */
static inline CettaDecimalKind cetta_mam_decimal_integer(
        const char *text, size_t length, int64_t *small) {
    bool negative = length && text[0] == '-';
    size_t at = negative ? 1u : 0u;
    if (at == length || (uint32_t)(text[at] - '0') > 9u) return CETTA_DECIMAL_OTHER;
    while (length - at > 19u && text[at] == '0') ++at;
    if (length - at > 19u) {
        /* Overflow does not excuse a malformed suffix. */
        for (; at < length; ++at)
            if ((uint32_t)(text[at] - '0') > 9u) return CETTA_DECIMAL_OTHER;
        return CETTA_DECIMAL_LARGE;
    }
    uint64_t magnitude = 0;
    if (!cetta_mam_decimal19(text + at, length - at, &magnitude)) return CETTA_DECIMAL_OTHER;
    if (magnitude > (uint64_t)INT64_MAX + (negative ? 1u : 0u)) return CETTA_DECIMAL_LARGE;
    *small = negative && magnitude ? -(int64_t)(magnitude - 1) - 1 : (int64_t)magnitude;
    return CETTA_DECIMAL_SMALL;
}

#endif
