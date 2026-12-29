#ifndef CETTA_MAM_DECIMAL_PREFIX_H
#define CETTA_MAM_DECIMAL_PREFIX_H

#include "cetta_mam_decimal.h"

/* A streaming reader needs the position of a delimiter. A reader
 * given a complete slice can use the word flags directly. */
static inline unsigned cetta_mam_decimal_position(uint64_t stop) {
#if defined(__GNUC__) || defined(__clang__)
    return stop ? (unsigned)__builtin_ctzll(stop) / 8u : 8u;
#else
    /* The isolated flag selects one byte of 08 07 ... 01. With
     * no flag this product is zero and all eight lanes are digits. */
    uint64_t unit = (stop & (UINT64_C(0) - stop)) >> 7;
    return 8u - (unsigned)((unit * UINT64_C(0x0807060504030201)) >> 56);
#endif
}

/* The caller supplies eight readable bytes. Only the leading run
 * contributes to the result. A zero-length run consumes no input. */
static inline uint32_t cetta_mam_decimal8(const char *p, unsigned *length) {
    uint64_t digits;
    uint64_t stop = cetta_mam_decimal_word(p, &digits);
    unsigned n = cetta_mam_decimal_position(stop);
    *length = n;
    return n ? cetta_mam_decimal_fold(digits << (8u * (8u - n))) : 0u;
}

#endif
