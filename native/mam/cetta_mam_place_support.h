#ifndef CETTA_MAM_PLACE_SUPPORT_H
#define CETTA_MAM_PLACE_SUPPORT_H

#include <stdint.h>

/* A block describes the slots base..base+31, with base divisible by
 * 32. Dropping up to 32 leading binders sends a slot to the block at
 * the same base or its predecessor. The upper word is the former,
 * the lower word the latter. At base zero the lower word disappears.
 * Inputs with the same base can be combined by bitwise OR after
 * discharging each input along its own edge. */
typedef struct { uint32_t base, bits; } CettaMamSupportBlock;

static inline uint64_t cetta_mam_support_discharge(uint32_t bits, unsigned drop) {
    return (uint64_t)bits << (32u - drop);
}

/* Visit distinct bases in increasing order. Start with an empty
 * pending block. Supply two output slots separate from pending. Each
 * call returns the nonempty finalized blocks in order. At the end
 * also emit pending if nonempty. No block can arrive later than the
 * next base, even if an input has gaps. */
static inline unsigned cetta_mam_support_join(CettaMamSupportBlock *pending,
                                              uint32_t base, uint64_t pair,
                                              CettaMamSupportBlock output[2]) {
    uint32_t lower = (uint32_t)pair;
    unsigned n = 0;
    if (base && pending->base == base - 32u)
        lower |= pending->bits;
    else if (pending->bits)
        output[n++] = *pending;
    if (base && lower) output[n++] = (CettaMamSupportBlock){base - 32u, lower};
    *pending = (CettaMamSupportBlock){base, (uint32_t)(pair >> 32)};
    return n;
}

/* Dual of discharge/join for weakening across `lift` inner binders:
 * shifting block (base, bits) up by `lift` splits it into at most two
 * adjacent 32-bit blocks at nb = (base + lift) & ~31 and nb + 32.
 * Visit distinct input blocks in strictly increasing base order with an
 * initially zeroed pending block; returns 0..2 finalized nonempty blocks
 * in ascending order (or UINT32_MAX on 32-bit index overflow). At the
 * end emit pending if pending->bits != 0. */
static inline unsigned cetta_mam_support_shift_up(CettaMamSupportBlock *pending,
                                                  uint32_t base, uint32_t bits,
                                                  uint32_t lift,
                                                  CettaMamSupportBlock output[2]) {
    if (!bits) return 0;
    uint64_t shifted = (uint64_t)base + lift;
    if (shifted > UINT32_MAX - 64u) return UINT32_MAX;
    uint32_t nb = (uint32_t)shifted & ~UINT32_C(31);
    uint32_t rem = (uint32_t)shifted & 31u;
    uint32_t lo = bits << rem;
    uint32_t hi = rem ? (bits >> (32u - rem)) : 0;
    unsigned n = 0;
    if (pending->bits && nb == pending->base) {
        pending->bits |= lo;
    } else {
        if (pending->bits) output[n++] = *pending;
        *pending = (CettaMamSupportBlock){nb, lo};
    }
    if (hi) {
        if (pending->bits) output[n++] = *pending;
        *pending = (CettaMamSupportBlock){nb + 32u, hi};
    }
    return n;
}

#endif
