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

#endif
