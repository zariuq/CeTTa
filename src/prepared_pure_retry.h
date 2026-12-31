#ifndef CETTA_PREPARED_PURE_RETRY_H
#define CETTA_PREPARED_PURE_RETRY_H

#include <stdbool.h>
#include <stdint.h>

/* When to try compiled code again after an attempt that was refused, for one
 * revision of a call. The calls of the pause are run by the ordinary
 * evaluator: this is a hint, and never a result.
 *
 * The pause is as many calls as the attempt was worth to the evaluator (LOST,
 * 0 for one that was refused before it did anything), and it doubles with each
 * refusal after another. So what is done for nothing stays in proportion to
 * the evaluator's own work, also where a recursion comes to the same call at
 * every one of its levels; and what is refused at once is tried at the 1st,
 * 2nd, 4th, 8th ... call (BackoffRetryCost). A run can decline because of one
 * input, so its pauses stop doubling earlier than those of a compiler. */
typedef struct {
    uint64_t skip;
    uint8_t exponent;
} CettaPreparedRetry;

typedef enum {
    CETTA_PREPARED_RETRY_COMPILE,
    CETTA_PREPARED_RETRY_EXECUTE,
} CettaPreparedRetryStage;

/* Takes up to MOST calls of the pause at once and returns how many. */
static inline uint32_t cetta_prepared_retry_skip(CettaPreparedRetry *retry,
                                                 uint32_t most) {
    uint32_t taken = retry->skip < most ? (uint32_t)retry->skip : most;
    retry->skip -= taken;
    return taken;
}

static inline void cetta_prepared_retry_refused(
        CettaPreparedRetry *retry, CettaPreparedRetryStage stage, uint64_t lost) {
    unsigned cap = stage == CETTA_PREPARED_RETRY_EXECUTE ? 8u : 16u;
    unsigned n = retry->exponent < cap ? retry->exponent : cap;
    uint64_t most = UINT64_MAX >> cap;
    retry->skip = ((lost < most ? lost + 1u : most) << n) - 1u;
    retry->exponent = (uint8_t)(n < cap ? n + 1u : n);
}

#endif
