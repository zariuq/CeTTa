#ifndef CETTA_PREPARED_PURE_RETRY_H
#define CETTA_PREPARED_PURE_RETRY_H

#include <stdbool.h>
#include <stdint.h>

/* A scheduling hint for one revision of a call. Every skipped attempt
 * still executes on the ordinary evaluator. There is no stored result.
 * Gaps start at one call and double up to the cap (BackoffRetryCost).
 * A run can decline because of one input, so retry it more frequently. */
typedef struct {
    uint16_t skip;
    uint8_t exponent;
} CettaPreparedRetry;

typedef enum {
    CETTA_PREPARED_RETRY_COMPILE,
    CETTA_PREPARED_RETRY_EXECUTE,
} CettaPreparedRetryStage;

/* Takes up to MOST skipped attempts at once and returns how many. */
static inline uint32_t cetta_prepared_retry_skip(CettaPreparedRetry *retry,
                                                 uint32_t most) {
    uint32_t taken = retry->skip < most ? retry->skip : most;
    retry->skip = (uint16_t)(retry->skip - taken);
    return taken;
}

static inline void cetta_prepared_retry_refused(
        CettaPreparedRetry *retry, CettaPreparedRetryStage stage) {
    unsigned cap = stage == CETTA_PREPARED_RETRY_EXECUTE ? 8u : 16u;
    unsigned n = retry->exponent < cap ? retry->exponent : cap;
    retry->skip = (uint16_t)((UINT32_C(1) << n) - 1u);
    retry->exponent = (uint8_t)(n < cap ? n + 1u : n);
}

#endif
