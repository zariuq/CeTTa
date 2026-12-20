#ifndef CETTA_TCALC_BINARY_H
#define CETTA_TCALC_BINARY_H

#include "tcalc_core.h"

/* Every rule contributes its first work pattern. A nonzero output denotes
 * an unconditional one-work-atom replacement without further store effects. */
typedef struct {
    TcTerm input, output;
    uint32_t locals;
} TcWorkEquation;

typedef struct {
    TcTerm multiply, zero, even, odd, returned;
} TcBinaryProduct;

size_t tc_binary_plans(const TcTerms *terms, const TcWorkEquation *rules, size_t count,
                       TcBinaryProduct **products);

typedef enum {
    TC_PRODUCT_ORDINARY, TC_PRODUCT_COMPLETE, TC_PRODUCT_BUDGET, TC_PRODUCT_MEMORY
} TcProductStatus;

bool tc_binary_word_sized(const TcTerms *terms, const TcBinaryProduct *plan, TcTerm number);
TcProductStatus tc_binary_product(TcTerms *terms, const TcBinaryProduct *plan,
                                  TcTerm left, TcTerm right, size_t budget,
                                  TcTerm *result, size_t *firings);

#endif
