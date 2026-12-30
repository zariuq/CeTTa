#ifndef CETTA_MAM_MEASURE_H
#define CETTA_MAM_MEASURE_H

#include <stdbool.h>
#include <stdint.h>

/* A measure of two pieces is a + b*|left| + c*|right|. An affine
 * identity holds on all splits if its coefficients agree after
 * substitution of |left|+|right| for the original length. See
 * MeasuredRows.Measure.balanced_iff and SplitMeasure.affine_iff_slide.
 * Overflow loses the proof. */
typedef struct {
    uint32_t constant, left, right;
} CettaMamMeasure;

static inline bool cetta_mam_measure_add(CettaMamMeasure x, CettaMamMeasure y,
                                         CettaMamMeasure *sum) {
    if (UINT32_MAX - x.constant < y.constant || UINT32_MAX - x.left < y.left ||
        UINT32_MAX - x.right < y.right)
        return false;
    *sum = (CettaMamMeasure){x.constant + y.constant, x.left + y.left, x.right + y.right};
    return true;
}

static inline bool cetta_mam_measure_equal(CettaMamMeasure x, CettaMamMeasure y) {
    return x.constant == y.constant && x.left == y.left && x.right == y.right;
}

/* Return a measure of the original input alone. A second check at
 * the call site compares the resulting number with the actual operand. */
static inline bool cetta_mam_measure_invariant(CettaMamMeasure law, uint64_t length,
                                               int64_t *value) {
    if (!law.left || law.left != law.right ||
        length > ((uint64_t)INT64_MAX - law.constant) / law.left)
        return false;
    *value = (int64_t)(law.constant + length * law.left);
    return true;
}

#endif
