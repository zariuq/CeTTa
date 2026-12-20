#ifndef CETTA_INT8_SCREEN_KERNEL_H
#define CETTA_INT8_SCREEN_KERNEL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Internal interface for the tensor and record indexes. The codes passed to
 * the prepared dot come from the quantizer and use its admitted width. */
typedef int32_t (*CettaInt8Dot)(const int8_t *, const int8_t *, size_t, uint32_t);
bool cetta_int8_quantize(const double *x, size_t width, int8_t *codes,
    double *scale, double *error, double *copy_norm, double *norm);
bool cetta_int8_screen_admitted(size_t width);
CettaInt8Dot cetta_int8_prepare_dot(const int8_t *query, size_t width, uint32_t *correction);
#endif
