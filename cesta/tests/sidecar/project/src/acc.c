#include "acc.h"
static uint32_t clamp_next(uint32_t pos, uint32_t count) { return pos < count ? pos + 1u : pos; }
const uint32_t *acc_peek(const Acc *a) { return a->pos < a->count ? a->items : 0; }
void acc_advance(Acc *a) { a->pos = clamp_next(a->pos, a->count); }
