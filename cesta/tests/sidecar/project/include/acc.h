#ifndef ACC_H
#define ACC_H
#include <stdint.h>
typedef struct { const uint32_t *items; uint32_t count; uint32_t pos; } Acc;
const uint32_t *acc_peek(const Acc *a);
void acc_advance(Acc *a);
#endif
