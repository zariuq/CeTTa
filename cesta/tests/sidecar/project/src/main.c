#include "acc.h"
uint32_t run_acc(Acc *a) {
    uint32_t total = 0;
    for (uint32_t i = 0; i < 4; ++i) {
        const uint32_t *p = acc_peek(a);
        if (!p) break;
        total += *p;
        acc_advance(a);
    }
    return total;
}
int main(void) {
    static const uint32_t nums[3] = {10, 20, 30};
    Acc a = {nums, 3, 0};
    return run_acc(&a) != 30;
}
