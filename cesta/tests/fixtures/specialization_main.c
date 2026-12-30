#include <stdint.h>
#include <stddef.h>
uint64_t match_specialized(const uint64_t *row, size_t n);
int main(void) {
    uint64_t good[3] = {11, 22, 33};
    uint64_t bad[3] = {11, 99, 33};
    if (match_specialized(good, 3) != 73u) return 1;
    if (match_specialized(bad, 3) != 0u) return 2;
    if (match_specialized(good, 2) != 0u) return 3;
    return 0;
}
