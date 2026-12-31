
#include "Owners.h"
#include <stdio.h>
int main(void) {
    void *const p = owners_allocate(37);
    if (!p) return 2;
    size_t n = __builtin_object_size(p, 0);
    owners_release(p);
    printf("%zu\n", n);
    if (CESTA_CHECKED_OPTIMIZE) return n != 37;
    return n != (size_t)-1;
}
