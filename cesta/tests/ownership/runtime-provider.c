
#include <stdlib.h>
#include <assert.h>
static unsigned allocations, releases, live;
void *reserve(unsigned long n) {
#if FAIL_ALLOCATION
    (void)n;
    return NULL;
#else
    void *p = malloc(n);
    if (p) { ++allocations; ++live; }
    return p;
#endif
}
void dispose(void *p) {
    if (p) { assert(live == 1); --live; ++releases; }
    free(p);
}
typedef struct { unsigned char *data; size_t len; } WriteView;
void consume_buffer(WriteView buffer) { dispose(buffer.data); }
extern int f(void);
int main(void) {
    int result = f();
#if VALUE_ONLY
    assert(result == EXPECTED && allocations == 0 && releases == 0 && live == 0);
#elif FAIL_ALLOCATION
    assert(result == 0 && allocations == 0 && releases == 0 && live == 0);
#else
    assert(result == EXPECTED && allocations == 1 && releases == 1 && live == 0);
#endif
    return 0;
}
