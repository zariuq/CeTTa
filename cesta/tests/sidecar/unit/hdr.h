#include <stdint.h>
static inline int unused_hdr_inline(int *p) { const int *r = p; *p = 1; return *r; }
static inline int used_hdr_inline(int x) { return x + 1; }
