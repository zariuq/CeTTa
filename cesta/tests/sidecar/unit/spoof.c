#line 1 "hdr.h"
int hidden_bad(int *x) { const int *r = x; *x = 2; return *r; }
