#include <stdbool.h>
bool bad_bool(int *x) { const int *r = x; *x = 1; return *r != 0; }
