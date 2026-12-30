#include <stdbool.h>
#define DEFINE_BAD_FN(NAME) int NAME(int *x) { const int *r = x; *x = 3; return *r; }
