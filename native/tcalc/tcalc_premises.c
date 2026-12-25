/* The pinned reader of premises (reference/tcalc_premises.c) with the memory of the calculus. */
#include "tcalc_memory.h"
#include <stdlib.h>
#define malloc(bytes) tc_memory(NULL, bytes, 1)
#define calloc(count, size) tc_memory_zero(count, size)
#define realloc(old, bytes) tc_memory(old, bytes, 1)
#define abort tc_out_of_memory
#include "reference/tcalc_premises.c"
