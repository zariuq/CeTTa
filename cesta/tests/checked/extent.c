
#include "Owners.h"
#include <stdlib.h>
void owners_failure(void) { _Exit(73); }
void *owners_allocate(size_t n) { return malloc(n); }
void owners_release(void *p) { free(p); }
