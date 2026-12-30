#pragma once

#include "tisa_x86.h"

/* Development comparisons return 0 for agreement, 1 for a disagreement
 * or missed expectation, and 2 for a fixture or setup failure. */
int tisa_compare_cases(const char *path, const TcIsaProgram *p, const TcIsaX86 *image,
                       bool quiet);
