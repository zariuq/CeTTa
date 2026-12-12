/* tcalc_space.h - a tcalc run whose atoms live in a native CeTTa space.
 *
 *   cetta --lang tcalc --space-engine native FILE
 *
 * runs FILE as `cetta --lang tcalc FILE` does and prints the same lines, its
 * states' atoms held as CeTTa terms in one native space and matched through
 * that space's scan and indexes (tcalc_space.c).  An interpretation whose run
 * the space does not hold is explored on tcalc's own store, with the same
 * lines printed. */
#ifndef CETTA_TCALC_SPACE_H
#define CETTA_TCALC_SPACE_H

#include "../../src/space_match_backend.h"

/* Exit status as cetta_tcalc_run_file's.  ENGINE is a native engine. */
int cetta_tcalc_space_run_file(const char *path, const char *profile, const char *version,
                               const char *syntax, SpaceEngine engine);
int cetta_tcalc_default_run_file(const char *path, const char *profile, const char *version,
                                 const char *syntax);

#endif
