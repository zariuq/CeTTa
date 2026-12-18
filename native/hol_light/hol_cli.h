#ifndef CETTA_HOL_CLI_H
#define CETTA_HOL_CLI_H

#include "hol_replay.h"
#include "checked.h"
#include <stdio.h>

/* Borrow the descriptor. The caller owns the returned replay, including
 * a refused or interrupted prefix. Host failures are reported separately. */
HolReplay *cetta_hol_read_stream(HolKernel *kernel, int fd,
                                HolAxiomPolicy policy, HolStatus *status);
HolKernel *cetta_hol_open(const HolConfig *, CettaProofEngines, HolStatus *);
int cetta_hol_run_file(const char *path, HolAxiomPolicy policy, uint64_t fuel, uint32_t max_depth,
                       bool count_only, bool no_results, bool statistics, CettaProofEngines engines);

#endif
