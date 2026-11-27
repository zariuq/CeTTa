#ifndef CETTA_LEAN_COMPILED_H
#define CETTA_LEAN_COMPILED_H

#include "lean_tcalc_execution.h"

extern bool cetta_lean_execution(tr_ctx *, const char *, lean_tcalc_execution *, char *, size_t)
    __attribute__((weak));

#endif
