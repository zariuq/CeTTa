#ifndef CETTA_GSLT_VALUE_H
#define CETTA_GSLT_VALUE_H

#include "gslt.h"
#include "presentation.h"
#include <stdatomic.h>

struct CettaGslt {
    CeArena arena;
    CeGrammar grammar;
    Theory theory;
    CettaGsltReading reading;
    atomic_size_t users;
};

/* A separate observer can hold the language beyond the caller's lifetime. */
bool cetta_gslt_retain(CettaGslt *language);
#endif
