#ifndef CETTA_GSLT_SOURCE_H
#define CETTA_GSLT_SOURCE_H

#include <stddef.h>

/* A closed catalog refers to sources by relative logical name. */
typedef struct {
    const char *name;
    const char *bytes;
    size_t length;
} CettaGsltSource;

#endif
