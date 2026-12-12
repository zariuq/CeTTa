#ifndef CESTA_ZLIB_ABI_H
#define CESTA_ZLIB_ABI_H

#include <zlib.h>

/* Exposes upstream z_stream layout to cesta lock's structural ABI hash without
   pulling system header inline wrappers into checked client translation units. */
typedef struct CestaZlibAbiPin {
    z_stream stream;
} CestaZlibAbiPin;

#endif
