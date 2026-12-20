#ifndef CESTA_ZLIB_H
#define CESTA_ZLIB_H

#include <stddef.h>
#include <stdint.h>

typedef struct {
    const uint8_t *data;
    size_t len;
} ZlibReadBytes;

typedef struct {
    uint8_t *data;
    size_t len;
} ZlibWriteBytes;

typedef struct ZlibDeflater {
    uintptr_t handle;
} ZlibDeflater;

typedef struct ZlibInflater {
    uintptr_t handle;
} ZlibInflater;

ZlibDeflater *cesta_deflater_new(int level);
int cesta_deflater_finish(ZlibDeflater *d, ZlibReadBytes src, ZlibWriteBytes dst, size_t *out_len);
void cesta_deflater_free(ZlibDeflater *d);

ZlibInflater *cesta_inflater_new(void);
int cesta_inflater_finish(ZlibInflater *inf, ZlibReadBytes src, size_t in_len, ZlibWriteBytes dst, size_t *out_len);
void cesta_inflater_free(ZlibInflater *inf);

#endif
