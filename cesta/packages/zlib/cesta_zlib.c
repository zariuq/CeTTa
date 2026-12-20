#include "cesta_zlib.h"
#include "cesta_zlib_abi.h"

#include <limits.h>
#include <stdlib.h>

ZlibDeflater *cesta_deflater_new(int level) {
    ZlibDeflater *d = (ZlibDeflater *)calloc(1, sizeof(*d));
    z_stream *st = (z_stream *)calloc(1, sizeof(*st));
    if (!d || !st) {
        free(st);
        free(d);
        return NULL;
    }
    if (deflateInit(st, level) != Z_OK) {
        free(st);
        free(d);
        return NULL;
    }
    d->handle = (uintptr_t)st;
    return d;
}

int cesta_deflater_finish(ZlibDeflater *d, ZlibReadBytes src, ZlibWriteBytes dst, size_t *out_len) {
    *out_len = 0;
    if (!d || !d->handle || src.len > (size_t)UINT_MAX || dst.len > (size_t)UINT_MAX) return -1;
    z_stream *st = (z_stream *)d->handle;
    st->next_in = (Bytef *)(uintptr_t)src.data;
    st->avail_in = (uInt)src.len;
    st->next_out = (Bytef *)dst.data;
    st->avail_out = (uInt)dst.len;
    int rc = deflate(st, Z_FINISH);
    size_t produced = dst.len - (size_t)st->avail_out;
    st->next_in = NULL;
    st->avail_in = 0;
    st->next_out = NULL;
    st->avail_out = 0;
    if (rc != Z_STREAM_END) return -1;
    *out_len = produced;
    return 0;
}

void cesta_deflater_free(ZlibDeflater *d) {
    if (!d) return;
    z_stream *st = (z_stream *)d->handle;
    if (st) {
        deflateEnd(st);
        free(st);
    }
    d->handle = 0;
    free(d);
}

ZlibInflater *cesta_inflater_new(void) {
    ZlibInflater *inf = (ZlibInflater *)calloc(1, sizeof(*inf));
    z_stream *st = (z_stream *)calloc(1, sizeof(*st));
    if (!inf || !st) {
        free(st);
        free(inf);
        return NULL;
    }
    if (inflateInit(st) != Z_OK) {
        free(st);
        free(inf);
        return NULL;
    }
    inf->handle = (uintptr_t)st;
    return inf;
}

int cesta_inflater_finish(ZlibInflater *inf, ZlibReadBytes src, size_t in_len, ZlibWriteBytes dst, size_t *out_len) {
    *out_len = 0;
    if (!inf || !inf->handle || in_len > src.len || in_len > (size_t)UINT_MAX || dst.len > (size_t)UINT_MAX)
        return -1;
    z_stream *st = (z_stream *)inf->handle;
    st->next_in = (Bytef *)(uintptr_t)src.data;
    st->avail_in = (uInt)in_len;
    st->next_out = (Bytef *)dst.data;
    st->avail_out = (uInt)dst.len;
    int rc = inflate(st, Z_FINISH);
    size_t produced = dst.len - (size_t)st->avail_out;
    st->next_in = NULL;
    st->avail_in = 0;
    st->next_out = NULL;
    st->avail_out = 0;
    if (rc != Z_STREAM_END) return -1;
    *out_len = produced;
    return 0;
}

void cesta_inflater_free(ZlibInflater *inf) {
    if (!inf) return;
    z_stream *st = (z_stream *)inf->handle;
    if (st) {
        inflateEnd(st);
        free(st);
    }
    inf->handle = 0;
    free(inf);
}
