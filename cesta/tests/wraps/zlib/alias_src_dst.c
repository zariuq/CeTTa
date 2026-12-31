#include "cesta_zlib.h"
int bad_alias(void) {
    ZlibDeflater *d = cesta_deflater_new(6);
    if (!d) return 1;
    uint8_t buf[32] = {0};
    ZlibReadBytes src = {buf, 16};
    ZlibWriteBytes dst = {buf, 32};
    size_t n = 0;
    int rc = cesta_deflater_finish(d, src, dst, &n);
    cesta_deflater_free(d);
    return rc;
}
