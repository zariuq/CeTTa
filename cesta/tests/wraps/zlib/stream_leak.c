#include "cesta_zlib.h"
int leak(void) { ZlibDeflater *d = cesta_deflater_new(6); if (!d) return 1; return 0; }
