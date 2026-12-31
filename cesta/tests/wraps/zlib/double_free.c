#include "cesta_zlib.h"
void dbl(void) { ZlibInflater *i = cesta_inflater_new(); if (!i) return; cesta_inflater_free(i); cesta_inflater_free(i); }
