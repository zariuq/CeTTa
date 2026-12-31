#include "cesta_zlib.h"

static int roundtrip_zlib(void) {
    uint8_t plain[32] = "cesta checked zlib stream wrap!";
    uint8_t compressed[128] = {0};
    uint8_t restored[32] = {0};
    size_t comp_len = 0;
    size_t out_len = 0;

    ZlibDeflater *def = cesta_deflater_new(6);
    if (!def) return 1;
    ZlibReadBytes in_view = {plain, 31};
    ZlibWriteBytes comp_view = {compressed, sizeof(compressed)};
    int drc = cesta_deflater_finish(def, in_view, comp_view, &comp_len);
    cesta_deflater_free(def);
    if (drc != 0 || comp_len == 0 || comp_len > sizeof(compressed)) return 2;

    ZlibInflater *inf = cesta_inflater_new();
    if (!inf) return 3;
    ZlibReadBytes comp_in = {compressed, sizeof(compressed)};
    ZlibWriteBytes out_view = {restored, 31};
    int irc = cesta_inflater_finish(inf, comp_in, comp_len, out_view, &out_len);
    cesta_inflater_free(inf);
    if (irc != 0 || out_len != 31) return 4;
    for (size_t i = 0; i < 31; ++i) {
        if (restored[i] != plain[i]) return 5;
    }
    return 0;
}

int main(void) {
    return roundtrip_zlib();
}
