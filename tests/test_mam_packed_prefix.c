/* Compact a column in independent cuts, comparing every virtual
 * position with the original after every advance and append. */
#include <assert.h>
#include <stdio.h>
#include <string.h>

#include "native/mam/cetta_mam_packed_prefix.h"

enum { ROWS = 4099, WORDS = (ROWS + 63) / 64 };
static uint32_t seed = 26713021;
static uint32_t pick(void) {
    seed ^= seed << 13;
    seed ^= seed >> 17;
    seed ^= seed << 5;
    return seed;
}

static uint32_t expected(uint32_t pos) {
    return pos % 19u == 0 ? 17u : pos ^ UINT32_C(0x55AA55AA);
}

static bool selected(const uint64_t *bits, size_t words, uint32_t pos) {
    return pos / 64 < words && (bits[pos / 64] >> (pos % 64) & 1);
}

static void trial(const uint64_t *bits, size_t words, uint32_t width) {
    CettaMamPackedPrefix p = {0};
    uint32_t values[ROWS], old[ROWS];
    assert(cetta_mam_packed_init(&p, bits, words));
    uint32_t used = 0, permanent = 0;
    for (uint32_t start = 0; start < ROWS;) {
        uint32_t stop = start + (width ? width : 1 + pick() % 203);
        if (stop > ROWS) stop = ROWS;
        for (uint32_t i = start; i < stop; ++i) {
            uint32_t address = cetta_mam_packed_size(&p, i);
            assert(address == used && address <= i);
            values[used++] = expected(i);
        }
        for (unsigned phase = 0; phase < 2; ++phase) {
            if (phase) {
                assert(cetta_mam_packed_seal(&p, values, stop));
                assert(cetta_mam_packed_seal(&p, values, stop));
                assert(!cetta_mam_packed_seal(&p, values, stop - 1));
                assert(!memcmp(old, values, permanent * sizeof(*values)));
            }
            uint32_t next = 0;
            for (uint32_t i = 0; i < stop; ++i) {
                uint32_t j;
                bool kept = !phase && i >= start;
                kept = kept || selected(bits, words, i);
                assert(cetta_mam_packed_at(&p, i, &j) == kept);
                if (kept) {
                    assert(j == next && j <= i && values[j] == expected(i));
                    ++next;
                }
            }
            assert(next == cetta_mam_packed_size(&p, stop));
            used = next;
        }
        memcpy(old, values, used * sizeof(*values));
        permanent = used;
        start = stop;
    }
    cetta_mam_packed_free(&p);
    assert(!p.cut && !p.skipped && !p.before && !p.bits);
}

int main(void) {
    CettaMamPackedPrefix empty = {0};
    assert(!cetta_mam_packed_init(&empty, NULL, 1));
    assert(cetta_mam_packed_seal(&empty, NULL, 0));
    uint64_t bits[WORDS] = {0};
    trial(NULL, 0, 64);
    trial(bits, WORDS, 65);
    memset(bits, 255, sizeof(bits));
    trial(bits, WORDS, 63);
    for (unsigned round = 0; round < 64; ++round) {
        for (unsigned i = 0; i < WORDS; ++i) {
            uint64_t w = (uint64_t)pick() << 32;
            w |= pick();
            bits[i] = w;
            uint32_t n = 0;
            for (unsigned b = 0; b < 64; ++b) {
                assert(cetta_mam_rank_below(w, b) == n);
                n += (uint32_t)(w >> b & 1);
            }
            assert(n == cetta_mam_popcount(w));
        }
        trial(bits, round & 1 ? WORDS : pick() % WORDS, round == 1 ? 1 : 0);
    }
    puts("PASS: packed prefix, open suffix, earlier roots and sparse word ranks");
    return 0;
}
