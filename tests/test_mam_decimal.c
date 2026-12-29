/* Independent scalar readings. Vary every byte of the word including
 * all possible delimiters, with both low and high neighboring bytes. */
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#include <assert.h>
#include <stdlib.h>
#if defined(__unix__) || defined(__APPLE__)
#include <sys/mman.h>
#include <unistd.h>
#endif
#include <stdio.h>
#include "native/mam/cetta_mam_decimal_prefix.h"

static void check(const uint8_t *p) {
    unsigned stop = 0, got;
    uint32_t v = 0;
    while (stop < 8 && p[stop] >= '0' && p[stop] <= '9') {
        v = 10 * v + (p[stop] - '0');
        ++stop;
    }
    uint32_t value = cetta_mam_decimal8((const char *)p, &got);
    assert(got == stop && value == v);
}

/* No sentinel belongs to a field. End each one on the last readable
 * byte and place both ASCII and non-ASCII stops at every position. */
static void check_end(uint8_t *end) {
    for (size_t n = 1; n <= 19; ++n) {
        uint8_t *start = end - n;
        uint64_t expected = 0, out = 0;
        for (size_t i = 0; i < n; ++i) {
            start[i] = '9';
            expected = 10u * expected + 9u;
        }
        assert(cetta_mam_decimal19((const char *)start, n, &out));
        assert(out == expected);
        for (size_t at = 0; at < n; ++at) {
            for (unsigned byte = 0; byte <= 255; ++byte) {
                if (byte >= '0' && byte <= '9') continue;
                start[at] = (uint8_t)byte;
                assert(!cetta_mam_decimal19((const char *)start, n, &out));
                assert(out == expected);
            }
            start[at] = '9';
        }
    }
}

static void exact_lengths(void) {
#ifdef MAP_ANONYMOUS
    long page = sysconf(_SC_PAGESIZE);
    assert(page >= 19);
    uint8_t *pages = mmap(NULL, (size_t)page * 2u, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    assert(pages != MAP_FAILED);
    assert(mprotect(pages + page, (size_t)page, PROT_NONE) == 0);
    check_end(pages + page);
    assert(munmap(pages, (size_t)page * 2u) == 0);
#else
    uint8_t *digits = malloc(19);
    assert(digits);
    check_end(digits + 19);
    free(digits);
#endif
}

int main(void) {
    exact_lengths();
    uint8_t window[32];
    for (unsigned i = 0; i < 8; ++i) {
        for (unsigned pos = 0; pos < 8; ++pos) {
            for (unsigned next = 0; next < 256; ++next) {
                for (unsigned tail = 0; tail < 4; ++tail) {
                    const uint8_t pad[] = {0, 255, '0', '9'};
                    memset(window, pad[tail], sizeof window);
                    for (unsigned j = 0; j < pos; ++j)
                        window[i + j] = '0' + (i + j + next) % 10;
                    window[i + pos] = (uint8_t)next;
                    check(window + i);
                }
            }
        }
    }

    uint64_t value;
    assert(!cetta_mam_decimal19((const char *)window, 0, &value));
    assert(!cetta_mam_decimal19((const char *)window, 20, &value));
    uint32_t seed = 49;
    for (unsigned trial = 0; trial < 1000; ++trial) {
        uint64_t v = 0;
        for (size_t i = 0; i < 19; ++i) {
            seed = seed * 1664525u + 1013904223u;
            uint8_t digit = trial ? seed % 10 : 9;
            window[i] = '0' + digit;
            v = v * 10u + digit;
            assert(cetta_mam_decimal19((const char *)window, i + 1, &value) && value == v);
            window[i] = ':';
            assert(!cetta_mam_decimal19((const char *)window, i + 1, &value));
            window[i] = '0' + digit;
        }
    }
    puts("PASS: decimal prefixes, terminators, unaligned reads and complete fields");
    return 0;
}
