/* Texts that are written into memory (tc_text_open). At its end a text is whole, or the end says that a part found no
 * room. Each request for memory is refused once here, whoever makes it, the C library as well: alone, with some of the
 * next ones, and with all of them, with a reserve and without one. */
#include "tcalc_memory.h"
#include "refused_requests.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static size_t requests, refused_at = SIZE_MAX, refused_count;
static bool refuse(size_t bytes) { return bytes && ++requests >= refused_at && requests - refused_at < refused_count; }

/* A character, a word or a line at a time, and then more at once than there is by then. */
enum { PARTS = 3000, AT_ONCE = 100000 };
static char expected[4 * AT_ONCE], part[64], at_once[AT_ONCE];
static size_t length;

static void put(FILE *out, const char *bytes, size_t count) {
    if (out && count == 1) fputc(*bytes, out);
    else if (out) fwrite(bytes, 1, count, out);
    else {
        assert(length + count < sizeof expected);
        memcpy(expected + length, bytes, count);
        length += count;
    }
}

static void write_all(FILE *out) {
    for (unsigned i = 0; i < PARTS; ++i) {
        put(out, "(", 1);
        put(out, part, (size_t)snprintf(part, sizeof part, "part %u", i));
        put(out, ")\n", 2);
    }
    put(out, at_once, sizeof at_once);
    put(out, ")", 1);
}

int main(void) {
    char *text = NULL;
    size_t got = 0;
    FILE *out = tc_text_open(&text, &got);
    assert(out && tc_text_close(out) && text && !*text && !got);
    free(text);
    memset(at_once, 'x', sizeof at_once);
    write_all(NULL);

    size_t whole = 0, short_of_memory = 0, made = SIZE_MAX;
    static const size_t counts[] = {0, 1, 2, 5, SIZE_MAX};
    for (size_t c = 0; c < sizeof counts / sizeof *counts; ++c)
        for (int reserve = 0; reserve < 2; ++reserve)
            for (size_t at = 1; at <= (c ? made : 1); ++at) {
                if (reserve) tc_memory_reserve();
                else tc_memory_refused();
                requests = 0;
                refused_at = at;
                refused_count = counts[c];
                text = NULL;
                out = tc_text_open(&text, &got);
                if (out) write_all(out);
                bool said = out && tc_text_close(out);
                refused_at = SIZE_MAX;
                if (!c) made = requests;
                if (said) {
                    if (got != length || memcmp(text, expected, length) || text[length]) {
                        printf("FAIL: request %zu of %zu refused, and %zu of %zu bytes are there without a word\n", at, made, got, length);
                        return 1;
                    }
                    ++whole;
                } else {
                    assert(c);
                    ++short_of_memory;
                }
                free(text);
            }
    assert(made > 4 && short_of_memory);
    printf("PASS: a text in memory is whole or its end says so (%zu requests, %zu texts whole, %zu times without memory)\n",
           made, whole, short_of_memory);
    return 0;
}
