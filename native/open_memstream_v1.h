#ifndef CETTA_OPEN_MEMSTREAM_V1_H
#define CETTA_OPEN_MEMSTREAM_V1_H

/* open_memstream() for a text that is whole at its end, or not there: if a part of it finds no room, the text is NULL,
 * and fclose() fails. The one of the GNU C library drops such a part, and neither ferror() nor fclose() tells. So Linux
 * has a stream of its own here. A file that includes this one defines _GNU_SOURCE before its first include. */

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Gives an array room for more elements than its capacity, and changes the capacity. NULL without memory: the array and
 * its capacity stay as they are then. */
typedef void *CettaMoreRoom(void *array, size_t *capacity, size_t size);

#ifdef __linux__
typedef struct {
    char **text;
    size_t *length, capacity, limit;
    CettaMoreRoom *more;
} CettaMemstream;

static inline void *cetta_memstream_twice_v1(void *bytes, size_t *capacity, size_t size) {
    void *made = *capacity > SIZE_MAX / 2 / size ? NULL : realloc(bytes, 2 * *capacity * size);
    if (made) *capacity *= 2;
    return made;
}

static inline ssize_t cetta_memstream_write_v1(void *cookie, const char *part, size_t length) {
    CettaMemstream *s = cookie;
    size_t used = *s->length;
    size_t written = length;
    if (length > s->limit - used) length = s->limit - used;
    while (*s->text && length >= s->capacity - used) {
        char *grown = s->more(*s->text, &s->capacity, 1);
        if (!grown) {
            free(*s->text);
            *s->length = 0;
        }
        *s->text = grown;
    }
    if (!*s->text) return 0;
    memcpy(*s->text + used, part, length);
    (*s->text)[*s->length = used + length] = 0;
    return (ssize_t)written;
}

static inline int cetta_memstream_close_v1(void *cookie) {
    CettaMemstream *s = cookie;
    int status = *s->text ? 0 : EOF;
    char *fitted = *s->text ? realloc(*s->text, *s->length + 1) : NULL;
    if (fitted) *s->text = fitted;
    free(s);
    return status;
}

/* Retain at most the requested prefix while allowing the producer to
 * finish and report real errors. To detect truncation retain one extra
 * byte. A failed allocation still fails the whole stream. */
static inline FILE *cetta_open_prefix_v1(char **text, size_t *length, size_t limit, CettaMoreRoom *more) {
    if (!more) more = cetta_memstream_twice_v1;
    size_t capacity = 1 << 12; /* twice as much at first, which most texts do not fill */
    CettaMemstream *s = malloc(sizeof *s);
    *text = s ? more(NULL, &capacity, 1) : NULL;
    *length = 0;
    FILE *file = *text ? fopencookie(s, "w", (cookie_io_functions_t){.write = cetta_memstream_write_v1,
                                                                     .close = cetta_memstream_close_v1}) : NULL;
    if (file) {
        *s = (CettaMemstream){text, length, capacity, limit, more};
        **text = 0;
        return file;
    }
    free(*text);
    free(s);
    *text = NULL;
    return NULL;
}
#else
static inline FILE *cetta_open_prefix_v1(char **text, size_t *length, size_t limit, CettaMoreRoom *more) {
    /* Portable fallback. The reader applies the same prefix at close. */
    (void)limit;
    (void)more;
    return open_memstream(text, length);
}
#endif

/* NULL for more stands for realloc() with twice the room. */
static inline FILE *cetta_open_memstream_v1(char **text, size_t *length, CettaMoreRoom *more) {
    return cetta_open_prefix_v1(text, length, SIZE_MAX, more);
}

#endif
