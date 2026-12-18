#ifndef CETTA_BYTE_SOURCE_H
#define CETTA_BYTE_SOURCE_H

/* A byte cursor is an absolute offset. It survives buffer growth and
 * lookahead. Parsers can freely revisit positions from the last commit.
 * A span borrowed from the buffer lasts until the next read. */
#include "utf8.h"
#include <stdlib.h>
#include <string.h>

/* Positive byte count, zero at EOF, negative on failure. Short reads
 * are useful input and never imply EOF. */
typedef ptrdiff_t (*CettaReadChunk)(void *context, uint8_t *target, size_t room);
typedef enum {
    CETTA_BYTE_OPEN, CETTA_BYTE_EOF, CETTA_BYTE_IO, CETTA_BYTE_MEMORY, CETTA_BYTE_POSITION
} CettaByteStatus;

typedef struct {
    CettaReadChunk read;
    void *context;
    uint8_t *data;
    size_t base, committed, end, capacity;
    CettaByteStatus status;
} CettaByteWindow;

/* Borrow either a fixed span or a window owned by the reader. */
typedef struct {
    const uint8_t *bytes;
    size_t len;
    CettaByteWindow *window;
} CettaByteSource;

static inline void cetta_byte_window_free(CettaByteWindow *w) {
    free(w->data);
    *w = (CettaByteWindow){0};
}

static inline size_t cetta_byte_source_end(CettaByteSource s) {
    return s.window ? s.window->end : s.len;
}

static inline bool cetta_byte_commit(CettaByteSource s, size_t pos) {
    if (!s.window) return pos <= s.len;
    if (pos < s.window->committed || pos > s.window->end) return false;
    s.window->committed = pos;
    return true;
}

/* Move a live suffix only when the buffer fills. Growth is amortized
 * over a long item even when a short committed prefix precedes it. */
static inline bool cetta_byte_refill(CettaByteWindow *w) {
    if (w->status != CETTA_BYTE_OPEN) return false;
    if (!w->read) { w->status = CETTA_BYTE_IO; return false; }
    size_t used = w->end - w->base;
    if (used == w->capacity && w->committed > w->base) {
        used = w->end - w->committed;
        if (used) memmove(w->data, w->data + (w->committed - w->base), used);
        w->base = w->committed;
    }
    if (used == w->capacity) {
        size_t cap = used ? 2 * used : 16384;
        uint8_t *data = cap > used ? realloc(w->data, cap) : NULL;
        if (!data) { w->status = CETTA_BYTE_MEMORY; return false; }
        w->data = data;
        w->capacity = cap;
    }
    size_t room = w->capacity - used;
    if (room > SIZE_MAX - w->end) room = SIZE_MAX - w->end;
    if (room > PTRDIFF_MAX) room = PTRDIFF_MAX;
    if (!room) { w->status = CETTA_BYTE_POSITION; return false; }
    ptrdiff_t got = w->read(w->context, w->data + used, room);
    if (!got) { w->status = CETTA_BYTE_EOF; return false; }
    if (got < 0 || (size_t)got > room) { w->status = CETTA_BYTE_IO; return false; }
    w->end += (size_t)got;
    return true;
}

static inline bool cetta_byte_available(CettaByteSource s, size_t pos) {
    CettaByteWindow *w = s.window;
    if (!w) return pos < s.len;
    if (pos < w->committed) { w->status = CETTA_BYTE_POSITION; return false; }
    while (pos >= w->end)
        if (!cetta_byte_refill(w)) return false;
    return true;
}

/* Requires a successful availability check at pos. */
static inline const uint8_t *cetta_byte_at(CettaByteSource s, size_t pos) {
    return s.window ? s.window->data + (pos - s.window->base) : s.bytes + pos;
}

/* On an incomplete UTF-8 prefix request only the next missing byte.
 * Invalid bytes round trip individually as U+DC80..U+DCFF. Callers
 * requiring strict UTF-8 can reject these values. */
static inline size_t cetta_byte_scalar(CettaByteSource s, size_t pos, uint32_t *scalar) {
    if (!cetta_byte_available(s, pos)) return 0;
    for (;;) {
        const uint8_t *b = cetta_byte_at(s, pos);
        size_t n = cetta_byte_source_end(s) - pos;
        if (*b < 0x80) { *scalar = *b; return 1; }
        uint32_t width;
        if (cetta_utf8_decode_one(b, n, 0, scalar, &width)) return width;
        if (s.window && cetta_utf8_incomplete_prefix(b, n) &&
            s.window->status == CETTA_BYTE_OPEN) {
            cetta_byte_refill(s.window);
            continue;
        }
        *scalar = 0xdc00u + *b;
        return 1;
    }
}

#endif
