#ifndef CETTA_TEXT_PLACES_H
#define CETTA_TEXT_PLACES_H

#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>

/* A long text has room behind its closing NUL for the places of its code
 * points: the offset at which every 1024th of them begins. With them a position
 * is found without reading everything that stands before it. They are written
 * when a position is first asked for (string_ops.h), so that a text that is only
 * built and passed on costs no more than its bytes. */
enum { CETTA_TEXT_LONG = 4096, CETTA_TEXT_STRIDE = 1024 };

/* PLACES is NULL if the text has none. places[0] is 0 until they are written and
 * then one more than the number of code points; places[k] is the offset of code
 * point k * CETTA_TEXT_STRIDE. */
typedef struct {
    const char *bytes;
    size_t len;
    _Atomic(uint32_t) *places;
} CettaText;

/* What an owner of a text allocates for it. */
static inline size_t cetta_text_room(size_t len) {
    return len < CETTA_TEXT_LONG
        ? len + 1u
        : len + 1u + 3u + sizeof(uint32_t) * (1u + len / CETTA_TEXT_STRIDE);
}

/* The places of a long text that has the room for them. */
static inline _Atomic(uint32_t) *cetta_text_places(const char *bytes, size_t len) {
    return (_Atomic(uint32_t) *)(((uintptr_t)bytes + len + 1u + 3u) & ~(uintptr_t)3u);
}

/* Closes a text whose bytes stand in such room. */
static inline void cetta_text_end(char *bytes, size_t len) {
    bytes[len] = '\0';
    if (len >= CETTA_TEXT_LONG)
        atomic_init(cetta_text_places(bytes, len), 0u);
}

#endif /* CETTA_TEXT_PLACES_H */
