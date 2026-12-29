#ifndef CETTA_MAM_DECIMAL_USES_H
#define CETTA_MAM_DECIMAL_USES_H

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

/* A conservative last-use map for zero-based rows, at most one new row
 * per line. Count every maximal run of decimal digits, even in comments
 * or strings. A reference on line k can only name a row below k.
 * The owner supplies the same bytes, in order, and accounts separately
 * for implicit dependencies. This map can suggest drops, never bindings. */
typedef struct {
    uint32_t *last;
    size_t capacity;
    uint32_t line, number;
    bool digits, ignored, sealed;
} CettaMamDecimalUses;

static inline void cetta_mam_uses_free(CettaMamDecimalUses *u) {
    free(u->last);
    *u = (CettaMamDecimalUses){0};
}

static inline bool cetta_mam_uses_end_number(CettaMamDecimalUses *u) {
    if (u->digits && !u->ignored && u->number < u->line) {
        size_t n = u->number;
        if (n >= u->capacity) {
            size_t cap = n + n / 8 + 1024;
            if (cap <= n || cap > SIZE_MAX / sizeof(*u->last)) return false;
            uint32_t *next = realloc(u->last, cap * sizeof(*next));
            if (!next) return false;
            memset(next + u->capacity, 0, (cap - u->capacity) * sizeof(*next));
            u->last = next;
            u->capacity = cap;
        }
        u->last[n] = u->line;
    }
    u->number = 0;
    u->digits = u->ignored = false;
    return true;
}

static inline bool cetta_mam_uses_feed(CettaMamDecimalUses *u, const char *text, size_t length) {
    if (u->sealed) return false;
    if (!u->line) u->line = 1;
    for (size_t i = 0; i < length; ++i) {
        unsigned d = (unsigned char)text[i] - (unsigned)'0';
        if (d < 10) {
            u->digits = true;
            if (u->number > (UINT32_MAX - d) / 10) u->ignored = true;
            else u->number = 10 * u->number + d;
        } else {
            if (u->digits && !cetta_mam_uses_end_number(u)) return false;
            if (text[i] == '\n' && ++u->line == 0) return false;
        }
    }
    return true;
}

static inline bool cetta_mam_uses_seal(CettaMamDecimalUses *u) {
    if (u->sealed || !cetta_mam_uses_end_number(u)) return false;
    u->sealed = true;
    return true;
}

static inline bool cetta_mam_uses_later(const CettaMamDecimalUses *u, uint32_t n, uint32_t line) {
    return !u->sealed || n >= u->capacity || !u->last[n] || u->last[n] > line;
}

#endif
