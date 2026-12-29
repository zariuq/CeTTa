#ifndef CETTA_MAM_BYTE_NAMES_H
#define CETTA_MAM_BYTE_NAMES_H

#include "cetta_mam_row_index.h"

/* A region can compare borrowed byte strings by number after releasing
 * the loans. Each row interns a pair (previous number, eight bytes).
 * A final 1 followed by zeroes distinguishes empty strings and trailing
 * zero bytes. Even an exact multiple of eight gets a final row. Numbers
 * are local to the table and must never be published as symbol ids.
 * See Machines.Cursor.ByteNames. */
typedef struct {
    CettaMamRowIndex index;
    CettaMamRowKey *rows;
    size_t capacity;
} CettaMamByteNames;

static inline CettaMamRowKey cetta_mam_name_key(const void *store, uint32_t number) {
    const CettaMamByteNames *names = store;
    return names->rows[number - 1u];
}

static inline uint32_t cetta_mam_byte_name(CettaMamByteNames *names,
                                           const char *bytes, size_t length) {
    CettaMamRowView view = {names, cetta_mam_name_key};
    uint32_t parent = 0;
    for (;;) {
        uint32_t words[2] = {0, 0};
        size_t n = length < sizeof words ? length : sizeof words;
        if (n) memcpy(words, bytes, n);
        if (n < sizeof words) ((unsigned char *)words)[n] = 1u;
        CettaMamRowKey key = {parent, words[0], words[1]};
        parent = cetta_mam_row_get(&names->index, view, key);
        if (!parent) {
            size_t used = names->index.used;
            if (used == UINT32_MAX) return 0;
            if (used == names->capacity) {
                size_t cap = used ? 2 * used : 16;
                if (cap <= used || cap > SIZE_MAX / sizeof(*names->rows)) return 0;
                CettaMamRowKey *rows = realloc(names->rows, cap * sizeof(*rows));
                if (!rows) return 0;
                names->rows = rows;
                names->capacity = cap;
            }
            names->rows[used] = key;
            parent = (uint32_t)used + 1u;
            if (!cetta_mam_row_insert(&names->index, view, key, parent, NULL)) return 0;
        }
        if (n < sizeof words) return parent;
        bytes += n;
        length -= n;
    }
}

static inline void cetta_mam_byte_names_free(CettaMamByteNames *names) {
    cetta_mam_row_release(&names->index);
    free(names->rows);
    *names = (CettaMamByteNames){0};
}

#endif
