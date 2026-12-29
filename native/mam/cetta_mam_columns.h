#ifndef CETTA_MAM_COLUMNS_H
#define CETTA_MAM_COLUMNS_H

#include <stdbool.h>
#include <stdint.h>

/* A resolved variable in a flat pattern denotes one field value.
 * The first occurrence is free. Each repetition refers to that first
 * column, counted from one. The references belong to the plan, so
 * cursor copies never borrow pointers into a substitution.
 * Machines.Cursor.ColumnAgreement.scan_matches and .backward. */
enum { CETTA_MAM_COLUMN_LIMIT = 64 };
typedef struct {
    uint8_t width;  /* zero when there is no equality to check */
    uint8_t prior[CETTA_MAM_COLUMN_LIMIT];
} CettaMamColumnLinks;

static inline bool cetta_mam_columns_valid(const CettaMamColumnLinks *links, uint64_t arity) {
    if (!links->width) return true;
    if (links->width != arity || arity > CETTA_MAM_COLUMN_LIMIT) return false;
    for (uint32_t i = 0; i < links->width; ++i) {
        uint32_t first = links->prior[i];
        if (first && (first > i || links->prior[first - 1u])) return false;
    }
    return true;
}

#endif
