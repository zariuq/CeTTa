#ifndef CETTA_MAM_READ_MEMO_H
#define CETTA_MAM_READ_MEMO_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* One reader, in a region where the program, its fixed inputs and the
 * pointed-to values stay alive and immutable. No cursor or in-progress
 * result is published. Each use owes the original semantic debit.
 *
 * A read of any ambient input omitted from the key advances the clock.
 * This invalidates every enclosing sample, including the caller of a
 * helper that reads the environment indirectly. A completed entry has
 * no such dependency and remains usable across ambient changes. */
typedef struct {
    const void *input, *parameter;
    void *result;
    uint64_t debit;
} CettaMamRead;

typedef struct {
    CettaMamRead slots[32];
} CettaMamReadMemo;

typedef struct {
    uint64_t reads;
} CettaMamReadClock;

static inline void cetta_mam_observe(CettaMamReadClock *clock) {
    if (clock->reads != UINT64_MAX) ++clock->reads;
}

static inline CettaMamRead *cetta_mam_read_slot(CettaMamReadMemo *memo,
                                                const void *input, const void *parameter) {
    uint64_t key = (uint64_t)(uintptr_t)input ^ ((uint64_t)(uintptr_t)parameter << 1);
    key = (key ^ (key >> 29)) * UINT64_C(0x9e3779b97f4a7c15);
    return &memo->slots[key >> 59];
}

static inline bool cetta_mam_read_matches(const CettaMamRead *slot,
                                          const void *input, const void *parameter) {
    return slot->result && slot->input == input && slot->parameter == parameter;
}

static inline void cetta_mam_read_save(CettaMamRead *slot,
                                       CettaMamReadClock before, CettaMamReadClock after,
                                       const void *input, const void *parameter,
                                       void *result, uint64_t debit) {
    if (result && before.reads == after.reads && before.reads != UINT64_MAX)
        *slot = (CettaMamRead){input, parameter, result, debit};
}

#endif
