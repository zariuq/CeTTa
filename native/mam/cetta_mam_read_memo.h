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

/* A closed unary observation can keep its entire key and result by
 * value. The owner supplies a lifetime-qualified immutable interpretation
 * and rechecks admission on every use. Only complete singletons qualify.
 * The debit is indivisible at this boundary. Below it the caller must
 * run the original operation, including its partial progress. */
typedef struct {
    uint64_t owner, revision, operation;
    int64_t argument;
} CettaMamScalarKey;

typedef struct {
    CettaMamScalarKey key;
    int64_t result;
    uint64_t debit;
} CettaMamScalarRead;

static inline bool cetta_mam_scalar_matches(const CettaMamScalarRead *entry,
                                            CettaMamScalarKey key) {
    return entry->debit && entry->key.owner == key.owner &&
        entry->key.revision == key.revision && entry->key.operation == key.operation &&
        entry->key.argument == key.argument;
}

static inline void cetta_mam_scalar_save(CettaMamScalarRead *entry, CettaMamScalarKey key,
                                         int64_t result, uint64_t debit) {
    if (key.owner && debit && debit < UINT64_MAX)
        *entry = (CettaMamScalarRead){key, result, debit};
}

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

/* Probes may have a useful negative result. One frame pins all the
 * bindings visible on entry, including the empty scope. It must end
 * before any of those bindings can change or leave scope. The input
 * distinguishes a completed negative probe from a vacant entry.
 *
 * A nested trial may borrow storage released on return. Mark the frame
 * with its serial on entry and forget newer reads before releasing that
 * storage. Evicted older entries are simply computed again if needed. */
enum { CETTA_MAM_PROBE_ROWS = 32, CETTA_MAM_PROBE_WAYS = 4 };

typedef struct {
    const void *input;
    void *result;
    uint64_t debit, serial;
} CettaMamProbe;

typedef struct {
    const void *scope;
    uint64_t serial;
    CettaMamProbe rows[CETTA_MAM_PROBE_ROWS][CETTA_MAM_PROBE_WAYS];
} CettaMamReadFrame;

typedef bool (*CettaMamInputEqual)(const void *, const void *);

static inline const CettaMamProbe *cetta_mam_probe_find(const CettaMamReadFrame *frame,
        const void *scope, uint32_t hash, const void *input, CettaMamInputEqual equal) {
    if (frame->scope != scope || !input) return NULL;
    const CettaMamProbe *row = frame->rows[hash % CETTA_MAM_PROBE_ROWS];
    for (unsigned i = 0; i < CETTA_MAM_PROBE_WAYS; ++i)
        if (row[i].input && (row[i].input == input || equal(row[i].input, input))) return &row[i];
    return NULL;
}

/* Once a row fills, retain the questions that cost most to repeat.
 * A hash selects only the row. The reader decides exact key equality. */
static inline void cetta_mam_probe_save(CettaMamReadFrame *frame, const void *scope,
        CettaMamReadClock before, CettaMamReadClock after, uint32_t hash,
        const void *input, void *result, uint64_t debit) {
    if (frame->scope != scope || !input || !debit || debit == UINT64_MAX ||
        before.reads != after.reads || before.reads == UINT64_MAX || frame->serial == UINT64_MAX)
        return;
    CettaMamProbe *row = frame->rows[hash % CETTA_MAM_PROBE_ROWS], *slot = row;
    for (unsigned i = 1; i < CETTA_MAM_PROBE_WAYS; ++i)
        if (row[i].debit < slot->debit) slot = &row[i];
    if (slot->debit < debit)
        *slot = (CettaMamProbe){input, result, debit, ++frame->serial};
}

static inline void cetta_mam_probe_rewind(CettaMamReadFrame *frame, uint64_t mark) {
    if (frame->serial <= mark) return;
    for (unsigned i = 0; i < CETTA_MAM_PROBE_ROWS; ++i)
        for (unsigned j = 0; j < CETTA_MAM_PROBE_WAYS; ++j)
            if (frame->rows[i][j].serial > mark) frame->rows[i][j] = (CettaMamProbe){0};
    frame->serial = mark;
}

#endif
