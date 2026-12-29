/* Ordered occurrences of each private group interleaved with a common
 * read-only subsequence. A posting holds a source position, never a
 * term value. Equal rows therefore keep their multiplicity and spelling.
 * After one backward pass each cursor visits only the selected positions. */
#ifndef CETTA_MAM_POSTINGS_H
#define CETTA_MAM_POSTINGS_H

#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>

typedef struct {
    uint32_t *heads;
    size_t groups;
} CettaMamPostings;

typedef struct {
    const uint32_t *next;
    uint32_t own, common;
} CettaMamPostingCursor;

static inline void cetta_mam_postings_free(CettaMamPostings *p) {
    free(p->heads);
    *p = (CettaMamPostings){0};
}

/* The last head is for reads shared across groups. An unowned row
 * (SIZE_MAX) that is not shared stays outside every cursor. Build into
 * an empty or previously initialized table with no outstanding reader. */
static inline bool cetta_mam_postings_build(CettaMamPostings *p, size_t groups,
                                            const size_t *owner, const bool *shared,
                                            size_t count) {
    size_t limit = SIZE_MAX / sizeof(uint32_t);
    if ((count && !owner) || count > UINT32_MAX || groups >= limit ||
        count > limit - groups - 1u) return false;
    uint32_t *heads = calloc(groups + 1u + count, sizeof *heads);
    if (!heads) return false;
    uint32_t *next = heads + groups + 1u;
    for (size_t i = count; i; --i) {
        size_t group = owner[i-1];
        bool common = shared && shared[i-1];
        if (group == SIZE_MAX) {
            if (!common) continue;
            group = groups;
        } else if (common || group >= groups) {
            free(heads);
            return false;
        }
        next[i-1] = heads[group];
        heads[group] = (uint32_t)i;
    }
    free(p->heads);
    *p = (CettaMamPostings){heads, groups};
    return true;
}

static inline CettaMamPostingCursor cetta_mam_postings_open(const CettaMamPostings *p,
                                                           size_t group) {
    if (group >= p->groups) return (CettaMamPostingCursor){0};
    return (CettaMamPostingCursor){p->heads + p->groups + 1u, p->heads[group], p->heads[p->groups]};
}

static inline size_t cetta_mam_postings_next(CettaMamPostingCursor *c) {
    uint32_t *front = !c->common || (c->own && c->own < c->common) ? &c->own : &c->common;
    if (!*front) return SIZE_MAX;
    uint32_t i = *front - 1u;
    *front = c->next[i];
    return i;
}

#endif
