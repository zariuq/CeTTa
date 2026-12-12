#ifndef CETTA_SPACE_DENSE_H
#define CETTA_SPACE_DENSE_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/*
 * A binary relation kept as bits: the facts (h a b) of one head h whose
 * columns are atoms equal only to themselves, as a set of pairs (a, b).
 * One numbering covers the atoms of both columns; each numbered first
 * column has a row over the numbers of its second column, kept in leaves
 * by chunks of 2^16 numbers: sorted arrays, and a chunk's numbers as bits
 * while that takes fewer bytes, so a row takes bytes in proportion to its
 * numbers however far apart they lie.  Rows by the second column are kept too once probes binding only
 * the second column have paid for them by reading every row.  The relation
 * is a set: a space that holds a pair more than once keeps the other copies
 * as occurrences.
 *
 * Ids are the universe's: the store neither interns nor reads terms.  Each
 * number counts the columns of the pairs holding it; an add tells its caller
 * the ids the relation holds anew and a removal those it holds no more, so a
 * caller that counts references holds exactly the ids the pairs hold
 * (cetta_dense_relation_each_numbered lists them).  A number no pair holds
 * is dead: its rows go at once, and it stays for its id to take again until
 * the dead outnumber twice the columns the pairs fill plus 64, when trimming
 * renumbers the held ids in order (RelationNumberingCost).
 */

typedef uint64_t CettaDenseId;

/* A column left free in a walk or a count.  Every other value is an id,
 * 0 included. */
#define CETTA_DENSE_ANY UINT64_MAX
#define CETTA_DENSE_ROW_BITS UINT32_C(0x80000000)

/* Told an id. */
typedef void (*CettaDenseIdVisit)(void *context, CettaDenseId id);

/* One side of a relation. Numbers below row_cap have direct descriptor
 * slots; larger numbers use an ordered AVL directory of nonempty rows.
 * Both forms use the relation's shared numbering. A descriptor's length
 * selects an inline leaf or a list of leaves (space_dense.c). */
typedef struct {
    void **rows;
    uint32_t *row_len;
    uint32_t row_cap;
    /* The bytes the rows take. */
    uint64_t row_bytes;
    struct CettaDenseRowNode *overflow;
    uint32_t *row_bins;
    uint32_t row_count, directory_events;
    uint64_t directory_base;
    /* Failed maintenance retains the complete old directory and its bytes;
     * the successful-maintenance space bound is not claimed in that state. */
    bool directory_maintenance_failed;
} CettaDenseSide;

typedef struct {
    /* The numbering: number -> id, and an open-addressed table id -> number
     * plus one. */
    CettaDenseId *ids;
    uint32_t len, cap;
    uint32_t *slots;
    uint32_t slot_mask;
    /* For each number, the columns of the pairs holding it; the numbers no
     * column holds. */
    uint32_t *holds;
    uint32_t dead;
    /* Rows by the first column: the pairs themselves. */
    CettaDenseSide first;
    /* Rows by the second column, kept once probes binding only the second
     * column have read as many rows as building it reads, and kept in step
     * from then on; the rows those probes have read so far. */
    CettaDenseSide second;
    bool second_kept;
    uint64_t second_rent;
    /* Pairs held. */
    uint64_t pairs;
} CettaDenseRelation;

void cetta_dense_relation_init(CettaDenseRelation *rel);
void cetta_dense_relation_free(CettaDenseRelation *rel);

/* Add the pair (a, b): true when it was absent and is now held, false when
 * it was held already or memory ran out (*OOM set then).  HELD, unless NULL,
 * is told each id the relation holds anew. */
bool cetta_dense_relation_add(CettaDenseRelation *rel, CettaDenseId a,
                              CettaDenseId b, bool *oom,
                              CettaDenseIdVisit held, void *context);
/* Remove the pair (a, b): true when it was held.  RELEASED, unless NULL, is
 * told each id the relation holds no more. */
bool cetta_dense_relation_remove(CettaDenseRelation *rel, CettaDenseId a,
                                 CettaDenseId b, CettaDenseIdVisit released,
                                 void *context);
/* After removals: renumber the held ids once the dead numbers outnumber
 * twice the columns the pairs fill plus 64.  False when memory ran out; the
 * relation stands as it was. */
bool cetta_dense_relation_trim(CettaDenseRelation *rel);
bool cetta_dense_relation_contains(const CettaDenseRelation *rel,
                                   CettaDenseId a, CettaDenseId b);
static inline uint64_t cetta_dense_relation_pairs(
    const CettaDenseRelation *rel) {
    return rel ? rel->pairs : 0u;
}

/* The number of ID, or UINT32_MAX when it is not numbered. */
uint32_t cetta_dense_relation_number(const CettaDenseRelation *rel,
                                     CettaDenseId id);

/* Visit pairs.  A visit returning false stops the walk, which then returns
 * false.  A_FIXED / B_FIXED of CETTA_DENSE_ANY leave that column free. */
typedef bool (*CettaDensePairVisit)(void *context, CettaDenseId a,
                                    CettaDenseId b);
bool cetta_dense_relation_each(const CettaDenseRelation *rel,
                               CettaDenseId a_fixed, CettaDenseId b_fixed,
                               CettaDensePairVisit visit, void *context);
/* The pairs (a_fixed, b) or (a, b_fixed), counted. */
uint64_t cetta_dense_relation_count(const CettaDenseRelation *rel,
                                    CettaDenseId a_fixed,
                                    CettaDenseId b_fixed);

/* Visit every id the pairs hold, once. */
void cetta_dense_relation_each_numbered(const CettaDenseRelation *rel,
                                        CettaDenseIdVisit visit,
                                        void *context);

/* Bytes held: numbering, table and rows. */
uint64_t cetta_dense_relation_bytes(const CettaDenseRelation *rel);

#endif
