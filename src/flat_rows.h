#ifndef CETTA_FLAT_ROWS_H
#define CETTA_FLAT_ROWS_H

#include "act_trie.h"
#include "space_file.h"

/* Closed symbol records in immutable file order. CETTASF1 stores a
 * sequence. In an ACTree03 with MORK expression keys, each distinct
 * path occurs once and the order is byte-lexicographic. */
typedef struct {
    CettaSpaceFile *records;
    CettaActDirectory *paths;
} CettaFlatRows;

typedef struct {
    uint64_t arity;
    bool fixed;
    CettaMamColumnLinks links;
    uint32_t cols[CETTA_SPACE_FILE_MAX_ORDER_WIDTH], n;
    CettaSpaceFileField fields[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
} CettaRowProjection;

typedef struct {
    uint64_t index;
    /* Optional MORK key, borrowed until the next cursor operation. */
    CettaActBytes key;
} CettaRowRef;

typedef struct {
    const CettaFlatRows *source;
    uint64_t offer;
    union {
        CettaSpaceFileVisibleCursor records;
        struct {
            CettaActCursor *walk;
            const CettaSpaceFileMask *mask;
            CettaRowProjection query;
            uint64_t pos, end;
            uint32_t covered;
        } paths;
    };
} CettaRowCursor;

typedef enum { CETTA_ROW_ITEM, CETTA_ROW_END, CETTA_ROW_FAILED } CettaRowStep;

typedef struct {
    CettaSpaceFileField *fields;
    uint32_t length;
    CettaSpaceFileField local[16];
    CettaActCursor *owner;
} CettaRowLoan;

bool cetta_flat_rows_open(CettaFlatRows *, const char *path, CettaSpaceFileAdmit,
                          void *, const char **error);
void cetta_flat_rows_close(CettaFlatRows *);
uint64_t cetta_flat_rows_size(const CettaFlatRows *);
bool cetta_flat_rows_get(const CettaFlatRows *, CettaRowRef, CettaRowLoan *);
void cetta_flat_rows_return(CettaRowLoan *);

/* Projection is a cover for match, exact for flat counts when all rigid
 * coordinates and shared variables are represented. Bound spellings
 * and the removal mask are borrowed for the life of each clone.
 * An order-insensitive visitor may receive positions in index order.
 * Selected fields are lent only until the next cursor operation. */
bool cetta_flat_rows_scan(const CettaFlatRows *, const CettaRowProjection *,
                          const CettaSpaceFileMask *, bool ordered, CettaRowCursor *);
CettaRowStep cetta_flat_rows_next(CettaRowCursor *, CettaRowRef *, CettaSpaceFileColumns *);
bool cetta_flat_rows_clone(const CettaRowCursor *, CettaRowCursor *);
void cetta_flat_rows_end(CettaRowCursor *);
size_t cetta_flat_rows_cursor_bytes(const CettaRowCursor *);
bool cetta_flat_rows_count(const CettaFlatRows *, const CettaRowProjection *,
                           uint64_t end, const CettaSpaceFileMask *,
                           uint64_t *count, uint64_t *examined);

/* Exact subset of MORK Tag::Arity and Tag::SymbolSize. No variable,
 * intern-table token, or set multiplicity is silently reinterpreted. */
enum { CETTA_MORK_ROW_BYTES = 1 + 63 * 64 };
bool cetta_mork_record(const CettaSpaceFileField *fields, uint32_t n,
                       unsigned char key[CETTA_MORK_ROW_BYTES], size_t *length);

#endif
