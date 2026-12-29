#ifndef CETTA_SPACE_MATCH_COLUMNS_H
#define CETTA_SPACE_MATCH_COLUMNS_H

#include "term_universe.h"
#include "native/mam/cetta_mam_columns.h"

/* In an ordinary row a column tied to a prior one can be refuted by
 * different symbols. A missing record, a number, a variable or a
 * compound has no such key. A selector keeps it. An exact count needs
 * a decision for every link. See Machines.Cursor.FieldComparison. */
typedef enum {
    SPACE_COLUMNS_OPEN,
    SPACE_COLUMNS_EQUAL,
    SPACE_COLUMNS_APART
} SpaceColumnResult;

static inline SpaceColumnResult space_symbol_columns(const TermUniverse *u,
        const CettaTermHdr *row, uint32_t first, uint32_t next) {
    AtomId a = tu_child_from_header(u, row, first);
    AtomId b = tu_child_from_header(u, row, next);
    if (a == CETTA_ATOM_ID_NONE || b == CETTA_ATOM_ID_NONE) return SPACE_COLUMNS_OPEN;
    const CettaTermHdr *x = tu_hdr(u, a), *y = tu_hdr(u, b);
    if (!x || x->tag != ATOM_SYMBOL || !y || y->tag != ATOM_SYMBOL)
        return SPACE_COLUMNS_OPEN;
    return x->sym_or_head == y->sym_or_head ? SPACE_COLUMNS_EQUAL : SPACE_COLUMNS_APART;
}

#endif
