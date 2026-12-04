#ifndef CETTA_SPACE_MATCH_SCAN_H
#define CETTA_SPACE_MATCH_SCAN_H

#include "space.h"
#include "term_universe.h"

/*
 * One scan of a space's occurrences for a match pattern: the choice point a
 * match opens over the rows its pattern may meet (premise), each row tried in
 * turn by the dialect's matcher, which extends its bindings by the row or
 * rejects it (candidate), and the rest of the scan kept for the next try
 * (retry).
 *
 * The space's indexes select the rows: they may offer a row the pattern does
 * not meet and never omit one it meets, so the matcher decides, and the
 * scan's matches are those of a scan of every row.  The scan reads the space
 * as it stood when it opened: a row added since is not read, a row removed
 * since is still read, and a rewrite of the rows the scan cannot read past
 * ends it as invalidated.  A scan is confined to its reader.
 */

/* The order a scan reads the rows in. */
typedef enum {
    /* The order the indexes lend the rows in: a space answers a bag; a
     * stack's, a queue's or a priority space's rows in its kind's order. */
    SPACE_MATCH_SCAN_INDEX_ORDER = 0,
    /* The order a module space answers in: its own rows, then the rows it
     * imported (its imported prefix), then each dependency's own rows in
     * import order, each group in row order; a stack's, a queue's or a
     * priority space's rows in its kind's order.  Every occurrence read is
     * a row: a relation the pattern names gives its facts back first. */
    SPACE_MATCH_SCAN_MODULE_ORDER,
} SpaceMatchScanOrder;

typedef enum {
    SPACE_MATCH_SCAN_END = 0,
    SPACE_MATCH_SCAN_ROW,
    SPACE_MATCH_SCAN_INVALIDATED,
    /* The matcher could not try a row (SPACE_MATCH_ROW_FAILED). */
    SPACE_MATCH_SCAN_FAILED,
} SpaceMatchScanStep;

/* A row the scan read: its atom's id in the scan's universe and its index
 * among the occurrences of the space as the scan opened it.  A fact the
 * space keeps in a relation of deep facts, read as itself
 * (space_match_scan_next_kept), has no record and so no id: KEPT is then
 * its index among the scan's kept facts, and SIZE_MAX for a row lent by
 * its id. */
typedef struct {
    AtomId id;
    CettaIndex index;
    size_t kept;
} SpaceMatchScanRow;

/* The matcher's verdict on one row. */
typedef enum {
    /* The row does not meet the pattern: what the try built is dropped. */
    SPACE_MATCH_ROW_UNMET = 0,
    /* The matcher extended its bindings by the row. */
    SPACE_MATCH_ROW_MET,
    /* The matcher could not try the row (capacity). */
    SPACE_MATCH_ROW_FAILED,
} SpaceMatchRowVerdict;

/* Module order's further reading (space_match_scan.c): a second reader of
 * the same rows, opened with the first, which reads the imported prefix
 * after the own rows. */
typedef struct SpaceMatchScanModule SpaceMatchScanModule;

typedef struct SpaceMatchScan {
    /* The space's rows and, after them, each dependency's own rows. */
    SpaceOccurrenceCursor rows;
    /* Module order; NULL for index order. */
    SpaceMatchScanModule *module;
    /* The universe naming the rows the scan lends by id. */
    TermUniverse *universe;
    bool open;
    /* The space or a dependency kept type evidence beside some copy when
     * the scan opened (space_reads_type_evidence): only then is a copy read
     * with its evidence.  A copy held later is not among those the scan
     * reads. */
    bool reads_evidence;
} SpaceMatchScan;

/* The dialect's matcher: extend its bindings by ROW, building what it needs
 * in its own arena, which the scan returns to its mark on UNMET. */
typedef SpaceMatchRowVerdict (*SpaceMatchExtend)(
    void *matcher, const SpaceMatchScan *scan, SpaceMatchScanRow row);

void space_match_scan_init_empty(SpaceMatchScan *scan);
/* Open SCAN, empty, over SPACE's rows that PATTERN, resolved in its
 * bindings, may meet.  Only the indexes see the selector (the pattern read
 * as the index reads it, in ARENA); a decline releases what was opened and
 * leaves the selector to a reader that cannot read rows in place. */
SpaceMatchCursorStatus space_match_scan_open(
    SpaceMatchScan *scan, Space *space, Arena *arena, Atom *pattern,
    SpaceMatchScanOrder order, Atom **selector_out);
/* Open SCAN over SPACE's occurrences at the logical POSITIONS, ascending,
 * which it takes: read as a scan in index order reads them, in the order
 * of the space's kind, with the same pin (space_occurrence_cursor_init_
 * positions).  Declined for a space whose rows a cursor of positions does
 * not read as every row's would. */
SpaceMatchCursorStatus space_match_scan_open_positions(
    SpaceMatchScan *scan, Space *space, CettaIndex *positions,
    CettaCount count);
/* A new scan of the same rows from the start, sharing the opening's pin
 * and index frontier.  False when SRC cannot be read again from the start
 * (it has been read, or the space was written since it opened). */
bool space_match_scan_clone_unstarted(const SpaceMatchScan *src,
                                      SpaceMatchScan *dst);
/* A scan at SRC's exact place, owning its own readers. */
bool space_match_scan_clone(const SpaceMatchScan *src, SpaceMatchScan *dst);
/* A step of the scan's reader as the scan's step. */
static inline SpaceMatchScanStep space_match_scan_step(
    SpaceOccurrenceCursorStep step) {
    return step == SPACE_OCCURRENCE_CURSOR_ITEM ? SPACE_MATCH_SCAN_ROW
        : step == SPACE_OCCURRENCE_CURSOR_END   ? SPACE_MATCH_SCAN_END
                                                : SPACE_MATCH_SCAN_INVALIDATED;
}
/* The next row of a scan in module order (space_match_scan.c). */
SpaceMatchScanStep space_match_scan_next_in_module_order(
    SpaceMatchScan *scan, SpaceMatchScanRow *row);
/* The next row, matched by no one.  In index order the scan's reader lends
 * it as it stands: the scan costs nothing over its reader. */
static inline SpaceMatchScanStep space_match_scan_next_row(
    SpaceMatchScan *scan, SpaceMatchScanRow *row) {
    if (!scan->open)
        return SPACE_MATCH_SCAN_INVALIDATED;
    if (scan->module)
        return space_match_scan_next_in_module_order(scan, row);
    row->kept = SIZE_MAX;
    return space_match_scan_step(
        space_occurrence_cursor_next_id(&scan->rows, &row->index, &row->id));
}
/* As space_match_scan_next_row, but a fact the space keeps in a relation of
 * deep facts comes as itself (ROW->kept), and no record is made for it.  A
 * scan in module order reads every occurrence as a row. */
static inline SpaceMatchScanStep space_match_scan_next_kept(
    SpaceMatchScan *scan, SpaceMatchScanRow *row) {
    row->id = CETTA_ATOM_ID_NONE;
    row->kept = SIZE_MAX;
    if (!scan->open)
        return SPACE_MATCH_SCAN_INVALIDATED;
    if (scan->module)
        return space_match_scan_next_in_module_order(scan, row);
    return space_match_scan_step(space_occurrence_cursor_next_kept(
        &scan->rows, &row->index, &row->id, &row->kept));
}
/* The spine and holes of the kept fact ROW: the holes stay valid while the
 * scan lives, the spine while its space does. */
static inline void space_match_scan_kept_fact(const SpaceMatchScan *scan,
                                              SpaceMatchScanRow row,
                                              const CettaSkeleton **spine_out,
                                              const AtomId **holes_out) {
    space_occurrence_cursor_kept_fact(&scan->rows, row.kept, spine_out,
                                      holes_out);
}
/* ROW's record: a kept fact's is made when it is first lent. */
static inline AtomId space_match_scan_lend_kept(SpaceMatchScan *scan,
                                                SpaceMatchScanRow row) {
    return row.kept == SIZE_MAX
        ? row.id : space_occurrence_cursor_lend_kept(&scan->rows, row.kept);
}
/* The next row EXTEND meets.  ARENA, when not NULL, is the matcher's: each
 * row it does not meet leaves ARENA as the try found it. */
SpaceMatchScanStep space_match_scan_next(
    SpaceMatchScan *scan, Arena *arena, SpaceMatchExtend extend,
    void *matcher, SpaceMatchScanRow *row_out);
/* ROW as a view built in ARENA, which the owner of ARENA reclaims: a strict
 * space's rows are rented, so reading them keeps nothing for them. */
Atom *space_match_scan_row_view(const SpaceMatchScan *scan, Arena *arena,
                                SpaceMatchScanRow row);
/* ROW as the universe's atom, an opaque image retained in ARENA. */
Atom *space_match_scan_row_atom(const SpaceMatchScan *scan, Arena *arena,
                                SpaceMatchScanRow row);
/* Whether the scan lends facts its space's relation kept for its pattern,
 * whose indexes count them among the facts that pattern selects, so that
 * another scan may name another fact by the same index. */
bool space_match_scan_lends_kept(const SpaceMatchScan *scan);
/* The bytes the scan's readers own, and with INCLUDE_VIEW those of the
 * rows it pinned (space_occurrence_cursor_accounted_bytes); one owner of
 * scans sharing a view passes INCLUDE_VIEW for one of them. */
size_t space_match_scan_accounted_bytes(const SpaceMatchScan *scan,
                                        bool include_view);
/* Whether two open scans read the rows of one pinned view. */
bool space_match_scan_shares_view(const SpaceMatchScan *a,
                                  const SpaceMatchScan *b);
static inline const TermUniverse *space_match_scan_universe(
    const SpaceMatchScan *scan) {
    return scan->universe;
}
static inline Space *space_match_scan_space(const SpaceMatchScan *scan) {
    return scan->rows.space;
}
static inline bool space_match_scan_is_open(const SpaceMatchScan *scan) {
    return scan->open;
}
/* ROW as the atom the universe keeps for it, which needs no arena: a reader
 * that holds the rows it read by pointer, past the row's try, reads this.
 * It is read as the space is observed, as the scan's reader lends it. */
static inline Atom *space_match_scan_row_stored(const SpaceMatchScan *scan,
                                                SpaceMatchScanRow row) {
    if (row.id == CETTA_ATOM_ID_NONE)
        return NULL;
    CETTA_SCOPED_SPACE_OBSERVE(transition, scan->rows.space);
    return term_universe_get_atom(scan->universe, row.id);
}
/* The space's state the scan reads: a row is named across scans of one
 * state by this token and its index. */
static inline SpaceReadToken space_match_scan_read(const SpaceMatchScan *scan) {
    return scan->rows.read;
}
/* Whether a match of SPACE may be read by a scan: a space of the native
 * engine, read in place (no overlay), whose dependencies are too.  A scan
 * may still decline when it opens. */
bool space_match_scan_admits(const Space *space);
/* Whether a scan in module order reads SPACE as the native engine's own
 * queries do: a space whose rows are all its own, with no imported prefix
 * and no dependencies, read in row order (a stack's, a queue's or a
 * priority space's in its kind's order). */
bool space_match_scan_reads_as_engine(const Space *space);
void space_match_scan_release(SpaceMatchScan *scan);

#endif
