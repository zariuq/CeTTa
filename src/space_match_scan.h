#ifndef CETTA_SPACE_MATCH_SCAN_H
#define CETTA_SPACE_MATCH_SCAN_H

#include "eval_completion.h"
#include "space.h"
#include "term_universe.h"

/*
 * One scan of a space's occurrences for a match pattern: the choice point a
 * match opens over the occurrences its pattern may meet (premise), each occurrence tried in
 * turn by the dialect's matcher, which extends its bindings by the occurrence or
 * rejects it (candidate), and the rest of the scan kept for the next try
 * (retry).
 *
 * The space's indexes select the occurrences: they may offer an occurrence the pattern does
 * not meet and never omit one it meets, so the matcher decides, and the
 * scan's matches are those of a scan of every occurrence.  The scan reads the space
 * as it stood when it opened: an occurrence added since is not read, an occurrence removed
 * since is still read, and a rewrite of the occurrences the scan cannot read past
 * ends it as invalidated.  A scan that stops before its end for another cause names
 * that cause.  A scan is confined to its reader.
 */

/* The order a scan reads the occurrences in. */
typedef enum {
    /* The order the indexes lend the occurrences in: a space answers a bag; a
     * stack's, a queue's or a priority space's occurrences in its kind's order. */
    SPACE_MATCH_SCAN_INDEX_ORDER = 0,
    /* The order a module space answers in: its own occurrences, then the occurrences it
     * imported (its imported prefix), then each dependency's own occurrences in
     * import order, each group in slot order; a stack's, a queue's or a
     * priority space's occurrences in its kind's order.  Every occurrence read is
     * an occurrence: a relation the pattern names gives its facts back first. */
    SPACE_MATCH_SCAN_MODULE_ORDER,
    /* The order the occurrences have come in, the one that has been there
     * longest first; a stack's, a queue's or a priority space's in its kind's
     * order.  A source answers in its own. */
    SPACE_MATCH_SCAN_ARRIVAL_ORDER,
    /* A fixed single bag read from the newest occurrence down. */
    SPACE_MATCH_SCAN_NEWEST_FIRST,
} SpaceMatchScanOrder;

typedef enum {
    SPACE_MATCH_SCAN_END = 0,
    SPACE_MATCH_SCAN_OCCURRENCE,
    /* The space changed in a way that the scan cannot read past, or the scan
     * is not open. */
    SPACE_MATCH_SCAN_INVALIDATED,
    /* The underlying cursor hit a capacity/memory bound. */
    SPACE_MATCH_SCAN_CAPACITY,
    /* The underlying cursor stopped incomplete without invalidation or capacity failure. */
    SPACE_MATCH_SCAN_INCOMPLETE,
    /* The matcher could not try an occurrence (SPACE_MATCH_OCCURRENCE_FAILED). */
    SPACE_MATCH_SCAN_FAILED,
    /* The space's source has no occurrence ready: the scan stands where it
     * stood, and reads on once it is (space_match_scan_wait). */
    SPACE_MATCH_SCAN_WAITS,
} SpaceMatchScanStep;

/* An occurrence the scan read: its atom's id in the scan's universe and its index
 * among the occurrences of the space as the scan opened it.  A fact the
 * space keeps in a relation of deep facts, read as itself
 * (space_match_scan_next_kept), has no record and so no id: KEPT is then
 * its index among the scan's kept facts, and SIZE_MAX for an occurrence lent by
 * its id. */
typedef struct {
    AtomId id;
    CettaIndex index;
    size_t kept;
} SpaceMatchScanOccurrence;

/* The matcher's verdict on one occurrence. */
typedef enum {
    /* The occurrence does not meet the pattern: what the try built is dropped. */
    SPACE_MATCH_OCCURRENCE_UNMET = 0,
    /* The matcher extended its bindings by the occurrence. */
    SPACE_MATCH_OCCURRENCE_MET,
    /* The matcher could not try the occurrence (capacity). */
    SPACE_MATCH_OCCURRENCE_FAILED,
} SpaceMatchOccurrenceVerdict;

/* Module order's further reading (space_match_scan.c): a second reader of
 * the same occurrences, opened with the first, which reads the imported prefix
 * after the own occurrences. */
typedef struct SpaceMatchScanModule SpaceMatchScanModule;

typedef struct SpaceMatchScan {
    /* The space's occurrences and, after them, each dependency's own occurrences. */
    SpaceOccurrenceCursor cursor;
    /* Module order; NULL for index order. */
    SpaceMatchScanModule *module;
    /* The universe naming the occurrences the scan lends by id. */
    TermUniverse *universe;
    bool open;
    /* The space or a dependency kept type evidence beside some copy when
     * the scan opened (space_reads_type_evidence): only then is a copy read
     * with its evidence.  A copy held later is not among those the scan
     * reads. */
    bool reads_evidence;
} SpaceMatchScan;

/* The dialect's matcher: extend its bindings by OCCURRENCE, building what it needs
 * in its own arena, which the scan returns to its mark on UNMET. */
typedef SpaceMatchOccurrenceVerdict (*SpaceMatchExtend)(
    void *matcher, const SpaceMatchScan *scan, SpaceMatchScanOccurrence occurrence);

void space_match_scan_init_empty(SpaceMatchScan *scan);
/* Open SCAN, empty, over SPACE's occurrences that PATTERN, resolved in its
 * bindings, may meet.  Only the indexes see the selector (the pattern read
 * as the index reads it, in ARENA); a decline releases what was opened and
 * leaves the selector to a reader that cannot read occurrences in place. */
SpaceMatchCursorStatus space_match_scan_open(
    SpaceMatchScan *scan, Space *space, Arena *arena, Atom *pattern,
    SpaceMatchScanOrder order, Atom **selector_out);
/* Read an unopened application scan using the captured head postings. The
 * caller's matcher checks the pattern and bindings on each candidate at or past FIRST. */
SpaceMatchCursorStatus space_match_scan_open_snapshot(
    SpaceMatchScan *scan, const SpaceHeadSnapshot *snapshot, const Atom *pattern,
    CettaIndex first);
/* Open SCAN over SPACE's occurrences at the logical POSITIONS, ascending,
 * which it takes: read as a scan in index order reads them, in the order
 * of the space's kind, with the same pin (space_occurrence_cursor_init_
 * positions).  Declined for a space whose occurrences a cursor of positions does
 * not read as every occurrence's would. */
SpaceMatchCursorStatus space_match_scan_open_positions(
    SpaceMatchScan *scan, Space *space, CettaIndex *positions,
    CettaCount count);
/* A new scan of the same occurrences from the start, sharing the opening's pin
 * and index frontier.  False when SRC cannot be read again from the start
 * (it has been read, or the space was written since it opened). */
bool space_match_scan_clone_unstarted(const SpaceMatchScan *src,
                                      SpaceMatchScan *dst);
/* A scan at SRC's exact place, owning its own readers. */
bool space_match_scan_clone(const SpaceMatchScan *src, SpaceMatchScan *dst);
/* A step of the scan's reader as the scan's step: distinct failure causes
 * remain distinct (Polling.FailureViews.one_code_iff). */
static inline SpaceMatchScanStep space_match_scan_step(
    SpaceOccurrenceCursorStep step) {
    switch (step) {
    case SPACE_OCCURRENCE_CURSOR_ITEM:
        return SPACE_MATCH_SCAN_OCCURRENCE;
    case SPACE_OCCURRENCE_CURSOR_END:
        return SPACE_MATCH_SCAN_END;
    case SPACE_OCCURRENCE_CURSOR_PROGRESS:
        return SPACE_MATCH_SCAN_WAITS;
    case SPACE_OCCURRENCE_CURSOR_INVALIDATED:
        return SPACE_MATCH_SCAN_INVALIDATED;
    case SPACE_OCCURRENCE_CURSOR_CAPACITY:
        return SPACE_MATCH_SCAN_CAPACITY;
    case SPACE_OCCURRENCE_CURSOR_INCOMPLETE:
        return SPACE_MATCH_SCAN_INCOMPLETE;
    }
    return SPACE_MATCH_SCAN_INCOMPLETE;
}
/* Map an incomplete scan step to the evaluator completion vocabulary. */
static inline CettaEvalCompletion space_match_scan_incompletion(
    SpaceMatchScanStep step) {
    switch (step) {
    case SPACE_MATCH_SCAN_INVALIDATED:
        return CETTA_EVAL_INCOMPLETE_INVALIDATED;
    case SPACE_MATCH_SCAN_CAPACITY:
    case SPACE_MATCH_SCAN_FAILED:
        return CETTA_EVAL_INCOMPLETE_CAPACITY;
    case SPACE_MATCH_SCAN_INCOMPLETE:
        return CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
    case SPACE_MATCH_SCAN_WAITS:
        return CETTA_EVAL_INCOMPLETE_SUSPENDED;
    default:
        return CETTA_EVAL_INCOMPLETE_HOST_FAILURE;
    }
}
/* Wait until SCAN, which WAITS, may be read on; the reader holds no space
 * meanwhile.  False where its source has no way to be waited for. */
bool space_match_scan_wait(const SpaceMatchScan *scan);
/* Whether a read of SPACE may have to wait for its source. */
bool space_match_scan_may_wait(const Space *space);
/* The next occurrence of a scan in module order (space_match_scan.c). */
SpaceMatchScanStep space_match_scan_next_in_module_order(
    SpaceMatchScan *scan, SpaceMatchScanOccurrence *occurrence);
/* The next occurrence, matched by no one.  In index order the scan's reader lends
 * it as it stands: the scan costs nothing over its reader. */
static inline SpaceMatchScanStep space_match_scan_next_occurrence(
    SpaceMatchScan *scan, SpaceMatchScanOccurrence *occurrence) {
    if (!scan->open)
        return SPACE_MATCH_SCAN_INVALIDATED;
    if (scan->module)
        return space_match_scan_next_in_module_order(scan, occurrence);
    occurrence->kept = SIZE_MAX;
    return space_match_scan_step(
        space_occurrence_cursor_next_id(&scan->cursor, &occurrence->index, &occurrence->id));
}
/* As space_match_scan_next_occurrence, but a fact the space keeps in a relation of
 * deep facts comes as itself (OCCURRENCE->kept), and no record is made for it.  A
 * scan in module order reads every occurrence as an occurrence. */
static inline SpaceMatchScanStep space_match_scan_next_kept(
    SpaceMatchScan *scan, SpaceMatchScanOccurrence *occurrence) {
    occurrence->id = CETTA_ATOM_ID_NONE;
    occurrence->kept = SIZE_MAX;
    if (!scan->open)
        return SPACE_MATCH_SCAN_INVALIDATED;
    if (scan->module)
        return space_match_scan_next_in_module_order(scan, occurrence);
    return space_match_scan_step(space_occurrence_cursor_next_kept(
        &scan->cursor, &occurrence->index, &occurrence->id, &occurrence->kept));
}
/* The spine and holes of the kept fact OCCURRENCE: the holes stay valid while the
 * scan lives, the spine while its space does. */
static inline void space_match_scan_kept_fact(const SpaceMatchScan *scan,
                                              SpaceMatchScanOccurrence occurrence,
                                              const CettaSkeleton **spine_out,
                                              const AtomId **holes_out) {
    space_occurrence_cursor_kept_fact(&scan->cursor, occurrence.kept, spine_out,
                                      holes_out);
}
/* OCCURRENCE's record: a kept fact's is made when it is first lent. */
static inline AtomId space_match_scan_lend_kept(SpaceMatchScan *scan,
                                                SpaceMatchScanOccurrence occurrence) {
    return occurrence.kept == SIZE_MAX
        ? occurrence.id : space_occurrence_cursor_lend_kept(&scan->cursor, occurrence.kept);
}
/* A positive answer certifies that a successful read consumed the last
 * physical candidate. The captured order, including a descending walk,
 * counts positions passed. Marks and failed matches can only remove rows.
 * A module, dependency or kept relation may still supply a later row. */
static inline bool space_match_scan_known_exhausted(const SpaceMatchScan *scan) {
    if (!scan || !scan->open || scan->module)
        return false;
    const SpaceOccurrenceCursor *c = &scan->cursor;
    if (!c->pinned || !c->has_last || c->composition || c->kept ||
        c->order_scan || c->head_mode)
        return false;
    if (c->full_scan)
        return c->full_next >= c->ceiling;
    return c->flat_mode && c->flat_next >= c->flat_len;
}

/* The next occurrence EXTEND meets.  ARENA, when not NULL, is the matcher's: each
 * occurrence it does not meet leaves ARENA as the try found it. */
SpaceMatchScanStep space_match_scan_next(
    SpaceMatchScan *scan, Arena *arena, SpaceMatchExtend extend,
    void *matcher, SpaceMatchScanOccurrence *occurrence_out);
/* Match a stored record in the scan's universe against a structural
 * pattern. Each solution owns its bindings, including SEED. OUT is
 * initialized only on MET. A language with scoped or computed patterns
 * must resolve them first or use its own extension for that occurrence. */
SpaceMatchOccurrenceVerdict space_match_scan_bind(
    const SpaceMatchScan *scan, SpaceMatchScanOccurrence occurrence,
    Atom *pattern, const Bindings *seed, Arena *arena, Bindings *out,
    CettaFrameIdentity *opening);
/* OCCURRENCE as a view built in ARENA, which the owner of ARENA reclaims: a strict
 * space's occurrences are rented, so reading them keeps nothing for them. */
Atom *space_match_scan_occurrence_view(const SpaceMatchScan *scan, Arena *arena,
                                SpaceMatchScanOccurrence occurrence);
/* OCCURRENCE as the universe's atom, an opaque image retained in ARENA. */
Atom *space_match_scan_occurrence_atom(const SpaceMatchScan *scan, Arena *arena,
                                SpaceMatchScanOccurrence occurrence);
/* Whether the scan lends facts its space's relation kept for its pattern,
 * whose indexes count them among the facts that pattern selects, so that
 * another scan may name another fact by the same index. */
bool space_match_scan_lends_kept(const SpaceMatchScan *scan);
/* The bytes the scan's readers own, and with INCLUDE_VIEW those of the
 * occurrences it pinned (space_occurrence_cursor_accounted_bytes); one owner of
 * scans sharing a view passes INCLUDE_VIEW for one of them. */
size_t space_match_scan_accounted_bytes(const SpaceMatchScan *scan,
                                        bool include_view);
/* Whether two open scans read the occurrences of one pinned view. */
bool space_match_scan_shares_view(const SpaceMatchScan *a,
                                  const SpaceMatchScan *b);
static inline const TermUniverse *space_match_scan_universe(
    const SpaceMatchScan *scan) {
    return scan->universe;
}
static inline Space *space_match_scan_space(const SpaceMatchScan *scan) {
    return scan->cursor.space;
}
static inline bool space_match_scan_is_open(const SpaceMatchScan *scan) {
    return scan->open;
}
/* OCCURRENCE as the atom the universe keeps for it, which needs no arena: a reader
 * that holds the occurrences it read by pointer, past the occurrence's try, reads this.
 * It is read as the space is observed, as the scan's reader lends it. */
static inline Atom *space_match_scan_occurrence_stored(const SpaceMatchScan *scan,
                                                SpaceMatchScanOccurrence occurrence) {
    if (occurrence.id == CETTA_ATOM_ID_NONE)
        return NULL;
    CETTA_LOOK_COVER(asked_when_opened);
    CETTA_SCOPED_SPACE_OBSERVE(transition, scan->cursor.space);
    return term_universe_get_atom(scan->universe, occurrence.id);
}
/* The same, kept in ARENA where the universe would keep it for good (an atom
 * that holds a space or a state), or a source lends it only until it is asked
 * for the next.  A copy given with type evidence is read with it. */
static inline Atom *space_match_scan_occurrence_received(const SpaceMatchScan *scan,
        SpaceMatchScanOccurrence occurrence, Arena *arena) {
    if (__builtin_expect(scan->cursor.source_ops != NULL, 0))
        return space_occurrence_cursor_receive_atom(&scan->cursor, occurrence.index, arena);
    if (occurrence.id == CETTA_ATOM_ID_NONE)
        return NULL;
    CETTA_LOOK_COVER(asked_when_opened);
    CETTA_SCOPED_SPACE_OBSERVE(transition, scan->cursor.space);
    if (__builtin_expect(scan->reads_evidence, 0))
        return space_match_scan_occurrence_atom(scan, arena, occurrence);
    return term_universe_scoped_atom(scan->universe, arena, occurrence.id);
}
/* The space's state the scan reads: an occurrence is named across scans of one
 * state by this token and its index. */
static inline SpaceReadToken space_match_scan_read(const SpaceMatchScan *scan) {
    return scan->cursor.read;
}
/* Whether a match of SPACE may be read by a scan: a space of the native
 * engine, optionally over a frozen prefix, with native dependencies. A scan
 * may still decline when it opens. */
bool space_match_scan_admits(const Space *space);
/* Whether a scan in module order reads SPACE as the native engine's own
 * queries do: a space whose occurrences are all its own, with no imported prefix
 * and no dependencies, read in slot order (a stack's, a queue's or a
 * priority space's in its kind's order). */
bool space_match_scan_reads_as_engine(const Space *space);
void space_match_scan_release(SpaceMatchScan *scan);

#endif
