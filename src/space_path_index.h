#ifndef CETTA_SPACE_PATH_INDEX_H
#define CETTA_SPACE_PATH_INDEX_H

#include "atom.h"
#include "subst_tree.h"
#include "term_universe.h"

typedef struct Space Space;
typedef struct CettaSpacePathIndex CettaSpacePathIndex;

typedef enum {
    CETTA_SPACE_PATH_SYMBOL_KEY = 0,
    /* A number: an integer's value, which a float exactly equal to an
     * int64 shares (HE matches the two); any other float's bits. */
    CETTA_SPACE_PATH_NUMBER_KEY,
    /* An ordinary ground term keyed by its structural hash. */
    CETTA_SPACE_PATH_TERM_KEY,
    /* A projection of rigid columns after the head, mixed in column order. */
    CETTA_SPACE_PATH_PREFIX_KEY,
    /* A variable's identity when comparing terms for equality. */
    CETTA_SPACE_PATH_VARIABLE_KEY,
} CettaSpacePathKeyKind;

/* A path is a vector of expression-child positions. Each index belongs to
 * one Space and one universe generation and holds every occurrence. It refutes
 * candidates only; matching still determines bindings, promotion,
 * correlation and opaque equality. An index at a path serves either the
 * queries a symbol heads, keying an occurrence by its head symbol, its length and
 * its value at the path together, or every other query, keying an occurrence by
 * that value alone. Posting lists contain source occurrence positions, never
 * representatives of equal payloads. Queries merge a key's postings and
 * uncertain occurrences in ascending position order. Appends extend the index;
 * prefix rewrites retire it. Cursors own their selected positions
 * independently of that retirement. */
typedef struct {
    size_t index_count;
    size_t retained_bytes;
    /* What the space's indexes may retain between questions, and what they may
     * while it is indexes in use that need more. */
    size_t budget_bytes, limit_bytes;
    CettaCount source_occurrences;
    CettaCount keyed_occurrences;
    CettaCount uncertain_occurrences;
    CettaCount distinct_keys;
    size_t path_length;
    CettaSpacePathKeyKind key_kind;
    uint64_t universe_instance;
    uint64_t universe_epoch;
    uint64_t prefix_epoch;
} CettaSpacePathIndexInfo;

/* A free leading argument leaves the head trie only the head to select by;
 * a bound value after it is then the selective access, read before any cold
 * scan. A bound leading argument is also read from its position's index when
 * nothing after it is bound: one bucket, where the trie walks and collects. */
static inline bool space_path_index_leads(const Atom *pattern) {
    return pattern && pattern->kind == ATOM_EXPR && pattern->expr.len > 2u &&
        pattern->expr.elems[1] && pattern->expr.elems[1]->kind == ATOM_VAR;
}

/* Whether a column has an ordinary ground exact tree as its key. Encoded
 * and image-backed occurrences use the same structural hash; other representations
 * remain uncertain and collisions are checked by the matcher. This avoids
 * cutting a deep constant to the trie's wildcard. */
bool space_path_index_term_key_admits(const Atom *element);

/* Whether a pattern element is a value a position index keys by itself:
 * a symbol, string, truth value, integer or float. */
static inline bool space_path_index_scalar_key_admits(const Atom *element) {
    return element && (element->kind == ATOM_SYMBOL ||
        (element->kind == ATOM_GROUNDED &&
         (element->ground.gkind == GV_INT || element->ground.gkind == GV_FLOAT ||
          element->ground.gkind == GV_STRING || element->ground.gkind == GV_BOOL)));
}

/* A scalar prefix needs no second access path. Keep this admission test a
 * leaf; only nested patterns enter the explicit coordinate walker. */
static inline bool space_path_index_may_select(const Atom *pattern) {
    if (!pattern || pattern->kind != ATOM_EXPR || !atom_has_vars(pattern))
        return false;
    /* Bound columns beyond the trie's token window need a position index
     * even when every variable follows them. */
    for (CettaExprIndex position = CETTA_INDEX_CHILD_TOKEN_LIMIT;
         position < pattern->expr.len; position++) {
        const Atom *child = pattern->expr.elems[position];
        if (space_path_index_scalar_key_admits(child))
            return true;
    }
    for (CettaExprIndex position = 1u; position < pattern->expr.len; position++) {
        const Atom *child = pattern->expr.elems[position];
        if (child && child->kind == ATOM_EXPR &&
            space_path_index_term_key_admits(child))
            return true;
    }
    /* A two-coordinate bound prefix followed by one free scalar: the bound
     * field's position index answers it when that field is a scalar it
     * keys; a ground nested prefix stays with the trie. */
    if (pattern->expr.len == 3u && pattern->expr.elems[2] &&
        pattern->expr.elems[2]->kind == ATOM_VAR &&
        !atom_has_vars(pattern->expr.elems[0]) &&
        !atom_has_vars(pattern->expr.elems[1]))
        return space_path_index_scalar_key_admits(pattern->expr.elems[1]);
    for (CettaExprIndex position = 0u; position < pattern->expr.len; position++) {
        const Atom *child = pattern->expr.elems[position];
        /* The primary trie puts strings on its uncertain branch. A rigid
         * string prefix therefore needs the same maintained path index as
         * a rigid coordinate after a variable. Hash collisions remain
         * candidates and are rejected only by the exact matcher. */
        if (child && child->kind == ATOM_GROUNDED && child->ground.gkind == GV_STRING)
            return true;
        if (!atom_has_vars(child))
            continue;
        if (child->kind == ATOM_EXPR)
            return true;
        if (child->kind != ATOM_VAR)
            continue;
        /* Only the suffix after the first free coordinate can provide a
         * secondary path. A bound scalar prefix needs no per-item tests for
         * coordinates which cannot be secondary keys. */
        for (CettaExprIndex suffix = position + 1u;
             suffix < pattern->expr.len; suffix++) {
            child = pattern->expr.elems[suffix];
            if (child && (child->kind == ATOM_EXPR ||
                          space_path_index_scalar_key_admits(child)))
                return true;
        }
        return false;
    }
    return false;
}

bool space_path_index_candidates(
    Space *space, Atom *pattern, CettaIndex **out, CettaIndex *count);
/* The index serving a read of PATTERN, as the read's demand of it (the
 * caller's to free()), with *PRICE the occurrences it would hand over, counted
 * without reading them: the shortest offer among those kept for a flat
 * pattern's columns, else the index of the coordinate
 * space_path_index_candidates would choose.  NULL where no index serves the
 * read; *WANTED then says whether one could, the read's walk being rent
 * toward it (space_path_index_rent).  Nothing is built unless the rent paid
 * has reached the space's occurrences: then this read's index is. */
typedef struct CettaSpacePathDemand CettaSpacePathDemand;
CettaSpacePathDemand *space_path_index_offer(Space *space, Atom *pattern,
                                             CettaCount *price, bool *wanted);
/* The occurrences the demanded index hands over, as physical slots, ascending: the
 * occurrences its price counted.  False when the index is no longer kept, or holds
 * open occurrences while occurrences are marked. */
bool space_path_index_demand_occurrences(Space *space,
                                  const CettaSpacePathDemand *demand,
                                  CettaIndex **out, CettaCount *count);
CettaSpacePathDemand *space_path_index_demand_copy(
    const CettaSpacePathDemand *demand);
/* OCCURRENCES read by a walk for want of an index (space_path_index_offer). */
void space_path_index_rent(Space *space, CettaCount occurrence_count);
/* The occurrences of a pattern's head that its first bound column after the head
 * keys (a symbol, an integer or a ground symbolic term) admits, from that
 * column's index: an exact count's candidates, however broad, with no trie.
 * The index is built when `build` asks; false when no column is keyed or
 * the Space keeps no such index. */
bool space_path_index_lead_candidates(Space *space, Atom *pattern, bool build,
                                      CettaIndex **out, CettaIndex *count);
/* Equality can also select by a variable's identity. Never use its candidates
 * for unification or for equality up to renaming. */
bool space_path_index_equal_candidates(Space *space, Atom *term, bool build,
                                       CettaIndex **out, CettaIndex *count);
typedef struct {
    SymbolId head;
    CettaExprLen length;
    CettaExprIndex column;
    /* The key is KEY, or WORD: an integer's value, or a symbol's number. */
    enum {
        CETTA_SPACE_POSTING_ATOM = 0,
        CETTA_SPACE_POSTING_INTEGER,
        CETTA_SPACE_POSTING_SYMBOL,
    } form;
    Atom *key;
    uint64_t word;
    CettaIndex ceiling;
} CettaSpacePostingRead;

typedef struct {
    uint64_t placement, key;
    SymbolId head;
    CettaExprLen length;
    CettaExprIndex column;
    CettaSpacePathKeyKind kind;
    CettaIndex ceiling;
    /* A lower-bound search for the ceiling. At equality the two bounds
     * give the number of readable occurrences. */
    CettaCount lower, upper, next;
} CettaSpacePostingCursor;

typedef enum {
    CETTA_SPACE_POSTING_ITEM,
    CETTA_SPACE_POSTING_END,
    CETTA_SPACE_POSTING_STALE,
} CettaSpacePostingStep;

/* Find a prepared closed posting. A cursor keeps coordinates and the index
 * placement, with no borrowed pointer into the index directory. */
bool space_path_index_posting_open(Space *space, const CettaSpacePostingRead *read,
    CettaSpacePostingCursor *cursor);
/* The same occurrences at once in OUT, if they are no more than MOST: how many, or
 * UINT32_MAX where they are more, or no such index has them. */
uint32_t space_path_index_posting_few(Space *space, const CettaSpacePostingRead *read,
                                      CettaIndex *out, uint32_t most);
/* Perform one lower-bound comparison. False if the placement was replaced. */
bool space_path_index_posting_clip(Space *space, CettaSpacePostingCursor *cursor);
/* Read one slot after clipping. The caller separately checks its capture. */
CettaSpacePostingStep space_path_index_posting_next(Space *space,
    CettaSpacePostingCursor *cursor, CettaIndex *out);

/* The occurrences of a pattern's head whose first columns hold the pattern's bound
 * prefix (symbols, integers, strings, truth values, ground terms of
 * symbols), with the occurrences open there: a hash probe of the index kept for
 * that prefix's length, built when `build` asks, where the trie would
 * descend the prefix holding every occurrence of the space.  False when the
 * pattern binds no prefix, the Space keeps no such index, or the probe
 * would read more occurrences open in the prefix than occurrences its key holds, beyond
 * a few: those the trie descends by their shape. */
bool space_path_index_prefix_candidates(Space *space, Atom *pattern, bool build,
                                        CettaIndex **out, CettaIndex *count);
/* Prepare an ordinary matching index on increasing, noncontiguous child
 * positions after the head. Prefixes use the existing automatic selection.
 * This is a hint. Later reads use the normal matcher if the index is evicted
 * or a query has a different shape. */
bool space_path_index_prepare_projection(Space *space, const CettaExprIndex *columns,
                                         size_t count);
/* Extend a resident posting with one bound column that rejected candidates.
 * The full bound mask remains the fallback when the smaller refinement
 * cannot be served by a compound index. */
uint32_t space_path_index_projection_refine(Space *space, const Atom *pattern,
                                            uint32_t bound, uint32_t rejected);
typedef struct CettaSpaceProjectionBuild CettaSpaceProjectionBuild;
/* Start building the same index before adding it to the shared directory.
 * A resident index, or an ineligible request, leaves no pending build. */
CettaSpaceProjectionBuild *space_path_index_projection_build_open(
    Space *space, const CettaExprIndex *columns, size_t count);
/* Spend one unit per source occurrence and one to finish or discard.
 * A write to the captured revision cancels the build. When finished, the
 * builder is freed and PENDING is cleared. */
uint64_t space_path_index_projection_build_advance(
    Space *space, CettaSpaceProjectionBuild **pending, uint64_t allowance);
void space_path_index_projection_build_free(CettaSpaceProjectionBuild *build);
/* space_path_index_prefix_candidates, building the index, for a flat
 * pattern given by ids: headed by the symbol HEAD, and each of COLUMNS[1]
 * to COLUMNS[LEN - 1] a value's id, a symbol, an integer, a string or a
 * truth value, or CETTA_ATOM_ID_NONE where the pattern holds a variable. */
bool space_path_index_prefix_candidates_ids(Space *space, SymbolId head,
                                            const AtomId *columns,
                                            CettaExprLen len,
                                            CettaIndex **out,
                                            CettaIndex *count);
/* The number of leading columns after a pattern's head that a prefix key
 * can hold, 0 when it binds none. */
size_t space_path_index_prefix_bound(const Atom *pattern);
/* Retire the indexes of bound prefixes alone: the trie, once built, descends
 * every prefix they key. */
void space_path_indexes_retire_prefixes(Space *space);
void space_path_indexes_note_add(Space *space, AtomId id, CettaIndex position);
/* A trie and a posting can enumerate a bag in different orders. Taking
 * at most one candidate preserves both orders, even for an open row.
 * This only returns physical slots. Check the captured marks before
 * reading their contents, which may already have been reclaimed. */
bool space_path_index_marked_singleton(Space *space, Atom *pattern,
                                        CettaIndex **out, CettaIndex *count);
/* Candidates from an index that already serves this pattern's shape, as
 * physical slots, without building one and only when no open occurrence needs
 * refuting. The reader must exclude marked slots. */
bool space_path_index_existing_candidates(Space *space, Atom *pattern,
                                          CettaIndex **out, CettaIndex *count);
void space_path_indexes_note_swap_remove(Space *space, CettaIndex removed_occurrence,
                                         AtomId removed_id, CettaIndex moved_from,
                                         AtomId moved_id);
/* A stable contraction of the space's occurrences: every index keeps its surviving
 * occurrences, renumbered by the contraction's monotone map (removed occurrences map to
 * SPACE_OCCURRENCE_COORDINATE_REMOVED); an index it cannot keep is retired. */
void space_path_indexes_transport(Space *space, const CettaIndex *source_to_target,
                                  CettaCount source_len, CettaCount target_len);
/* A marked slot can remain in the posting until contraction. */
void space_path_indexes_note_mark(Space *space, CettaIndex slot, AtomId id);
/* After the prefix rewrite of a removal every index followed, the indexes
 * stamped `followed` take the Space's new prefix epoch. */
void space_path_indexes_adopt_prefix_epoch(Space *space, uint64_t followed);
void space_path_indexes_retire(Space *space);
/* Aggregate storage account, with the most recently created path's record.
 * False means this Space retains no path index. */
bool space_path_indexes_info(const Space *space, CettaSpacePathIndexInfo *out);

/* The head index: for each head symbol and expression length, the occurrences in
 * slot order, as a Prolog system keeps each predicate's clauses.  A query
 * that selects by its head alone, a symbol over variables, reads the occurrences
 * of its head and length merged in slot order with the occurrences any such query
 * may meet: occurrences of that length whose head is open, and occurrences that are
 * variables, private carriers or undecoded.  It reads them lazily, so the
 * first match costs no more than the occurrences before it.
 *
 * The index holds occurrences, not logical positions.  A removal by mark leaves
 * the occurrences in place; readers skip the marked ones, and each posting keeps
 * the count of its leading occurrences known removed, so a drain from the front
 * passes each removed occurrence once.  Appends extend it; any other change to
 * the occurrences retires it.  It refutes candidates only; matching decides. */
typedef struct CettaSpaceHeadIndex CettaSpaceHeadIndex;

typedef struct {
    CettaSpaceHeadIndex *index;
    /* Positions in the head's posting, the open occurrences of its length and the
     * occurrences every query reads; a posting that does not exist is empty. */
    uint32_t keyed, open;
    CettaCount keyed_next, open_next, every_next;
} CettaSpaceHeadCursor;

/* Whether `pattern` selects by its head alone: a symbol head over
 * variables, with no carrier inside. */
bool space_head_index_admits(const Atom *pattern);
/* Open a cursor over the Space's head index for an admitted pattern,
 * building the index first when the Space has none current.  False when
 * the Space keeps no such index. */
bool space_head_index_open(Space *space, const Atom *pattern,
                           CettaSpaceHeadCursor *cursor);
/* A cursor over the occurrences that any pattern headed by the symbol HEAD
 * over LENGTH elements may meet, whatever its other elements: HEAD's
 * occurrences of LENGTH, those of an open head of LENGTH and those every
 * query reads, in slot order.  LENGTH counts the head and is at least 1.
 * False when the Space keeps no such index. */
bool space_head_index_open_key(Space *space, SymbolId head, CettaExprLen length,
                               CettaSpaceHeadCursor *cursor);
/* Retain this index only under a pinned occurrence view. No occurrences are lent
 * here; first construction builds the Space's shared head projection. */
CettaSpaceHeadIndex *space_head_index_prepare(Space *space);
/* Bit i (1..31) proves every candidate for this head and length
 * has a signed 32-bit integer at position i. Zero is no certificate.
 * The guarantee expires at the next insertion or change of view. */
uint32_t space_head_i32_columns(Space *space, SymbolId head, CettaExprLen length);
/* Open the head and arity postings at the first slot of a pinned read.
 * The view's marks and ceiling govern which candidates are visible. */
void space_head_index_open_captured(CettaSpaceHeadIndex *index, SymbolId head,
    CettaExprLen length, CettaIndex first, CettaSpaceHeadCursor *cursor);
/* Candidates for exact syntactic heads at every arity, including bare
 * symbols. Uncertain carriers are included for the caller's exact filter.
 * The returned raw slot coordinates are sorted and occurrence-preserving. */
bool space_head_index_select_heads(const CettaSpaceHeadIndex *index,
    const SymbolId *heads, size_t count, CettaIndex ceiling,
    CettaIndex **occurrences_out, CettaCount *count_out);
bool space_head_index_select_heads_from(const CettaSpaceHeadIndex *index,
    const SymbolId *heads, size_t count, CettaIndex first, CettaIndex ceiling,
    CettaIndex **occurrences_out, CettaCount *count_out);
/* The cursor's next occurrence below `ceiling` that `marks` (a bitmap over
 * [0, mark_occurrences), NULL when none) does not mark; false at the end. */
/* How many occurrences the cursor has not passed yet, removed ones among them. */
CettaCount space_head_index_left(const CettaSpaceHeadCursor *cursor);
bool space_head_index_next(CettaSpaceHeadCursor *cursor, CettaIndex ceiling,
                           const uint64_t *marks, CettaIndex mark_occurrences,
                           CettaIndex *occurrence_out);
/* Start at the lower bounds of a captured ceiling. The occurrence reader
 * checks the marks on its own pin, including those detached by a write. */
bool space_head_index_previous(CettaSpaceHeadCursor *cursor, CettaIndex *occurrence_out);
/* Only for a forward scalar validation of an unmarked, complete posting.
 * The keyed prefix is shared. Open and universal rows are always visited.
 * Publish only after the remaining rows have all passed the check. */
void space_head_index_skip_checked_scalars(CettaSpaceHeadCursor *cursor);
void space_head_index_note_checked_scalars(const CettaSpaceHeadCursor *cursor);
void space_head_index_note_add(Space *space, AtomId id, CettaIndex slot);
/* An unordered removal: the occurrence at `removed_occurrence` leaves and the last occurrence, at
 * `moved_from`, takes its place; the index keeps both in slot order, or is
 * retired. */
void space_head_index_note_swap_remove(Space *space, CettaIndex removed_occurrence,
                                       AtomId removed_id, CettaIndex moved_from,
                                       AtomId moved_id);
/* After the prefix rewrite of a removal by mark, which moves no occurrence. */
void space_head_index_adopt_prefix_epoch(Space *space, uint64_t followed);
/* Retire the Space's head index: freed at once, or, while cursors are
 * pinned to the Space's occurrences, kept for them and freed once none is. */
void space_head_index_retire(Space *space);
/* Detach the Space's head index for a pinned view that takes its occurrences. */
CettaSpaceHeadIndex *space_head_index_take(Space *space);
void space_head_index_free(CettaSpaceHeadIndex *index);

#endif
