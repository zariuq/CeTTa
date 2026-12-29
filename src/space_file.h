#ifndef CETTA_SPACE_FILE_H
#define CETTA_SPACE_FILE_H

#include "native/mam/cetta_mam_place.h"
#include "native/mam/cetta_mam_columns.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* A space file, format v1 ("CETTASF1"): a space's flat facts in an immutable
 * read-only file that is mapped and read in place.
 *
 * The file holds a strictly sorted dictionary of the symbols its facts use
 * (each once), each fact as its arity and its symbols' dictionary positions
 * (LEB128 varints) preserving insertion order and multiset multiplicity
 * (physical fact IDs 0 .. fact_count - 1), and zero or more sorted column-order
 * indexes (Mettapedia.Machines.SpaceFileRuns).  Each order specifies a sequence
 * of distinct columns [c_0, ..., c_{w-1}] and stores two aligned arrays:
 *
 *   order keys   N tuples of w key codes (u32 when symbol_count < UINT32_MAX,
 *                else u64): 0 when col >= arity, else 1 + symbol_code
 *   order facts  N physical fact IDs (u64), sorted strictly ascending by
 *                (order_keys[i], order_facts[i])
 *
 * All integers are little-endian:
 *
 *   header       magic "CETTASF1", version=1, flags=0, key_width (4 or 8),
 *                counts and section offsets (120 bytes)
 *   dict index   (symbols + 1) u64 offsets into dict bytes
 *   dict bytes   symbol bytes back to back, strictly ascending
 *   rec index    (facts + 1) u64 offsets into rec bytes
 *   rec bytes    per fact: arity, then one dictionary position per field
 *   order index  (orders + 1) u64 offsets into order cols
 *   order cols   u32 column indices, 8-byte padded before order data
 *   order data   for each order k: order_keys_k (8-byte padded), order_facts_k
 *
 * Laws (Mettapedia.Machines.SpaceFileLaws, SpaceFileRuns, SpaceFileOverlay):
 * - reading back facts 0 .. fact_count - 1 recovers the exact bag in insertion
 *   order and multiplicity;
 * - a prefix seek on any order's leading columns reads one contiguous run and
 *   yields the exact bag a scan selects;
 * - when prefix_len == order.width, all rows in the run share the same key, so
 *   tie-breaking by fact_id yields rows in strictly ascending source order
 *   without sorting; for partial prefixes (prefix_len < order.width), the
 *   cursor exposes fact_ordered == false so callers may sort only the K hits;
 * - an absent prefix symbol answers empty without reading any record.
 *
 * Validation discipline:
 * - `cetta_space_file_open` maps AND fully validates every offset, symbol,
 *   record, permutation and order before returning;
 * - `cetta_space_file_open_view` checks ONLY the bounded header, section spans
 *   and order specs in O(1 + order_count) for prevalidated immutable backing.
 *   It leaves `cetta_space_file_is_validated(file) == false`, enforces
 *   per-access bounds and prefix-agreement guards, and NEVER implies
 *   validation or supplies authoritative absence, count, or uniqueness. */

enum {
    CETTA_SPACE_FILE_MAX_ORDER_WIDTH = 16u,
    CETTA_SPACE_FILE_VISIBLE_INLINE = 32u
};

typedef struct {
    const char *bytes;
    uint32_t length;
} CettaSpaceFileField;

/* A projection is a demand on a single row. The caller supplies arity
 * and wanted. On success only the requested fields are initialized.
 * A zero in a spelling is a byte, never a terminator. */
typedef struct {
    uint64_t wanted;
    uint32_t arity;
    CettaSpaceFileField fields[CETTA_MAM_COLUMN_LIMIT];
} CettaSpaceFileColumns;

typedef struct {
    const CettaSpaceFileField *fields;
    uint32_t arity;
} CettaSpaceFileFact;

typedef struct {
    const uint32_t *columns;
    uint32_t width;
} CettaSpaceFileOrder;

/* Caller-owned read observer for pure read-only record decoding with zero
 * shared or thread-local writes. */
typedef struct {
    uint64_t records_read;
} CettaSpaceFileReadObserver;

/* Read-only mask of blocked physical row IDs (tombstones / consumed single
 * occurrences).  Any unused field may be NULL / 0; readers never mutate it. */
typedef struct {
    const uint64_t *blocked_bits;        /* bit i set => physical row i blocked */
    uint64_t blocked_bits_limit;         /* number of valid bits in blocked_bits */
    const uint64_t *blocked_sorted;      /* optional ascending blocked row IDs */
    size_t blocked_sorted_count;
    bool (*is_blocked)(const void *ctx, uint64_t fact_id);
    const void *ctx;
} CettaSpaceFileMask;

bool cetta_space_file_mask_hides(const CettaSpaceFileMask *mask, uint64_t index);

/* Read-only borrowed live tail appended after surviving file facts
 * (Mettapedia.Machines.Cursor.FileOccurrences.layered).  No tail storage or
 * logical IDs are owned by the file layer.  If `matches` is non-NULL, it
 * decides tail membership for each index in [0, count); otherwise `facts`
 * must hold `count` flat facts matched against the cursor's bound columns. */
typedef struct {
    const CettaSpaceFileFact *facts;
    size_t count;
    bool (*matches)(const void *ctx, size_t tail_index);
    const void *ctx;
} CettaSpaceFileTail;

typedef enum {
    CETTA_SPACE_FILE_ITEM_FILE = 0,
    CETTA_SPACE_FILE_ITEM_TAIL = 1
} CettaSpaceFileItemSource;

typedef struct {
    CettaSpaceFileItemSource source;
    uint64_t index;      /* physical fact_id for FILE; tail_index for TAIL */
    CettaMamPlace place; /* cetta_space_file_place(fact_id) for FILE; {0,0} for TAIL */
} CettaSpaceFileVisibleItem;

typedef struct CettaSpaceFile CettaSpaceFile;

typedef struct {
    const CettaSpaceFile *file;
    uint64_t order_index;
    uint64_t next;
    uint64_t end;
    uint64_t prev_fact;
    uint64_t prefix_codes[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
    uint32_t prefix_len;
    bool fact_ordered;
    bool has_prev;
    bool corrupt;
} CettaSpaceFileCursor;

/* Ordered selective cursor over a validated immutable file (with blocked
 * physical rows masked out, in strictly increasing physical fact_id order
 * including for partial prefixes) followed by a borrowed live tail.
 * Writes nothing to the shared `CettaSpaceFile`, `mask`, or `tail`.
 * Must be released with `cetta_space_file_visible_cursor_close`. */
typedef struct {
    const CettaSpaceFile *file;
    const CettaSpaceFileMask *mask;
    CettaSpaceFileTail tail;
    bool has_tail;
    uint8_t file_mode;
    uint64_t order_index;
    uint64_t file_next;
    uint64_t file_end;
    size_t tail_next;
    uint32_t query_cols[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
    CettaSpaceFileField query_fields[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
    uint32_t query_len;
    uint32_t residual_cols[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
    uint64_t residual_codes[CETTA_SPACE_FILE_MAX_ORDER_WIDTH];
    uint32_t residual_len;
    uint32_t residual_max_col;
    CettaMamColumnLinks links;
    uint64_t *heap;
    size_t heap_len;
    uint64_t inline_heap[CETTA_SPACE_FILE_VISIBLE_INLINE];
} CettaSpaceFileVisibleCursor;

/* Writes `count` facts to `path` with the default single-column order [0].
 * False on an I/O or allocation failure. */
bool cetta_space_file_write(const char *path, const CettaSpaceFileFact *facts,
                            size_t count);

/* Writes `count` facts to `path` with `order_count` column-order indexes.
 * Each order must have 1 <= width <= CETTA_SPACE_FILE_MAX_ORDER_WIDTH and
 * distinct column indices.  When `order_count == 0`, writes default order [0]. */
bool cetta_space_file_write_ordered(const char *path,
                                    const CettaSpaceFileFact *facts,
                                    size_t count,
                                    const CettaSpaceFileOrder *orders,
                                    size_t order_count);

/* Maps and fully validates `path`.  NULL, with `*error` naming the reason when
 * `error` is given, for an unreadable or malformed file. */
CettaSpaceFile *cetta_space_file_open(const char *path, const char **error);

/* As open, also checking a consumer's data domain while validating
 * the records. The head is NULL for the empty expression. No fact is
 * published until all records and all indexes have passed validation. */
typedef bool (*CettaSpaceFileAdmit)(const CettaSpaceFileField *head,
                                    uint32_t arity, void *ctx);
CettaSpaceFile *cetta_space_file_open_facts(const char *path,
                                            CettaSpaceFileAdmit admit,
                                            void *ctx, const char **error);

/* Maps `path` and checks ONLY the bounded header, section bounds and order
 * specs in O(1 + order_count) for prevalidated, immutable backing files.
 * Leaves `cetta_space_file_is_validated(file) == false`.  Never implies
 * validation or supplies authoritative absence/count/unique. */
CettaSpaceFile *cetta_space_file_open_view(const char *path, const char **error);

/* Runs full validation on an open view.  On success, marks `file` validated.
 * Call only with exclusive ownership before sharing across reader threads. */
bool cetta_space_file_validate(CettaSpaceFile *file, const char **error);

bool cetta_space_file_is_validated(const CettaSpaceFile *file);

void cetta_space_file_close(CettaSpaceFile *file);

uint64_t cetta_space_file_fact_count(const CettaSpaceFile *file);
uint64_t cetta_space_file_symbol_count(const CettaSpaceFile *file);
uint64_t cetta_space_file_order_count(const CettaSpaceFile *file);
/* Monotonic, non-reused identity of this open handle (0 when NULL). */
uint64_t cetta_space_file_identity(const CettaSpaceFile *file);

/* Copies the column list of `order_index` into `columns_out[0..capacity-1]`
 * and stores its width in `*width_out`. */
bool cetta_space_file_order_columns(const CettaSpaceFile *file,
                                    uint64_t order_index,
                                    uint32_t *columns_out,
                                    uint32_t capacity,
                                    uint32_t *width_out);

/* Selects an order whose leading columns equal `columns[0..prefix_len-1]`.
 * Prefers an exact-width match (`width == prefix_len`, guaranteeing strictly
 * ascending physical fact_id order without sorting), otherwise the narrowest
 * matching order.  When `prefix_len == 0`, picks order 0 if any exists. */
bool cetta_space_file_find_order(const CettaSpaceFile *file,
                                 const uint32_t *columns,
                                 uint32_t prefix_len,
                                 uint64_t *order_index_out,
                                 bool *fact_ordered_out);

/* The fields of fact `index`, pointing into the mapping, into `fields`
 * (room for `capacity`); `*arity_out` is the fact's arity.  Borrowed slices
 * remain valid only while `file` stays open.  Pure read-only: writes nothing
 * to shared state or TLS; `cetta_space_file_fact_observed` updates only
 * caller-owned `*observer` when non-NULL. */
bool cetta_space_file_fact(const CettaSpaceFile *file, uint64_t index,
                           CettaSpaceFileField *fields, uint32_t capacity,
                           uint32_t *arity_out);
bool cetta_space_file_fact_observed(const CettaSpaceFile *file, uint64_t index,
                                    CettaSpaceFileField *fields,
                                    uint32_t capacity, uint32_t *arity_out,
                                    CettaSpaceFileReadObserver *observer);

/* A borrowed place inside one open `CettaSpaceFile`: `syntax` is the physical
 * record number (`0 .. fact_count - 1`) and `context` is 0.  Borrowed slices
 * read through a place are valid only within the owner file's lifetime. */
static inline CettaMamPlace cetta_space_file_place(uint64_t fact_index) {
    return (CettaMamPlace){.syntax = fact_index, .context = 0u};
}

/* Pure read-only borrowed place inspection (writes nothing to `file`; safe
 * under concurrent readers).  Rejects `place.context != 0`. */
bool cetta_space_file_place_arity(const CettaSpaceFile *file,
                                  CettaMamPlace place,
                                  uint32_t *arity_out);
bool cetta_space_file_place_field(const CettaSpaceFile *file,
                                  CettaMamPlace place,
                                  uint32_t field_index,
                                  CettaSpaceFileField *field_out);
bool cetta_space_file_place_fields(const CettaSpaceFile *file,
                                   CettaMamPlace place,
                                   CettaSpaceFileField *fields,
                                   uint32_t capacity,
                                   uint32_t *arity_out);

/* Positions a cursor on the facts whose first symbol is `key` (using an order
 * starting at column 0, preferring exact order [0]).  False, with an empty
 * cursor, when the dictionary does not hold `key` or no matching order exists;
 * no record is decoded during seek. */
bool cetta_space_file_seek(const CettaSpaceFile *file,
                           const char *key, uint32_t key_length,
                           CettaSpaceFileCursor *cursor);

/* Positions a cursor on the facts whose leading `prefix_len` columns in
 * `order_index` equal `prefix[0..prefix_len-1]`.  Returns true when all prefix
 * symbols exist in the dictionary (the run itself may be empty if those symbols
 * only appear in other columns); returns false with an empty cursor if any
 * prefix symbol is absent from the dictionary, if arguments are invalid, or if
 * an unvalidated view detects local corruption.  Never decodes records during
 * seek. */
bool cetta_space_file_seek_prefix(const CettaSpaceFile *file,
                                  uint64_t order_index,
                                  const CettaSpaceFileField *prefix,
                                  uint32_t prefix_len,
                                  CettaSpaceFileCursor *cursor);

/* The next physical fact number (or borrowed place), or false when the run is
 * over or an unvalidated view encounters local corruption. */
bool cetta_space_file_cursor_next(CettaSpaceFileCursor *cursor,
                                  uint64_t *fact_index);
bool cetta_space_file_cursor_next_place(CettaSpaceFileCursor *cursor,
                                        CettaMamPlace *place_out);

/* True iff the cursor yields physical fact IDs in strictly increasing source
 * order without extra sorting (`prefix_len == order.width` or at most 1 hit). */
bool cetta_space_file_cursor_fact_ordered(const CettaSpaceFileCursor *cursor);

/* True iff an unvalidated view encountered local corruption during seek or
 * iteration (always false on a validated file). */
bool cetta_space_file_cursor_corrupt(const CettaSpaceFileCursor *cursor);

/* Authoritative O(log N) exact remaining / prefix count.  REFUSES (returns
 * false, `*count_out = 0`) whenever `!cetta_space_file_is_validated(file)` so
 * a header-only view can never supply authoritative absence, count or unique. */
bool cetta_space_file_cursor_validated_remaining(const CettaSpaceFileCursor *cursor,
                                                 uint64_t *count_out);
bool cetta_space_file_prefix_count_validated(const CettaSpaceFile *file,
                                             uint64_t order_index,
                                             const CettaSpaceFileField *prefix,
                                             uint32_t prefix_len,
                                             uint64_t *count_out);

/* Collects remaining physical fact IDs from `cursor` in strictly increasing
 * source order into `fact_ids_out[0..capacity-1]`.  Streams directly without
 * sorting when `cetta_space_file_cursor_fact_ordered(cursor)` is true; sorts
 * only the K collected candidates otherwise.  Returns false on capacity
 * overflow or local corruption. */
bool cetta_space_file_cursor_collect_ordered(CettaSpaceFileCursor *cursor,
                                             uint64_t *fact_ids_out,
                                             size_t capacity,
                                             size_t *count_out);

/* Opens an ordered selective cursor over a VALIDATED immutable file with
 * optional blocked physical row mask and optional borrowed live tail
 * (Mettapedia.Machines.Cursor.FileOccurrences.layered).
 * - Refuses (returns false) unless `cetta_space_file_is_validated(file)`.
 * - Yields every unblocked matching file fact in strictly increasing physical
 *   `fact_id` order (including for partial prefixes, without decoding
 *   unselected records or sorting full runs before the first result), then
 *   every matching live tail index in strictly increasing tail order.
 * - Borrowed `file`, `mask`, `tail`, and `prefix` byte slices must outlive the
 *   cursor and its clones.  Zero writes to shared state. */
bool cetta_space_file_visible_cursor_open(const CettaSpaceFile *file,
                                          const uint32_t *columns,
                                          const CettaSpaceFileField *prefix,
                                          uint32_t prefix_len,
                                          const CettaSpaceFileMask *mask,
                                          const CettaSpaceFileTail *tail,
                                          CettaSpaceFileVisibleCursor *cursor);

/* A file-only selection may require equal field pairs. Passing false
 * for ordered is reserved for consumers insensitive to enumeration order.
 * A nonempty link table also constrains arity. */
bool cetta_space_file_select(const CettaSpaceFile *file, const uint32_t *columns,
                             const CettaSpaceFileField *prefix, uint32_t n,
                             const CettaMamColumnLinks *links, bool ordered,
                             const CettaSpaceFileMask *mask, CettaSpaceFileVisibleCursor *cursor);

bool cetta_space_file_visible_cursor_next(CettaSpaceFileVisibleCursor *cursor,
                                          CettaSpaceFileVisibleItem *item_out);

/* A bounded file selection can lend columns during the residual
 * tests. The projection is optional and is never kept by the cursor. */
bool cetta_space_file_selected_next(CettaSpaceFileVisibleCursor *cursor,
                                    CettaSpaceFileVisibleItem *item_out,
                                    CettaSpaceFileColumns *projection);

/* Count visible records of one arity below end satisfying all given
 * columns. The observer asks for multiplicity, so the order of the run
 * is immaterial. A fully covered, unmasked uniform-width run needs no
 * record reads. On failure neither count nor examined is an answer. */
bool cetta_space_file_count(const CettaSpaceFile *file, uint64_t end,
                            uint32_t arity, const uint32_t *columns,
                            const CettaSpaceFileField *prefix, uint32_t n,
                            const CettaSpaceFileMask *mask, uint64_t *count,
                            uint64_t *examined);

/* Clones an open visible cursor at its exact current position (file or tail)
 * with no shared mutable state between original and clone.  Caller must close
 * both cursors independently. */
bool cetta_space_file_visible_cursor_clone(const CettaSpaceFileVisibleCursor *src,
                                           CettaSpaceFileVisibleCursor *dst);

void cetta_space_file_visible_cursor_close(CettaSpaceFileVisibleCursor *cursor);

/* O(1) sound upper bound on remaining visible file items (exact when no mask
 * and no residual column filter are active). */
bool cetta_space_file_visible_cursor_file_upper_bound(
    const CettaSpaceFileVisibleCursor *cursor, uint64_t *upper_out);

/* Compaction (Mettapedia.Machines.SpaceFileOverlay): writes to `path` a new
 * file holding what a space over `file` holds: the file's facts that no
 * tombstone hides, in their order (a tombstone hides every copy of its
 * fact), then the `added` facts, preserving `file`'s column orders.  The new
 * file numbers its facts afresh, 0, 1, 2, ..., so survivors keep their order.
 * False on an I/O, validation or allocation failure. */
bool cetta_space_file_compact(const CettaSpaceFile *file,
                              const CettaSpaceFileFact *added,
                              size_t added_count,
                              const CettaSpaceFileFact *tombstones,
                              size_t tombstone_count, const char *path);

#endif
