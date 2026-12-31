/* tcalc_records.h - the records the tcalc core keeps.  Private to the core
 * (tcalc_core.c) and to the generated list functions (tcalc_lists.generated.h). */
#ifndef CETTA_TCALC_RECORDS_H
#define CETTA_TCALC_RECORDS_H

#include "tcalc_core.h"
#include "../mam/cetta_mam_compact_index.h"
#ifdef TC_MOVE_TABLES
#include <stdlib.h>
#include <string.h>
#endif

/* What works on a term with variables calls itself once for each list around a
 * variable. In a program a variable stands at most TC_RULE_DEPTH lists deep, the
 * two sides of a contextual rewrite nest at most as deep, and premises nest at
 * most TC_PREMISE_DEPTH deep in premises. A term without variables nests as
 * deep as memory allows. */
enum { TC_RULE_DEPTH = 4096, TC_PREMISE_DEPTH = 1024 };
/* While a program is read there is no question whose budget could pay for the
 * value of an application. A sort is written with at most so many of them. */
enum { TC_WRITTEN_STEPS = 4096 };

/* One term of the table.  The kind is a TcKind (tcalc_core.h). */
typedef struct {
    uint8_t kind;
    uint8_t ground;   /* TC_NODE_GROUND: mentions no local and no unknown       */
    uint8_t binder_flags; /* memoized by the binder walk, cleared on ID reuse */
    uint8_t binding;      /* contains a native binding form */
    uint32_t length;  /* expression: items; symbol, string: bytes              */
    uint32_t start;   /* expression: first item; symbol, string: first byte    */
    uint32_t loose;   /* low word of the cached loose de Bruijn range */
    int64_t value;    /* scalar payload, or first item and weak parent in an expression */
    uint32_t head;    /* expression starting with a symbol: that symbol, else 0 */
    /* The interning index keeps the hash itself. An open expression
     * with a binder summary reuses this word for possible loose slots. */
    uint32_t hash;
} TcNode;

enum { TC_RECYCLED_NODE = UINT8_MAX };
/* Ground terms can also exclude a Free constructor or a private proof
 * marker. A missing bit always permits the ordinary walk. */
enum { TC_NODE_GROUND = 1, TC_NODE_NUMBER = 2, TC_NODE_NO_FREE = 4, TC_NODE_NO_PRIVATE = 8 };
/* The second item of a number stands for its half: this bit and the place of the number's entry. No term has a number
 * of its own with this bit. */
#define TC_HALF (UINT32_C(1) << 31)
/* TcNode.binding bit layout (zero node size growth, propagated by single OR in intern()):
 *   bit 0 (0x01): contains a TC_BINDING native binding form
 *   bits 1..6 (0x02..0x40): contains (tracked_head, tracked_key[0..5])
 *   bit 7 (0x80): contains (tracked_head, <any other key>) */
enum {
    TC_NODE_BINDING = 0x01,
    TC_NODE_PARAM_OTHER = 0x80,
    TC_NODE_PARAM_MASK = 0xFE,
    TC_TRACKED_SLOTS = 6
};
enum {
    TC_INFO_HAS_APPLICATION = 1,
    TC_INFO_HAS_BUILDER = 2,
    TC_INFO_RANGE_HIGH = 4,
    TC_INFO_KNOWN = 8,
    TC_INFO_HAS_LOCAL_NAME = 16,
    TC_INFO_EDIT_RIGID = 32,
    TC_INFO_EDIT_INDEX = 64,
    TC_INFO_EDIT_DYNAMIC = 96,
    TC_INFO_EDIT_LAMBDA = 128,
    TC_INFO_EDIT_MASK = TC_INFO_EDIT_DYNAMIC | TC_INFO_EDIT_LAMBDA
};

/* An expression has no scalar payload. Keep its first item in the
 * high word and its weak first parent in the low word. Use unsigned
 * arithmetic for the layout and convert within the signed range. */
static inline int64_t tc_expression_word(TcTerm first, TcTerm parent) {
    uint64_t bits = ((uint64_t)first << 32) | parent;
    return bits <= INT64_MAX ? (int64_t)bits : -1 - (int64_t)(UINT64_MAX - bits);
}

static inline TcTerm tc_expression_label(int64_t word) {
    return (TcTerm)((uint64_t)word >> 32);
}

/* Inline small-tuple encoding (opt-in per table via tc_terms_enable_inline_small)
 * and overflow-slot hint bit (ParentIndex.Siblings):
 *   - Every ordinary live TcTerm ID is strictly < TC_HALF = (1u << 31), so bit 31
 *     of TcNode.head, TcNode.start, and the low 32 bits of expression TcNode.value
 *     are free.
 *   - When (n->head & TC_INLINE_FLAG) is clear (all legacy tables, arity >= 4,
 *     TC_NODE_NUMBER, non-expressions, or any item >= TC_HALF), TcNode is bit-for-bit
 *     identical to the external t->item[] layout.
 *   - When (n->head & TC_INLINE_FLAG) is set (length <= 3, all items < TC_HALF):
 *       items[0] = tc_expression_label(n->value)
 *       items[1] = n->start & ~TC_INLINE_HEAD_SYM
 *       items[2] = n->head  & ~TC_INLINE_FLAG
 *       head_sym = (n->start & TC_INLINE_HEAD_SYM) ? items[0] : 0
 *     Unused inline words are zero once these flags are masked out.
 *   - TC_PARENT_HAS_SLOT (bit 31 of low-32 expression TcNode.value) is a monotone
 *     write-once hint recording that at least one sibling expression anchored at
 *     this child was inserted into the overflow hash table. */
#define TC_INLINE_FLAG     (UINT32_C(1) << 31)
#define TC_INLINE_HEAD_SYM (UINT32_C(1) << 31)
#define TC_PARENT_HAS_SLOT (UINT32_C(1) << 31)

static inline __attribute__((always_inline)) TcTerm tc_expression_parent(int64_t word) {
    return (TcTerm)((uint32_t)word & ~TC_PARENT_HAS_SLOT);
}

static inline __attribute__((always_inline)) bool tc_expression_has_slot(int64_t word) {
    return (((uint32_t)word) & TC_PARENT_HAS_SLOT) != 0;
}

static inline __attribute__((always_inline)) TcTerm tc_inline_item_words(
        int64_t value, uint32_t start, uint32_t head, uint32_t i) {
    if (i == 0) return tc_expression_label(value);
    if (i == 1) return start & ~TC_INLINE_HEAD_SYM;
    return head & ~TC_INLINE_FLAG;
}

static inline __attribute__((always_inline)) TcTerm tc_head_sym_words(
        int64_t value, uint32_t start, uint32_t head) {
    if (head & TC_INLINE_FLAG)
        return (start & TC_INLINE_HEAD_SYM) ? tc_expression_label(value) : 0u;
    return head;
}

static inline __attribute__((always_inline)) bool tc_node_is_inline(const TcNode *n) {
    return (n->head & TC_INLINE_FLAG) != 0;
}

static inline __attribute__((always_inline)) TcTerm tc_node_head_sym(const TcNode *n) {
    return tc_head_sym_words(n->value, n->start, n->head);
}

static inline __attribute__((always_inline)) TcTerm tc_node_item_inline(const TcNode *n, uint32_t i) {
    return tc_inline_item_words(n->value, n->start, n->head, i);
}

/* Whoever keeps notes about the terms of a table by their numbers. A
 * collection gives the numbers of the terms it drops to other terms and
 * moves the items of the terms it keeps, and tells each reader so. */
typedef struct TcTermReader {
    struct TcTermReader *next;
    void (*collected)(struct TcTermReader *);
} TcTermReader;

/* Active construction-time normalizer entry owned directly by TcTerms. */
enum { TC_NORM_NONE = 0, TC_NORM_CANCEL = 1, TC_NORM_CARRIER = 2 };
enum { TC_NORM_INLINE = 8 };
typedef struct {
    TcTerm head;        /* cancel.outer or carrier.head */
    TcTerm aux;         /* cancel.inner or carrier.unit (0 when none) */
    uint8_t norm_kind;  /* TC_NORM_CANCEL or TC_NORM_CARRIER */
    uint8_t coll_kind;  /* TC_BAG, TC_SET or TC_VECTOR */
    bool flatten;
    bool open;
} TcNormEntry;

typedef struct {
    uint32_t count;
    uint32_t open_idx;
    TcNormEntry inline_entries[TC_NORM_INLINE];
    TcNormEntry *extra;
    size_t extra_len;
} TcNormSnapshot;
typedef struct { uint32_t hash; TcTerm id; } TcExtraKey;

/* Optional read-only observation of a scoped product before equal
 * successors can share one state. Borrowed for a single exploration
 * of this pool. The observer never modifies the table or the result. */
typedef struct {
    void *context;
    void (*observe)(void *context, const TcTerms *terms, TcTerm product, uint32_t spelling);
} TcProductObserver;

/* A proposed single-valued column on one fixed carrier. The exploration
 * checks the actual view before substituting a direct lookup for a scan. */
typedef struct { TcTerm head; uint32_t width, field; } TcSlotKey;

/* One word per writer marks readers that need another probe. Group
 * adjacent declarations for a large program. Sharing a bit can only
 * request extra probes. */
static inline uint32_t tc_reconsider_span(uint32_t rules) {
    return 1u + (rules ? (rules - 1u) / 64u : 0);
}
/* Only defaults first assigned by a temporary question need restoring. */
typedef struct {
    TcTerm *slots;
    size_t used, capacity;
} TcSpellingWrites;

struct TcTerms {
    TcNode *node;
    size_t nodes;
    uint32_t *item;
    size_t base_nodes;
    const void *base;
    size_t node_cap, live;
    TcTerm recycled, recycled_min, recycled_max;
    TcTerm *dirty_anchor;
    size_t dirty_anchors, dirty_anchor_cap;
    TcTerm *reused;
    size_t reused_len, reused_cap;
    size_t items, item_cap;
    char *byte;
    size_t bytes, byte_cap;
    uint64_t *slot; /* high half is hash, low half is term id */
    size_t slots, indexed;
    CettaMamBucket10 *buckets; /* optional 10-way SWAR compact index */
    size_t bucket_count, bucket_overflows, compact_deletes;
    TcExtraKey *extra_keys; /* side keys from tc_index_term (digit twins, custom hashes) */
    size_t extra_keys_len, extra_keys_cap;
    bool compact_index;
    uint32_t *seen;
    TcTerm *seen_value;
    size_t seen_cap;
    uint32_t walk;
    TcTerm *decided;
    size_t decided_len, decided_cap;
    /* Presentation trees are outside the interning and equality tables. */
    uint32_t *spelling; size_t spelling_cap;
    uint32_t *labels; size_t labels_len, labels_cap;
    bool failed;
    bool measure;
    bool has_binding;
    bool track_new;
    bool dirty_anchor_overflow;
    bool reused_overflow;
    bool extra_indexed;
    /* A compiled rule image marks its binder forms by integers. In every
     * other table an integer at the head of an expression is a field. */
    bool integer_marks;
    /* Active construction-time normalization laws (0 when inactive). */
    uint32_t norm_count;
    uint32_t norm_open_idx;
    TcNormEntry norm_inline[TC_NORM_INLINE];
    TcNormEntry *norm_extra;
    size_t norm_extra_cap;
    uint32_t track_anchor_limit; /* record dirty weak-parent anchors strictly below this ID (0 = off) */
    uint32_t track_reused_limit; /* record popped recycled IDs strictly below this ID (0 = off) */
    TcTerm tracked_head;
    TcTerm tracked_keys[TC_TRACKED_SLOTS];
    unsigned tracked_count;
    uint64_t hits, misses, probes, max_probe, collections, copied_bytes;
    uint32_t declarations; /* the last number given to the declarations of a program */
    /* What the checks of formation remember of these terms (tcalc_formation.c). */
    void *formed;
    void (*free_formed)(void *);
    /* A released binder waits here for its next user. Its caches name
     * terms of this table. */
    void *idle_binder;
    void (*free_binder)(void *);
    TcTermReader *readers;
    /* The solver of scoped requests, kept with the terms it has read. */
    void *solver;
    void (*free_solver)(void *);
    /* The natural numbers, once a program has named their constructors (tcalc_digits.c). */
    void *digits;
    TcTerm await_head, whenever_head, scope_head, rewrite_head, rewrite_label, quote_head, drop_head;
    TcTerm clauses_head, rest_head;
    uint64_t issued; /* names exported by earlier decisions on this table */
    bool inverse_patterns, clause_patterns;
    bool text_marker;  /* conservative for the lifetime of the arena */
    /* Opt-in per-table inline 0..3 items inside 32-byte TcNode (non-program stores). */
    bool inline_small;
    uint32_t programs;  /* programs borrowing the offset representation */
    /* Cached base pointers for read-only-prefix overlays; placed at tail so
     * standalone Cache Line 0 (node..live..recycled) and Cache Line 2 (slot..buckets) stay intact. */
    const TcNode *base_node;
    const uint32_t *base_item;
    size_t base_items;
    bool base_simple; /* !base->extra_indexed && !base->digits, synced on overlay attach/reset */
    bool last_collect_preserved_prefix; /* last collection preserved prior prefix liveness and item offsets */
    bool last_collect_has_prefix;       /* last collection committed all survivors into an active prefix */
    const TcProductObserver *product_observer;
    const TcSlotKey *slot_keys;   /* borrowed during one private exploration */
    uint32_t slot_columns;
    uint64_t slot_probes;
    const uint64_t *reconsider;
    uint32_t reconsider_rules;
    uint64_t skipped_probes;
    TcSpellingWrites *question_spellings;
};

/* Programs and the full higher-order solver both index a single node array
 * and use item offsets. Neither reader may bind to an overlay or to packed rows. */
static inline bool tc_has_item_offsets(const TcTerms *terms) {
    return terms && !terms->base_nodes && !terms->inline_small;
}

/* Enable inline 0..3 expression items on an empty standalone store without
 * digits, programs or attached readers. Refusal leaves the table unchanged. */
bool tc_terms_enable_inline_small(TcTerms *);

/* A literal data head that would be read as a unary form needs
 * one more backslash. Prefixes already containing escapes round-trip. */
static inline bool tc_escape_form(const char *text, size_t length) {
    if (!length || (text[length - 1] != '@' && text[length - 1] != '*')) return false;
    for (size_t i = 0; i + 1 < length; ++i)
        if (text[i] != '\\') return false;
    return true;
}

static inline bool tc_escape_head(const TcTerms *terms, TcTerm head) {
    if (tc_kind(terms, head) != TC_SYMBOL) return false;
    size_t length = 0;
    const char *text = tc_bytes(terms, head, &length);
    return text && tc_escape_form(text, length);
}

/* Preserve the difference between an issued value and a symbol that
 * looks like its label, including symbols already carrying escapes. */
static inline bool tc_name_label(const char *text, size_t length) {
    size_t i = 0;
    while (i < length && text[i] == '\\') ++i;
    /* UTF-8 for the label prefix ν[. */
    if (length - i < 5 || (unsigned char)text[i] != 0xce || (unsigned char)text[i + 1] != 0xbd ||
        text[i + 2] != '[' || text[length - 1] != ']') return false;
    for (i += 3; i + 1 < length; ++i)
        if (text[i] < '0' || text[i] > '9') return false;
    return true;
}

static inline bool tc_flexible_patterns(const TcTerms *t) {
    return t->inverse_patterns || t->clause_patterns;
}

/* Text splices and scoped names share a summary bit. Without a
 * splice marker the bit can only denote rigid names. Overlays and
 * integer-tagged compiled terms keep the general decision. */
static inline bool tc_rigid_names(const TcTerms *terms) {
    return !terms->text_marker && !terms->base && !terms->integer_marks;
}

static inline bool tc_clause_sequence(const TcTerms *t, TcTerm head) {
    return head && (head == t->clauses_head || head == t->await_head || head == t->whenever_head);
}

static inline bool tc_clause_rest(const TcTerms *t, TcTerm last) {
    return t->rest_head && tc_length(t, last) == 2 && tc_item(t, last, 0) == t->rest_head;
}

TcTerm tc_splice_clauses(TcTerms *terms, const TcTerm *items, uint32_t count);

static inline bool tc_dynamic_terms(const TcTerms *t) {
    return t->await_head || t->whenever_head || t->scope_head || t->rewrite_head || t->rewrite_label || tc_flexible_patterns(t);
}

static inline TcNormEntry tc_norm_entry_at(const TcTerms *t, uint32_t i) {
    return i < TC_NORM_INLINE ? t->norm_inline[i] : t->norm_extra[i - TC_NORM_INLINE];
}

/* The term that stands for the half of a number. It is made if the table does not have it, and then no address in the
 * table changes: who only reads the terms can not tell. Zero without memory. */
__attribute__((cold)) TcTerm tc_half(const TcTerms *, uint32_t item);

/* The item at a place of the item table. Whoever takes a term apart that can be a number reads its items so. */
static inline TcTerm tc_read_item(const TcTerms *t, size_t at) {
    TcTerm item = t->item[at];
    return item < TC_HALF ? item : tc_half(t, item);
}

/* Allocate in the caller’s ledger. The caller chooses its lifetime. */
TcTerm tc_issue_name(TcTerms *terms, uint64_t *next);

/* Read-only base-prefix overlay helpers (implemented in tcalc_binder.c). */
const TcNode *tc_overlay_node(const TcTerms *, TcTerm id);
TcTerm tc_overlay_item(const TcTerms *, TcTerm id, uint32_t i);
const char *tc_overlay_bytes(const TcTerms *, TcTerm id, size_t *length);
bool tc_overlay_same_leaf(const TcTerms *, TcTerm id, uint8_t kind, uint32_t length, int64_t value, const char *bytes);
bool tc_overlay_has_items(const TcTerms *, TcTerm id, const TcTerm *items, uint32_t count);
TcTerm tc_overlay_find_leaf(const TcTerms *, uint32_t hash, uint8_t kind, uint32_t length, int64_t value, const char *bytes);
TcTerm tc_overlay_find_expr(const TcTerms *, const TcTerm *items, uint32_t count, TcTerm anchor);
TcTerm tc_overlay_find_expr_hashed(const TcTerms *, const TcTerm *items, uint32_t count, uint32_t hash);

/* Overlay-aware read helpers: for standalone tables base_nodes == 0, so
 * every lookup stays in t->node with one predicted-not-taken branch. */
static inline size_t tc_total_nodes(const TcTerms *t) {
    return t->base_nodes + t->nodes;
}

static inline __attribute__((always_inline)) const TcNode *tc_node_ro(const TcTerms *t, TcTerm id) {
    if (id < t->base_nodes) return tc_overlay_node(t, id);
    return t->node + (id - t->base_nodes);
}

static inline bool tc_is_number(const TcTerms *t, TcTerm term) {
    if (term < t->base_nodes && t->base_node)
        return (t->base_node[term].ground & TC_NODE_NUMBER) != 0;
    return (t->node[term - t->base_nodes].ground & TC_NODE_NUMBER) != 0;
}

/* The number that is a list of these two items. TC_HALF if they are none, and zero without memory. */
__attribute__((cold)) TcTerm tc_digit_on(TcTerms *, const TcTerm *items);
/* After a collection: the entries of numbers that are gone are free, and halves that are gone are made again when
 * somebody looks at them. */
void tc_digits_collected(TcTerms *);
/* The bytes that the digits of all numbers take, and those of one after the other: digits that several of them share
 * count once in each count. */
size_t tc_digits_size(const TcTerms *);
void tc_digits_begin_count(TcTerms *);
size_t tc_digits_of(const TcTerms *, TcTerm number);
void tc_digits_free(void *);
/* The node of a number that the table does not have, with this hash in the index. The table has room for the node and
 * its items if somebody only `looked_at` a term. Zero without memory. */
TcTerm tc_add_number(TcTerms *, TcTerm name, uint32_t half, uint32_t hash, bool looked_at);
/* One more place in the index for a term, by another hash. */
bool tc_index_term(TcTerms *, TcTerm, uint32_t hash);
/* Incremental collection logs: record weak-parent writes and popped recycled ids.
 * On cap overflow or allocation failure they fall back to full scans without failing. */
void tc_terms_note_dirty_anchor(TcTerms *, TcTerm anchor);
void tc_terms_note_reused(TcTerms *, TcTerm id);
/* Optional generic MAM compact bucket index selection and rehashing. */
bool tc_terms_default_compact_index(void);
TcTerms *tc_terms_new_compact(bool compact);
bool tc_compact_rehash(TcTerms *, size_t target_buckets);
/* Set binder epoch state for deterministic rollover testing. */
struct TcBinder;
void tc_binder_set_epoch_for_rollover(struct TcBinder *, uint32_t epoch);

/* The items as the digits of a number to the base of an odd word drawn at random,
 * of which the high half is taken. Shared by interning and incremental unindexing. */
static inline __attribute__((always_inline)) uint32_t tc_items_hash(const TcTerm *items, uint32_t count) {
    uint64_t h = count;
    for (uint32_t i = 0; i < count; ++i) h = (h + items[i]) * UINT64_C(0xbf58476d1ce4e5b9);
    return (uint32_t)(h >> 32);
}

/* A setting for tests. With TC_MOVE_TABLES=N every addition gives the
 * table another place, and its old memory is overwritten and freed. A new
 * term moves all the tables of the terms. An address that outlives a call
 * which can make a term is then wrong at its next use, and not only in the
 * rare call that outgrows the allocation. What may be held across such a
 * call is an identifier or a copy of the entry. A table of more than N
 * entries moves at every (entries / N + 1)-th addition, so that one
 * addition costs at most N entries of copying. No answer depends on the
 * setting. Returns the place of the table, which stays the same without
 * the setting or when there is no memory for another. */
static inline void *tc_moved(void *table, size_t entries, size_t capacity, size_t width) {
#ifdef TC_MOVE_TABLES
    void *(*const volatile fill)(void *, int, size_t) = memset; /* a call that is not dropped before free */
    size_t size = capacity * width;
    void *fresh = table && size && !(entries % (entries / TC_MOVE_TABLES + 1)) ? malloc(size) : NULL;
    if (!fresh) return table;
    memcpy(fresh, table, size);
    fill(table, 0xA5, size);
    free(table);
    return fresh;
#else
    (void)entries; (void)capacity; (void)width;
    return table;
#endif
}

static inline uint8_t tc_node_param_mask(const TcTerms *t, TcTerm id) {
    return id && id < tc_total_nodes(t) ? (tc_node_ro(t, id)->binding & TC_NODE_PARAM_MASK) : TC_NODE_PARAM_OTHER;
}

static inline TcTerm tc_largest_item(const TcTerm *items, uint32_t n) {
    TcTerm largest = 0;
    for (uint32_t i = 0; i < n; ++i) if (items[i] > largest) largest = items[i];
    return largest;
}

/* Equal tuples choose the same child. Its first parent can be indexed in
 * the child itself; further parents go through the regular content table.
 * A child that stands there itself has none now, but the content table can
 * have some: no expression is a part of itself, so it never matches. */
static inline TcTerm tc_parent_anchor(const TcTerms *t, const TcTerm *items, uint32_t n) {
    TcTerm largest = tc_largest_item(items, n);
    if (largest < t->base_nodes) return 0;
    return t->node[largest - t->base_nodes].kind == TC_EXPRESSION ? largest : 0;
}

/* The compiled dispatcher selects rules by authored ID. */
bool tc_program_add_ordered_rule(TcProgram *program, const TcRule *rule);

/* For programs read by tc_read_program_for_rule_comparison, the first
 * occurrence with the same sorts, direction, terms and ordered premises. */
uint32_t tc_program_rule_alpha_class(const TcProgram *program, size_t index);

/* A rule as the program keeps it: its terms are consecutive in the program's
 * term list, in the order take, read, tell (two per equation), make, and its
 * checks are consecutive in the program's check list. Exploration programs
 * number locals by first appearance for comparison up to renaming. */
typedef struct {
    uint32_t name;    /* offset of the name in the program's name bytes */
    uint32_t terms;   /* first term */
    uint32_t checks;  /* first check */
    uint32_t takes, reads, tells, check_count, makes, locals;
    uint32_t same;    /* first interchangeable firing, distinct for contextual rules */
    bool contextual;
    TcDirection direction;
    TcTerm sort, target_sort;
    bool open_sort;       /* the left side can leave a variable of the sort open */
    bool selects, assembles; /* native collection patterns and products */
    bool tell_choices;       /* equations can select collection members */
    uint32_t self;        /* one-based position of the acting atom, or zero */
    TcTerm argument_sorts;        /* closed path and required argument sorts before matching */
    uint32_t products;    /* display labels indexed by make position */
    uint32_t surrounding; /* number of outer binders retained from the occurrence */
} TcStoredRule;

/* What is known of one term: that it is its own normal form under the value
 * laws, and that nothing in it could be a collection or a binder. */
typedef struct {
    uint8_t normal;       /* the laws under which it is its own normal form */
    uint8_t syntax;       /* zero while it was not looked at */
} TcTermFact;

enum { TC_FACTS_PAGE = 256 };
typedef struct {
    uint32_t number;      /* it serves the terms from this multiple of its size */
    TcTermFact fact[TC_FACTS_PAGE];
} TcFactsPage;

/* The facts a program has found out so far (tcalc_term_facts.h). */
typedef struct {
    uint32_t *place; size_t places;  /* where the page of a number is, if it is in use */
    TcFactsPage *page; size_t pages, page_cap;
    uint64_t collection;  /* a collection of the table gives the numbers to other terms */
    size_t laws;          /* a value law added later can change an answer */
} TcTermFacts;

/* The contextual rules by their left sides (tcalc_context.c), so that a part
 * of a term is compared only with those that can fit it. It is made again when
 * declarations are added. LAW is the constructor that the cancellation of the
 * program takes away, for the views without this law as well. */
typedef struct {
    void *left; void (*free_left)(void *);
    bool *open; size_t rules;        /* whether the left side can meet a unit */
    size_t collections;
    TcTerm law, cancelled;           /* and the one at the time it was made */
    bool any[2], premised[2];
    const void *program;             /* the view of the question that asks last */
} TcRuleIndex;

/* Discriminate a small store against the fixed part of a program.
 * Only rigid constructor paths participate. A hash collision keeps
 * extra candidates. An unseen path or a flexible part imposes no test.
 * The plan still checks each candidate in its original order. */
enum { TC_HEAD_PATHS = 36, TC_HEAD_BUCKETS = 64 };
typedef struct {
    uint32_t path[TC_HEAD_PATHS];
    uint32_t paths, size, words;
    uint64_t *bits;
    size_t length;
    bool prepared;
} HeadPaths;

/* An exclusive reader may lend the same index to repeated explorations
 * of one fixed rule prefix and interpretation. Only the atoms change. */
TcOutcomes *tc_explore_indexed(TcProgram *, const TcInterpretation *, HeadPaths *);

struct TcProgram {
    TcTerms *terms;
    TcSpelling spellings;
    TcStoredRule *rule; size_t rules, rule_cap;
    uint32_t *term;     size_t terms_len, term_cap;   /* every rule's terms            */
    uint64_t *check;    size_t checks_len, check_cap; /* 4 words a check: kind, left, right, count */
    char *name;         size_t name_len, name_cap;    /* rule names, NUL-terminated    */
    uint32_t *atom;     size_t atoms, atom_cap;       /* the initial state            */
    uint32_t *halt;     size_t halts, halt_cap;       /* atoms a state ends at        */
    TcContextPort *port; size_t ports, port_cap;
    /* The declarations of one operation: a slot holds the last declaration with its hash + 1, a link the
     * one before it. There are as many links as slots, and always more than declarations. */
    uint32_t *port_slot, *port_link; size_t port_slots;
    uint32_t *constructor_slot, *constructor_link; size_t constructor_slots;
    TcCollectionLaw *collection; size_t collections;
    TcConstructor *constructor; size_t constructors, constructor_cap;
    TcNormCancel *norm_cancel; size_t norm_cancels;
    TcNormCarrier *norm_carrier; size_t norm_carriers;
    TcTerm *relation; size_t relations, relation_cap;
    TcCancellation cancellation;
    TcTerm object_signature;
    uint32_t declarations;
    TcTermFacts facts;                               /* found out by its questions    */
    bool contextual;
    bool equations;
    TcRuleIndex index;                               /* its rules by their left sides */
    struct FlatPlan *prepared; size_t prepared_count;      /* immutable rule-prefix plans  */
    uint32_t *plan;     size_t plan_len, plan_cap;    /* its rules' join plans (tcalc_plan.c),
                                                         made when first explored     */
};

/* A borrowed view of the declarations, separate from the term table they
 * are interpreted in. */
typedef struct {
    const TcStoredRule *rule; size_t rules;
    const TcTerm *term; size_t terms;
    const uint64_t *check; size_t checks;
    const char *name;
    const struct FlatPlan *prepared; size_t prepared_count;
    const uint32_t *plan; size_t plan_len;
    const uint32_t *plan_rules;  /* growing program only, offsets into plan */
    const TcTerm *halt; size_t halts;
    const TcContextPort *port; size_t ports;
    /* The declarations of one operation: a slot holds the last one with its hash + 1, a link the one before it. */
    const uint32_t *port_slot, *port_link; size_t port_slots;
    const uint32_t *constructor_slot, *constructor_link; size_t constructor_slots;
    const TcCollectionLaw *collection; size_t collections;
    const TcConstructor *constructor; size_t constructors;
    const TcNormCancel *norm_cancel; size_t norm_cancels;
    const TcNormCarrier *norm_carrier; size_t norm_carriers;
    TcCancellation cancellation;
    TcTerm object_signature; /* zero for a partial signature */
    uint32_t declarations;   /* the number of these ports, laws, constructors and literals, or zero */
    bool contextual;
    bool equations;
    bool stored_contexts;       /* contextual moves read a stored rewrite */
    bool binding_free;          /* closed under the initial terms and all rule products */
    const TcTerm *relation; size_t relations;
    TcTerm displayed; uint32_t spelling;  /* presentation of the selected occurrence */
    TcTerm proof_assumptions;  /* local premises of the current open proof */
    const struct TcJudgmentPremises *judgments; /* scoped calls, or the children selected for replay */
    bool rigid_free_collections; /* the caller supplies opaque collection constants */
    bool reading_witness; /* an intermediate term cannot extend the caller's free context */
    TcTerm question_input, question_output; /* free atoms available in this question */
    TcTerm proof_suggestions;  /* closed candidates available only during search */
    bool proof_alternatives;   /* retain the distinct proofs of a returned statement */
    bool proof_occurrences;    /* label each replayed edge with its typed instance */
    bool proof_selections;     /* describe explicit choices by their original member positions */
    TcTerm proof_constructors; /* also retain the ordered fields at these heads */
    size_t proof_rank;         /* zero leaves internal proof exploration unbounded */
    const struct TcReplayIndex *replay_index;
    const struct TcQuestionAtoms *atoms; /* the free atoms of one question, found once */
    size_t items_before;       /* in a replay: the items of the terms made before it */
    const TcTermFacts *facts;  /* what the program has found out about single terms */
    const TcRuleIndex *index;
} ProgramView;

typedef struct { uint64_t key; TcTerm value; } TcTermEntry;
typedef struct TcTermMemo {
    TcTermEntry *slots;
    size_t capacity, used;
} TcTermMemo;

typedef struct {
    uint32_t *word; size_t words, word_cap;          /* the pool being written                 */
    uint32_t *probe; size_t probes, probe_cap;       /* 2 words a probe written: its offset, its
                                                        search + 1 (0: none)                   */
    uint32_t *search; size_t searches, search_cap;   /* SEARCH words a search (below)          */
    uint32_t *path; size_t paths, path_cap;          /* the searches' paths, each sorted       */
    uint32_t *op; size_t ops, op_cap;                /* the plan being chosen: 4 words an op   */
    uint32_t *pending; size_t pendings, pending_cap; /* its probes: 4 words, term, head,
                                                        length, search + 1                     */
    uint32_t *chain; size_t chains, chain_cap;       /* the indexes chosen: 2 words, the first
                                                        of their searches in `member`, their
                                                        searches                               */
    uint32_t *member; size_t members, member_cap;    /* each index's searches, smallest first  */
} TcPlanner;

void tc_planner_free(TcPlanner *pl);

typedef struct TcReflection {
    TcPlanner planner;
    TcStoredRule *rule; size_t rules, rule_cap;
    uint32_t *term;     size_t terms_len, term_cap;   /* every rule's terms            */
    uint64_t *check;    size_t checks_len, check_cap; /* 4 words a check: kind, left, right, count */
    char *name;         size_t name_len, name_cap;    /* rule names, NUL-terminated    */
    uint32_t *plan; size_t plan_len, plan_cap;
    uint32_t *plan_rules; size_t planned, planned_cap;
    size_t fixed;
    bool needs_scan, full_plans;
    TcRuleIndex index;
    bool copied;
    TcTermMemo seen;
    TcTerm *pending;
    size_t count, capacity;
} TcReflection;
TcOutcomes *tc_probe_atom(TcProgram *reader, const TcInterpretation *how, TcTerm atom);
bool tc_dynamic_program(const TcProgram *program, const TcTerm *atoms, size_t count);
/* Fixed and received transforms elaborate the same occurrence queries. */
const char *tc_region_clause(TcTerms *terms, TcTerm clause, TcCheck *check);
void tc_reflection_free(TcReflection *run);
bool tc_align_patterns(TcTerms *terms, TcTerm *left, TcTerm *right);
bool tc_reflection_note(TcReflection *run, TcTerm atom);
bool tc_extend_plans(TcReflection *run, const TcProgram *program);
uint32_t tc_reflection_rule(const TcReflection *run, TcTerm atom);
TcDecision tc_reflection_prepare(TcReflection *run, TcTerms *terms, ProgramView *view, uint64_t *remaining);
TcDecision tc_reflection_question(TcReflection *run, TcTerms *terms, ProgramView *view,
                                  const TcTerm *atoms, size_t count, const TcInterpretation *how,
                                  uint64_t *remaining);

static inline size_t tc_head_place(TcTerm head, size_t slots) {
    return (size_t)(((uint64_t)head * 0x9e3779b97f4a7c15u) >> 32) & (slots - 1);
}
static inline uint32_t tc_last_port(const ProgramView *program, TcTerm head) {
    return program->port_slots ? program->port_slot[tc_head_place(head, program->port_slots)] : 0;
}
static inline uint32_t tc_last_constructor(const ProgramView *program, TcTerm head) {
    return program->constructor_slots ? program->constructor_slot[tc_head_place(head, program->constructor_slots)] : 0;
}

ProgramView tc_program_view(const TcProgram *program);
/* Every variable in the products occurs in a positive input. */
bool tc_products_from_inputs(const TcTerms *terms, const ProgramView *program,
                             const TcStoredRule *rule);
bool tc_program_declare_objects(TcProgram *program, TcTerm signature);

/* The states that a run meets are compared up to a renaming of the names that it
 * issues, when only the run knows these names and nothing can tell them apart:
 * nothing in the program (tc_private_issuance), and nothing in the atoms that the
 * run starts from (tc_private_atoms), be they the program's or those of a state
 * whose single step is asked for. Both stores share the comparison. The scratch
 * array holds one term per occurrence. Live atoms are unchanged. */
bool tc_private_issuance(TcProgram *program, const TcInterpretation *how);
bool tc_private_atoms(TcTerms *terms, const TcTerm *atoms, size_t count);
TcTerm tc_name_key(TcTerms *terms, TcTerm *scratch, uint32_t count);

/* A state: a bag of atoms (tcalc_store.c, the table of states). */
typedef struct {
    uint64_t hash;        /* its identity hash                                      */
    uint64_t sum;         /* the sum of its atoms of fixed terms' hashes, a copy
                             counted each time                                       */
    uint32_t atoms;       /* its atoms of fixed terms: a map (run, atom) -> copies  */
    uint32_t size;        /* its atoms, copies counted                              */
    uint32_t loose, looses;  /* its atoms with unknowns, canonical: in the loose pool */
    uint32_t spellings;      /* presentation only, outside the state key */
    uint32_t unknowns;    /* the unknowns they mention: 0 .. unknowns-1             */
    uint64_t issued;      /* the ledger is the initial segment [0, issued)           */
    TcTerm name_key;      /* comparison only, 0 retains concrete identities          */
    uint32_t parent;      /* the state it was made from, UINT32_MAX none            */
    uint32_t diff, diffs; /* its atoms of fixed terms changed from the parent's: the
                             diffs (atom, copies added) pairs from word diff of the
                             diff pool                                              */
} TcState;

/* A match at a state: a rule and the occurrences it selects for its take and
 * read patterns; whether it is admitted on its own, and then the state its
 * firing reaches on its own.  Each match is met once, as the interpretation
 * counts matches (TcMatches). */
typedef struct {
    uint32_t rule;
    uint32_t start;       /* its selection in the selection pool: takes, then reads */
    uint32_t successor;   /* state index, when alone */
    uint32_t firing;      /* its entry among the firings met (step one), or UINT32_MAX */
    TcTerm tell_view;     /* the chosen views of the equations, if any */
    bool alone;           /* admitted on its own: its checks hold at its own information */
} TcMember;

#endif
