/* rc_intern.h - an interning store for the values of sorts declared (rep SORT intern) or
 * (rep SORT bytes): hash-consed constructor nodes and byte strings.  Generic: a node is a
 * constructor id and its children, and nothing in this component depends on a particular module.
 *
 * Contract.
 *   - rc_intern_node(c, n, kids) returns the node of constructor c with exactly these children;
 *     rc_intern_bytes(b, n) the node of exactly these bytes.  A second call with equal arguments
 *     returns the same node, so two values of an interned sort are equal as module data exactly
 *     when they are the same pointer (the store invariant of RuleModuleInterning.lean: children are
 *     earlier nodes, equal contents are one node; theorem interning_eq_iff).
 *   - A child is a value of the module: an interned node (the pointer tagged RC_INTERN_TAG), an
 *     immediate, or a static nullary constructor.  It is never a term of the moving heap; rulec
 *     checks that every child sort of an interned sort is interned, immediate or nullary-only.
 *   - Nodes do not move.  rc_intern_collect frees the nodes not reachable from the module's live
 *     values (rc_walk_live: the roots at a safepoint, the old space after a full copy, the static
 *     constants) and from the store's own nullary nodes; it runs only where the host calls it (the
 *     module's safepoint hook, or between runs).
 *   - Memo tables (rc_memo.h) are cleared before a collection: they are caches, not roots.
 * Label: the invariant is proved (RuleModuleInterning.lean) for the model of this store; that this
 * C code is the model (lookup by contents, append on a miss) is trusted.
 */
#ifndef RC_INTERN_H
#define RC_INTERN_H

#include "../rule_runtime/rc_rt.h"

typedef struct RcINode {
    uint32_t hash;
    uint16_t ctor;      /* the constructor id, or RC_INTERN_BYTES */
    uint8_t mark;
    uint8_t nslots;     /* memo slots after the children (rc_ctor_slots[ctor]) */
    uint32_t n;         /* number of children, or of bytes */
    uint32_t meta;      /* bits 0..23: DAG height; bits 24..28: cached refl law bits;
                         * bit 29: diagonal pair-list; bit 30: used as child; bit 31: shared */
    T *kid[];           /* the children, then nslots memo slots; for a byte string, the bytes */
} RcINode;

#define RC_INODE_H_MASK    0x00FFFFFFu
#define RC_INODE_LAW_SHIFT 24u
#define RC_INODE_LAW_MASK  0x1F000000u
#define RC_INODE_LAW_BIT(i) (UINT32_C(1) << (RC_INODE_LAW_SHIFT + (uint32_t)(i)))
#define RC_INODE_DIAG      0x20000000u
#define RC_INODE_USED1     0x40000000u
#define RC_INODE_SHARED    0x80000000u

#define RC_INTERN_TAG 2u
#define RC_INTERN_BYTES 0xFFFFu
#define RC_INODE(x) ((RcINode *)RC_FOREIGN_PTR(x))
#define RC_IVAL(p) RC_FOREIGN((p), RC_INTERN_TAG)
#define RC_IS_INODE(x) (RC_IS_FOREIGN(x) && RC_FOREIGN_TAG(x) == RC_INTERN_TAG)
static inline bool rc_intern_memo_worthy(T *x, uint32_t min_h) {
    if (!RC_IS_INODE(x)) return false;
    uint32_t m = RC_INODE(x)->meta;
    return (m & RC_INODE_SHARED) != 0u && (m & RC_INODE_H_MASK) >= min_h;
}
static inline bool rc_intern_is_diag(T *x) {
    return RC_IS_INODE(x) && (RC_INODE(x)->meta & RC_INODE_DIAG) != 0u;
}
static inline bool rc_intern_law_has(T *x, unsigned bit) {
    return RC_IS_INODE(x) && (RC_INODE(x)->meta & RC_INODE_LAW_BIT(bit)) != 0u;
}
static inline void rc_intern_law_set(T *x, unsigned bit) {
    if (RC_IS_INODE(x)) RC_INODE(x)->meta |= RC_INODE_LAW_BIT(bit);
}
/* memo slots: a memoised judgment of one interned argument keeps its result in a slot of the
 * argument's node (rulec numbers the slots per sort: rc_ctor_slots); NULL is "not computed",
 * RC_SLOT_NONE a kept failure; the slots are cleared when the store collects */
extern const uint8_t rc_ctor_slots[];
#define RC_SLOT_NONE ((T *)(uintptr_t)8)
static inline T **rc_intern_slot(T *x, int i) { RcINode *p = RC_INODE(x); return &p->kid[p->n + (uint32_t)i]; }

T *rc_intern_node(uint16_t ctor, uint32_t n, T *const *kids);
T *rc_intern_node2(uint16_t ctor, T *k0, T *k1);
T *rc_intern_bytes(const uint8_t *b, size_t n);
static inline const uint8_t *rc_ibytes(T *x) { return (const uint8_t *)RC_INODE(x)->kid; }
static inline size_t rc_ibytes_len(T *x) { return RC_INODE(x)->n; }

/* views of a sort declared (rep SORT intern): the generated code reads and builds its values only
 * through these */
static inline uint16_t RC_TAG_intern(T *x) { return RC_INODE(x)->ctor; }
static inline T *RC_KID_intern(T *x, int i) { return RC_INODE(x)->kid[i]; }
extern T **rc_intern_nullary_tab;
extern size_t rc_intern_nnullary;
T *rc_intern_nullary(uint16_t ctor);   /* rc_intern_node(ctor, 0, NULL), kept per constructor */
static inline T *rc_intern_nullary_fast(uint16_t c) {
    return (c < rc_intern_nnullary && rc_intern_nullary_tab[c]) ? rc_intern_nullary_tab[c] : rc_intern_nullary(c);
}
#define RC_NUL_intern(c) rc_intern_nullary_fast((uint16_t)(c))
static inline T *RC_MK1_intern(uint16_t c, T *a) { T *k[1] = {a}; return rc_intern_node(c, 1, k); }
static inline T *RC_MK2_intern(uint16_t c, T *a, T *b) { return rc_intern_node2(c, a, b); }
static inline T *RC_MK3_intern(uint16_t c, T *a, T *b, T *d) { T *k[3] = {a, b, d}; return rc_intern_node(c, 3, k); }
static inline T *RC_MK4_intern(uint16_t c, T *a, T *b, T *d, T *e) { T *k[4] = {a, b, d, e}; return rc_intern_node(c, 4, k); }
static inline T *RC_MK5_intern(uint16_t c, T *a, T *b, T *d, T *e, T *f) { T *k[5] = {a, b, d, e, f}; return rc_intern_node(c, 5, k); }
static inline T *RC_MK6_intern(uint16_t c, T *a, T *b, T *d, T *e, T *f, T *g) { T *k[6] = {a, b, d, e, f, g}; return rc_intern_node(c, 6, k); }

/* the store's life: begin a run (a store is made if there is none); end a run (a store above
 * RC_INTERN_KEEP_BYTES is collected from the static constants and the host's held values, and freed if
 * still above and nothing is held); free it.  rc_intern_fresh(true) makes every run begin with a new
 * store. */
void rc_intern_begin(void);
void rc_intern_end(void);
void rc_intern_free(void);
void rc_intern_fresh(bool fresh);
bool rc_intern_active(void);
/* values a host keeps across runs (handles): a collection marks every value the hook reports (it
 * calls mark once per held value and returns how many it reported; with mark NULL it only counts);
 * the epoch changes whenever the store is freed, after which no value of an earlier epoch may be used */
extern size_t (*rc_intern_held_hook)(void (*mark)(T *v));
uint64_t rc_intern_epoch(void);
/* Generation bumped on every rc_intern_collect and rc_intern_free (starts at 1): allows hosts to
 * keep non-rooted epoch-stamped caches pointing into rc_intern with O(1) invalidation on GC. */
uint64_t rc_intern_collect_gen(void);
/* the module's safepoint: a collection when the store has grown by its live size (at least 64 MiB)
 * since the last one; the heap is copied first so that it holds exactly the live terms */
void rc_intern_safepoint(int nroots);
void rc_intern_collect(int nroots);
typedef struct { uint64_t nodes, bytes_live, collections, freed; } RcInternStats;
RcInternStats rc_intern_stats(void);
/* hooks of the components that keep caches keyed by nodes (rc_memo): called before a collection
 * and when the store is freed */
void rc_intern_on_collect(void (*fn)(void));

#endif
