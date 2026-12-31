#include "tcalc_binder.h"
#include "tcalc_cursor.h"
#include "tcalc_digits.h"
#include "tcalc_records.h"
#include "tcalc_term_memo.h"

#include <stdlib.h>
#include <string.h>

/* ---- Read-only-prefix overlay over a frozen base TcTerms ----------------
 * Workers attach a lightweight overlay to a frozen base table. Existing base
 * IDs (< base_nodes) resolve without copying or mutating base; newly interned
 * scratch terms receive IDs >= base_nodes in the overlay's private arrays. */

static inline __attribute__((always_inline)) const TcTerm *node_items_ro(
        const TcTerms *t, TcTerm id, const TcNode *n, TcTerm buf[3]) {
    if (n->head & TC_INLINE_FLAG) {
        buf[0] = tc_expression_label(n->value);
        buf[1] = n->start & ~TC_INLINE_HEAD_SYM;
        buf[2] = n->head & ~TC_INLINE_FLAG;
        return buf;
    }
    static const TcTerm empty_items[3] = {0};
    const TcTerms *owner = tc_owner(t, id);
    return owner->item ? owner->item + n->start : empty_items;
}

static inline __attribute__((always_inline)) TcTerm node_item_fast(
        const TcTerms *t, TcTerm id, const TcNode *n, uint32_t i) {
    if (n->head & TC_INLINE_FLAG) return tc_node_item_inline(n, i);
    return tc_owner(t, id)->item[n->start + i];
}

const TcNode *tc_overlay_node(const TcTerms *t, TcTerm id) {
    return ((const TcTerms *)t->base)->node + id;
}

TcTerm tc_overlay_item(const TcTerms *t, TcTerm id, uint32_t i) {
    const TcTerms *base = (const TcTerms *)t->base;
    const TcNode *n = base->node + id;
    if (n->head & TC_INLINE_FLAG) return tc_node_item_inline(n, i);
    return tc_read_item(base, (size_t)n->start + i);
}

const char *tc_overlay_bytes(const TcTerms *t, TcTerm id, size_t *length) {
    const TcTerms *base = (const TcTerms *)t->base;
    const TcNode *n = base->node + id;
    *length = n->length;
    return base->byte + n->start;
}

static inline __attribute__((always_inline)) bool base_same_leaf(const TcTerms *base, TcTerm id, uint8_t kind,
                                  uint32_t length, int64_t value, const char *bytes) {
    const TcNode *n = base->node + id;
    if (n->kind != kind || n->length != length || n->value != value) return false;
    return !n->length || memcmp(base->byte + n->start, bytes, n->length) == 0;
}

bool tc_overlay_same_leaf(const TcTerms *t, TcTerm id, uint8_t kind, uint32_t length,
                          int64_t value, const char *bytes) {
    return base_same_leaf((const TcTerms *)t->base, id, kind, length, value, bytes);
}

static inline __attribute__((always_inline)) bool base_has_items(const TcTerms *base, TcTerm id,
                                  const TcTerm *items, uint32_t count) {
    const TcNode *n = base->node + id;
    if (n->kind != TC_EXPRESSION || n->length != count) return false;
    if (!count) return true;
    if (tc_expression_label(n->value) != items[0]) return false;
    if (n->head & TC_INLINE_FLAG) {
        if (count >= 2 && (n->start & ~TC_INLINE_HEAD_SYM) != items[1]) return false;
        if (count == 3 && (n->head & ~TC_INLINE_FLAG) != items[2]) return false;
        return true;
    }
    const TcTerm *held = base->item + n->start;
    for (uint32_t i = 1; i < count; ++i) if (held[i] != items[i]) return false;
    return true;
}

bool tc_overlay_has_items(const TcTerms *t, TcTerm id, const TcTerm *items, uint32_t count) {
    return base_has_items((const TcTerms *)t->base, id, items, count);
}

TcTerm tc_overlay_find_leaf(const TcTerms *t, uint32_t hash, uint8_t kind, uint32_t length,
                            int64_t value, const char *bytes) {
    const TcTerms *base = (const TcTerms *)t->base;
    if (base->compact_index) {
        size_t mask = base->bucket_count - 1u;
        size_t bi = cetta_mam_b10_home(hash, base->bucket_count);
        uint16_t tag = cetta_mam_b10_filter_tag(hash);
        for (size_t step = 0; step < base->bucket_count; ++step, bi = (bi + 1u) & mask) {
            uint8_t cnt = 0;
            for (uint32_t m = cetta_mam_b10_match_at(base->buckets, bi, tag, &cnt); m; m &= m - 1u) {
                TcTerm id = base->buckets[bi].slot[cetta_mam_b10_ctz10(m)];
                if (id && id < t->base_nodes &&
                    base_same_leaf(base, id, kind, length, value, bytes))
                    return id;
            }
            if (!base->buckets[bi].pad[0]) break;
        }
        return 0;
    }
    size_t mask = base->slots - 1u;
    for (size_t at = hash & mask;; at = (at + 1u) & mask) {
        uint64_t entry = base->slot[at];
        if (!entry) return 0;
        if ((uint32_t)(entry >> 32) == hash) {
            TcTerm id = (TcTerm)entry;
            if (id && id < t->base_nodes &&
                base_same_leaf(base, id, kind, length, value, bytes))
                return id;
        }
    }
}

TcTerm tc_overlay_find_expr_hashed(const TcTerms *t, const TcTerm *items, uint32_t count, uint32_t h) {
    const TcTerms *base = (const TcTerms *)t->base;
    if (base->compact_index) {
        size_t mask = base->bucket_count - 1u;
        size_t bi = cetta_mam_b10_home(h, base->bucket_count);
        uint16_t tag = cetta_mam_b10_filter_tag(h);
        for (size_t step = 0; step < base->bucket_count; ++step, bi = (bi + 1u) & mask) {
            uint8_t cnt = 0;
            for (uint32_t m = cetta_mam_b10_match_at(base->buckets, bi, tag, &cnt); m; m &= m - 1u) {
                TcTerm id = base->buckets[bi].slot[cetta_mam_b10_ctz10(m)];
                if (id && id < t->base_nodes && base_has_items(base, id, items, count))
                    return id;
            }
            if (!base->buckets[bi].pad[0]) break;
        }
        return 0;
    }
    size_t mask = base->slots - 1u;
    for (size_t at = h & mask;; at = (at + 1u) & mask) {
        uint64_t entry = base->slot[at];
        if (!entry) return 0;
        if ((uint32_t)(entry >> 32) == h) {
            TcTerm id = (TcTerm)entry;
            if (id && id < t->base_nodes && base_has_items(base, id, items, count))
                return id;
        }
    }
}

TcTerm tc_overlay_find_expr(const TcTerms *t, const TcTerm *items, uint32_t count, TcTerm anchor) {
    const TcTerms *base = (const TcTerms *)t->base;
    if (anchor && anchor < t->base_nodes && base->node[anchor].kind == TC_EXPRESSION) {
        TcTerm raw = (TcTerm)base->node[anchor].value;
        /* A vacant anchor in a base table without extra or numeric index entries
         * has no expression indexed in base->slot/base->buckets (ParentIndex.vacant_miss). */
        if (!raw && !base->extra_indexed && !base->digits) return 0;
        TcTerm parent = raw & ~TC_PARENT_HAS_SLOT;
        if (parent && parent != anchor && parent < t->base_nodes && base_has_items(base, parent, items, count))
            return parent;
        /* ParentIndex.Siblings.Covers: a non-sentinel anchor with TC_PARENT_HAS_SLOT
         * clear (and no extra/digit keys) has no sibling indexed in base->slot/buckets.
         * A self-sentinel (parent == anchor) never justifies fast-miss even if bit 31 is clear. */
        if (parent != anchor && !(raw & TC_PARENT_HAS_SLOT) && !base->extra_indexed && !base->digits)
            return 0;
    }
    return tc_overlay_find_expr_hashed(t, items, count, tc_items_hash(items, count));
}

static void sync_overlay_base(TcTerms *t, const TcTerms *base) {
    t->base = base;
    t->base_node = base->node;
    t->base_item = base->item;
    t->base_nodes = base->nodes;
    t->base_items = base->items;
    t->base_simple = !base->extra_indexed && !base->digits;
    t->has_binding = base->has_binding;
    t->integer_marks = base->integer_marks;
    t->tracked_head = base->tracked_head;
    t->tracked_count = base->tracked_count;
    memcpy(t->tracked_keys, base->tracked_keys, sizeof t->tracked_keys);
    t->inline_small = base->inline_small;
}

TcTerms *tc_terms_new_overlay(const TcTerms *base) {
    if (!base || base->base_nodes || base->digits) return NULL;
    TcTerms *t = tc_terms_new_compact(base->compact_index);
    if (!t) return NULL;
    t->nodes = 0; /* overlay node[0] holds term ID base_nodes */
    sync_overlay_base(t, base);
    return t;
}

void tc_terms_overlay_reset(TcTerms *t) {
    if (!t || !t->base) return;
    const TcTerms *base = (const TcTerms *)t->base;
    enum {
        OVERLAY_NODE_CAP = 32768,
        OVERLAY_ITEM_CAP = 131072,
        OVERLAY_BYTE_CAP = 65536,
        OVERLAY_SLOT_CAP = 65536,
        OVERLAY_BUCKET_CAP = 8192
    };
    bool had_indexed = t->indexed > 0 || t->extra_keys_len > 0;
    bool had_spelling = t->nodes > 0;
    size_t prev_nodes = t->nodes;
    size_t prev_indexed = t->indexed;
    t->nodes = 0;
    t->live = 0;
    t->items = 0;
    t->bytes = 0;
    t->indexed = 0;
    t->bucket_overflows = 0;
    t->compact_deletes = 0;
    t->extra_keys_len = 0;
    t->extra_indexed = false;
    t->failed = false;
    t->recycled = t->recycled_min = t->recycled_max = 0;
    t->dirty_anchors = 0;
    t->dirty_anchor_overflow = false;
    t->reused_len = 0;
    t->reused_overflow = false;
    t->decided_len = 0;
    t->labels_len = 0;
    if (t->spelling && t->spelling_cap) {
        if (t->spelling_cap > 4096 && prev_nodes < 256) {
            TcSpelling *nsp = calloc(1024, sizeof *nsp);
            if (nsp) { free(t->spelling); t->spelling = nsp; t->spelling_cap = 1024; }
            else if (had_spelling) memset(t->spelling, 0, t->spelling_cap * sizeof *t->spelling);
        } else if (had_spelling) {
            memset(t->spelling, 0, t->spelling_cap * sizeof *t->spelling);
        }
    }
    if (t->node_cap > OVERLAY_NODE_CAP) {
        TcNode *p = realloc(t->node, OVERLAY_NODE_CAP * sizeof *p);
        if (p) { t->node = p; t->node_cap = OVERLAY_NODE_CAP; }
    }
    if (t->item_cap > OVERLAY_ITEM_CAP) {
        uint32_t *p = realloc(t->item, OVERLAY_ITEM_CAP * sizeof *p);
        if (p) { t->item = p; t->item_cap = OVERLAY_ITEM_CAP; }
    }
    if (t->byte_cap > OVERLAY_BYTE_CAP) {
        char *p = realloc(t->byte, OVERLAY_BYTE_CAP);
        if (p) { t->byte = p; t->byte_cap = OVERLAY_BYTE_CAP; }
    }
    if (t->compact_index) {
        if (t->bucket_count > OVERLAY_BUCKET_CAP ||
            (t->bucket_count > 1024 && prev_indexed < 512)) {
            CettaMamBucket10 *nb = calloc(CETTA_MAM_B10_INIT_BUCKETS, sizeof *nb);
            if (nb) { free(t->buckets); t->buckets = nb; t->bucket_count = CETTA_MAM_B10_INIT_BUCKETS; }
            else memset(t->buckets, 0, t->bucket_count * sizeof *t->buckets);
        } else if (had_indexed && t->buckets && t->bucket_count) {
            memset(t->buckets, 0, t->bucket_count * sizeof *t->buckets);
        }
    } else {
        if (t->slots > OVERLAY_SLOT_CAP ||
            (t->slots > 8192 && prev_indexed < 512)) {
            uint64_t *ns = calloc(1024, sizeof *ns);
            if (ns) { free(t->slot); t->slot = ns; t->slots = 1024; }
            else memset(t->slot, 0, t->slots * sizeof *t->slot);
        } else if (had_indexed && t->slot && t->slots) {
            memset(t->slot, 0, t->slots * sizeof *t->slot);
        }
    }
    sync_overlay_base(t, base);
    t->track_anchor_limit = 0;
    t->track_reused_limit = 0;
    t->last_collect_preserved_prefix = false;
    t->last_collect_has_prefix = false;
    ++t->collections;
    for (TcTermReader *r = t->readers; r; r = r->next) r->collected(r);
}

static inline uint32_t compact_primary_hash_items(const TcTerms *t, TcTerm id, const uint32_t *items) {
    const TcNode *node = tc_node_fast(t, id);
    if (node->kind != TC_EXPRESSION || tc_is_number(t, id)) return node->hash;
    if (!node->loose && !(node->binder_flags & TC_INFO_RANGE_HIGH)) return node->hash;
    if (node->head & TC_INLINE_FLAG) {
        TcTerm buf[3] = {tc_expression_label(node->value),
                         node->start & ~TC_INLINE_HEAD_SYM,
                         node->head & ~TC_INLINE_FLAG};
        return node->length ? tc_items_hash(buf, node->length) : 0;
    }
    return node->length ? tc_items_hash(items + node->start, node->length) : 0;
}

bool tc_terms_default_compact_index(void) {
    const char *env = getenv("CETTA_TCALC_INDEX");
    return env && (strcmp(env, "bucket10") == 0 || strcmp(env, "b10") == 0);
}

/* Allocate and populate a fresh compact bucket table of target_buckets (power of 2).
 * Preserves the previous table untouched on any allocation failure. Uses exact
 * side-key cardinality accounting so digit twins, custom hashes, and hash == 0
 * rehash without duplication or loss. */
bool tc_compact_rehash(TcTerms *t, size_t target_buckets) {
    if (!t || !t->compact_index || target_buckets < CETTA_MAM_B10_INIT_BUCKETS ||
        (target_buckets & (target_buckets - 1u)) != 0 ||
        target_buckets > SIZE_MAX / sizeof(CettaMamBucket10))
        return false;
    CettaMamBucket10 *nb = calloc(target_buckets, sizeof *nb);
    if (!nb) return false;
    TcTermMemo skip = {0};
    for (size_t k = 0; k < t->extra_keys_len; ++k) {
        TcTerm id = t->extra_keys[k].id;
        TcTerm prev = tc_memo_get(&skip, id);
        if (!tc_memo_put(&skip, id, prev + 1u)) {
            free(skip.slots);
            free(nb);
            return false;
        }
    }
    size_t new_overflows = 0, new_indexed = 0;
    for (size_t bi = 0; bi < t->bucket_count; ++bi) {
        const CettaMamBucket10 *b = t->buckets + bi;
        for (uint8_t s = 0; s < b->count; ++s) {
            TcTerm id = b->slot[s];
            if (skip.used) {
                TcTerm c = tc_memo_get(&skip, id);
                if (c) { tc_memo_replace(&skip, id, c - 1u); continue; }
            }
            if (!cetta_mam_b10_insert_raw(nb, target_buckets, &new_overflows,
                                          compact_primary_hash_items(t, id, t->item), id)) {
                free(skip.slots);
                free(nb);
                return false;
            }
            ++new_indexed;
        }
    }
    for (size_t k = 0; k < t->extra_keys_len; ++k) {
        TcExtraKey e = t->extra_keys[k];
        if (!cetta_mam_b10_insert_raw(nb, target_buckets, &new_overflows, e.hash, e.id)) {
            free(skip.slots);
            free(nb);
            return false;
        }
        ++new_indexed;
    }
    free(skip.slots);
    free(t->buckets);
    t->buckets = nb;
    t->bucket_count = target_buckets;
    t->bucket_overflows = new_overflows;
    t->compact_deletes = 0;
    t->indexed = new_indexed;
    return true;
}

enum { HAS_APPLICATION = 1, HAS_BUILDER = 2, RANGE_HIGH = 4, INFO_KNOWN = 8, HAS_LOCAL_NAME = 16 };
/* The low flags summarize a subtree. The high flags describe just
 * this constructor and never propagate to its parent. */
enum {
    EDIT_RIGID = 32, EDIT_INDEX = 64, EDIT_DYNAMIC = 96, EDIT_LAMBDA = 128,
    EDIT_MASK = EDIT_DYNAMIC | EDIT_LAMBDA
};
/* Direct-mapped binder tables are sized to keep working sets cache-resident:
 * long-lived base tables stay within L2/L3 across declarations, while
 * short-lived overlay workers stay compact so parallel waves fit in per-core L2. */
enum {
    BASE_EDIT_SLOTS = 16384, OVERLAY_EDIT_SLOTS = 4096,
    BASE_TABLE_SLOTS = 32768, OVERLAY_TABLE_SLOTS = 8192,
    SHORT_SPINE = 6, WIDE_SLOTS = 8192, WIDE_ARGS = 131072
};

/* Every loose index i sets bit i modulo 32. A collision can only
 * cause an unnecessary read. The loose range is still exact. */
typedef struct {
    uint64_t loose;
    unsigned flags;
    uint32_t slots;
} TermInfo;

typedef struct { TcTerm body; uint32_t parameter; TcTerm result; } EditEntry;
typedef struct { TcTerm label, value; } IndexTerm;
enum { INDEX_COUNT = 64 };
typedef struct { TcTerm body, args[SHORT_SPINE], result; uint32_t count, packed; } InstanceEntry;
typedef struct { TcTerm body, result; uint32_t start, count, packed; } WideEntry;

/* Lazy 256-entry (1 page for 16B entries) stripe-epoch guard for large direct-mapped
 * caches. Keeps every hot entry at its exact compact size (zero cache-line splits),
 * invalidates all tables in O(1) on collection without faulting unused OS pages,
 * and self-heals back to a single-branch fast path once an epoch warms a table. */
enum { STRIPE_SHIFT = 8, STRIPE_SIZE = 1u << STRIPE_SHIFT };
typedef struct {
    uint32_t *epochs;
    uint32_t count, clean;
    bool all_clean;
} StripeGuard;

static inline bool stripe_init(StripeGuard *g, size_t entries) {
    if (!entries || (entries & (STRIPE_SIZE - 1u)) != 0 ||
        (entries >> STRIPE_SHIFT) > UINT32_MAX)
        return false;
    uint32_t count = (uint32_t)(entries >> STRIPE_SHIFT);
    g->epochs = calloc(count, sizeof *g->epochs);
    if (!g->epochs) return false;
    g->count = count;
    g->clean = count;
    g->all_clean = true;
    return true;
}

static inline void stripe_free(StripeGuard *g) {
    free(g->epochs);
    *g = (StripeGuard){0};
}

static inline void stripe_invalidate(StripeGuard *g, bool rollover) {
    if (!g->epochs) return;
    if (rollover) memset(g->epochs, 0, g->count * sizeof *g->epochs);
    g->clean = 0;
    g->all_clean = false;
}

static inline bool stripe_live(const StripeGuard *g, size_t slot, uint32_t epoch) {
    return g->all_clean || g->epochs[slot >> STRIPE_SHIFT] == epoch;
}

static inline void stripe_prepare_write(StripeGuard *g, void *table, size_t elem_size,
                                        size_t slot, uint32_t epoch) {
    if (g->all_clean) return;
    uint32_t s = (uint32_t)(slot >> STRIPE_SHIFT);
    if (g->epochs[s] == epoch) return;
    memset((char *)table + ((size_t)s << STRIPE_SHIFT) * elem_size, 0, STRIPE_SIZE * elem_size);
    g->epochs[s] = epoch;
    if (++g->clean == g->count) g->all_clean = true;
}

static bool alloc_guarded_table(void **table, StripeGuard *g, size_t entries, size_t elem_size) {
    void *mem = calloc(entries, elem_size);
    if (!mem) return false;
    if (!stripe_init(g, entries)) { free(mem); return false; }
    *table = mem;
    return true;
}

typedef struct {
    WideEntry entries[WIDE_SLOTS];
    StripeGuard guard;
    uint32_t used, wide_epoch;
    TcTerm arguments[WIDE_ARGS];
} WideCache;

typedef struct {
    TcTerm term;
    uint32_t next;
    TermInfo summary;
} InfoFrame;

typedef struct {
    TcTerm term;
    uint32_t depth, next;
    size_t output;
    bool changed, binds;
} EditFrame;

/* On a rigid record of up to three fields, at most two parts wait.
 * Wide records, variable heads and deeper stacks use the general
 * traversal with the same depth-indexed memo. No frame holds a pointer
 * into the term store across a possible insertion. */
typedef struct { TcTerm source, left, middle; uint32_t cutoff; } NarrowFrame;
enum { NARROW_DEPTH = 128 };

enum { LOCAL_EDIT_ROWS = 4096 };
typedef struct {
    uint64_t key;
    uint32_t walk;
    TcTerm result;
} EditRow;

typedef struct {
    uint32_t walk;
    EditRow *rows;
    TcStampedMemo overflow;
    NarrowFrame *stack;
    EditFrame *frames;
    size_t frame_capacity;
    TcTerm *arguments;
    size_t arg_capacity;
} EditWork;

typedef struct {
    TcTerm term;
    unsigned wanted;
    uint32_t next, count;
    size_t output;
    bool changed, applying;
} ProductFrame;

typedef struct {
    ProductFrame *frames;
    size_t frame_capacity;
    TcTerm *arguments;
    size_t arg_capacity;
    TcStampedMemo done;
} ProductWork;

typedef struct { TcTerm tag, call, head; uint32_t arity; } SpineEntry;

typedef struct { TcTerm source, depth, amount, result; } LiftEntry;
typedef struct { TcTerm source, depth, argument, result; } CachedOpening;

typedef struct { TcTerm label, x, y, result; } EditedTuple;

/* Each plan is a postorder walk over the open part of a source term.
 * A slot is read at its own binder depth. Nonzero child numbers name
 * earlier instructions. Other children are independent of this walk. */
enum { PLAN_SLOTS = 131072, PLAN_WORDS = 1048576, PLAN_LIMIT = 256 };
typedef struct {
    TcTerm label, result;
    union {
        struct { TcTerm x, y; };
        struct { uint32_t slot, depth; };
    };
    uint16_t left, right;
    uint32_t length;
} PlanWord;

typedef struct {
    TcTerm source;
    uint32_t start;
    uint16_t count, attempts_left;
} Plan;

typedef struct {
    TcTerm source;
    uint32_t depth;
    uint32_t walk;
    uint16_t output;
} PlanKey;

typedef struct {
    TcTerm term;
    uint32_t depth;
    uint16_t left;
    uint8_t next, binds;
} PlanFrame;

typedef struct {
    uint32_t used, seen_walk, plan_epoch;
    StripeGuard guard;
    Plan table[PLAN_SLOTS];
    PlanWord *word;
    size_t capacity;
    PlanFrame frame[PLAN_LIMIT];
    PlanKey seen[256];
} PlanStore;

struct TcBinder {
    TcTerms *terms;
    InfoFrame *info_frames;
    size_t info_capacity;
    EditWork substitution, shift;
    ProductWork products;
    EditEntry *substitutions, *shifts;
    InstanceEntry *instances;
    SpineEntry *spines;
    LiftEntry *lifts, *origins;
    CachedOpening *openings;
    EditedTuple *tuples;
    StripeGuard substitutions_guard, shifts_guard, instances_guard, spines_guard;
    StripeGuard lifts_guard, origins_guard, openings_guard, tuples_guard;
    PlanStore *plans;
    unsigned plan_requests, tuple_requests;
    WideCache *wide;
    uint64_t collection, base_collection;
    size_t base_nodes;
    uint32_t epoch, edit_mask, table_mask;
    bool has_origins;
    TcTerm origin_min, origin_max;
    uint32_t origin_max_amount;
    uint64_t origin_bloom[256];
    IndexTerm indices[INDEX_COUNT];
};

static inline TcBinder local_binder(TcTerms *terms) {
    bool overlay = terms && terms->base != NULL;
    return (TcBinder){
        .terms = terms,
        .collection = terms ? terms->collections : 0,
        .base_nodes = terms ? terms->base_nodes : 0,
        .base_collection = overlay ? ((const TcTerms *)terms->base)->collections : 0,
        .epoch = 1,
        .edit_mask = (overlay ? OVERLAY_EDIT_SLOTS : BASE_EDIT_SLOTS) - 1u,
        .table_mask = (overlay ? OVERLAY_TABLE_SLOTS : BASE_TABLE_SLOTS) - 1u,
        .origin_min = UINT32_MAX,
    };
}

/* A result of an edit is a function of the terms alone, so what one user
 * learned holds for the next one. The table of terms keeps one released
 * binder with its caches, and a collection empties them as always. */
TcBinder *tc_binder_new(TcTerms *terms) {
    TcBinder *binder = terms->idle_binder;
    if (binder) {
        terms->idle_binder = NULL;
        return binder;
    }
    binder = calloc(1, sizeof *binder);
    if (binder) *binder = local_binder(terms);
    return binder;
}

static void release_work(TcBinder *binder) {
    free(binder->substitutions);
    free(binder->shifts);
    free(binder->instances);
    free(binder->spines);
    free(binder->lifts);
    free(binder->origins);
    free(binder->openings);
    free(binder->tuples);
    stripe_free(&binder->substitutions_guard);
    stripe_free(&binder->shifts_guard);
    stripe_free(&binder->instances_guard);
    stripe_free(&binder->spines_guard);
    stripe_free(&binder->lifts_guard);
    stripe_free(&binder->origins_guard);
    stripe_free(&binder->openings_guard);
    stripe_free(&binder->tuples_guard);
    if (binder->plans) {
        stripe_free(&binder->plans->guard);
        free(binder->plans->word);
    }
    free(binder->plans);
    if (binder->wide) stripe_free(&binder->wide->guard);
    free(binder->wide);
    free(binder->info_frames);
    free(binder->substitution.stack);
    free(binder->shift.stack);
    free(binder->substitution.rows);
    free(binder->shift.rows);
    tc_stamped_memo_free(&binder->substitution.overflow);
    tc_stamped_memo_free(&binder->shift.overflow);
    free(binder->substitution.frames);
    free(binder->substitution.arguments);
    free(binder->shift.frames);
    free(binder->shift.arguments);
    free(binder->products.frames);
    free(binder->products.arguments);
    tc_stamped_memo_free(&binder->products.done);
}

static void discard(void *binder) {
    if (!binder) return;
    release_work(binder);
    free(binder);
}

void tc_binder_free(TcBinder *binder) {
    if (!binder) return;
    TcTerms *terms = binder->terms;
    if (terms->idle_binder) {
        discard(binder);
        return;
    }
    terms->idle_binder = binder;
    terms->free_binder = discard;
}

void tc_terms_reset_binder(TcTerms *terms) {
    if (!terms || !terms->idle_binder) return;
    discard(terms->idle_binder);
    terms->idle_binder = NULL;
}

static void invalidate_binder_guards(TcBinder *binder, bool rollover) {
    stripe_invalidate(&binder->substitutions_guard, rollover);
    stripe_invalidate(&binder->shifts_guard, rollover);
    stripe_invalidate(&binder->instances_guard, rollover);
    stripe_invalidate(&binder->spines_guard, rollover);
    stripe_invalidate(&binder->lifts_guard, rollover);
    stripe_invalidate(&binder->origins_guard, rollover);
    stripe_invalidate(&binder->openings_guard, rollover);
    stripe_invalidate(&binder->tuples_guard, rollover);
}

static inline void bump_plan_epoch(PlanStore *store) {
    store->used = 0;
    bool rolled = ++store->plan_epoch == 0;
    if (rolled) store->plan_epoch = 1;
    stripe_invalidate(&store->guard, rolled);
}

static inline void bump_wide_epoch(WideCache *cache) {
    cache->used = 0;
    bool rolled = ++cache->wide_epoch == 0;
    if (rolled) cache->wide_epoch = 1;
    stripe_invalidate(&cache->guard, rolled);
}

static inline void reset_scratch_memo_on_collect(TcStampedMemo *memo) {
    if (memo->capacity > 4096) tc_stamped_memo_free(memo);
    else tc_stamped_memo_clear(memo);
}

void tc_binder_forget_recycled(TcBinder *binder) {
    if (!binder) return;
    memset(binder->indices, 0, sizeof binder->indices);
    bool rolled = ++binder->epoch == 0;
    if (rolled) binder->epoch = 1;
    invalidate_binder_guards(binder, rolled);
    if (binder->has_origins) {
        memset(binder->origin_bloom, 0, sizeof binder->origin_bloom);
        binder->has_origins = false;
        binder->origin_min = UINT32_MAX;
        binder->origin_max = 0;
        binder->origin_max_amount = 0;
    }
    if (binder->plans) bump_plan_epoch(binder->plans);
    if (binder->wide) bump_wide_epoch(binder->wide);
    reset_scratch_memo_on_collect(&binder->substitution.overflow);
    reset_scratch_memo_on_collect(&binder->shift.overflow);
    reset_scratch_memo_on_collect(&binder->products.done);
    binder->collection = binder->terms->collections;
    binder->base_nodes = binder->terms->base_nodes;
    const TcTerms *base = binder->terms->base;
    binder->base_collection = base ? base->collections : 0;
}

void tc_binder_set_epoch_for_rollover(TcBinder *binder, uint32_t epoch) {
    if (!binder || !epoch) return;
    binder->epoch = epoch;
    invalidate_binder_guards(binder, false);
    if (binder->has_origins) {
        memset(binder->origin_bloom, 0, sizeof binder->origin_bloom);
        binder->has_origins = false;
        binder->origin_min = UINT32_MAX;
        binder->origin_max = 0;
        binder->origin_max_amount = 0;
    }
    if (binder->plans) {
        binder->plans->plan_epoch = epoch;
        stripe_invalidate(&binder->plans->guard, false);
    }
    if (binder->wide) {
        binder->wide->wide_epoch = epoch;
        stripe_invalidate(&binder->wide->guard, false);
    }
}

static inline void ensure_binder_epoch(TcBinder *binder) {
    if (binder->collection != binder->terms->collections || !binder->epoch)
        tc_binder_forget_recycled(binder);
}

/* An application has the form (tag function argument). Retain a
 * bounded set of recently observed heads. The spine depends on the
 * syntax alone, including the caller's choice of application tag. */
TcTerm tc_binder_spine(TcBinder *binder, TcTerm tag, TcTerm call, uint32_t *argc) {
    TcTerms *terms = binder->terms;
    if (!call || call >= tc_total_nodes(terms)) { *argc = 0; return call; }
    const TcNode *n0 = tc_node_fast(terms, call);
    if (n0->kind != TC_EXPRESSION || !n0->length || tc_expression_label(n0->value) != tag) {
        *argc = 0;
        return call;
    }
    TcTerm f1 = n0->length < 2 ? 0 : ((n0->head & TC_INLINE_FLAG)
        ? (n0->start & ~TC_INLINE_HEAD_SYM)
        : tc_read_item(tc_owner(terms, call), (size_t)n0->start + 1));
    if (!f1 || f1 >= tc_total_nodes(terms)) { *argc = 1; return f1; }
    const TcNode *n1 = tc_node_fast(terms, f1);
    if (n1->kind != TC_EXPRESSION || !n1->length || tc_expression_label(n1->value) != tag) {
        *argc = 1;
        return f1;
    }
    ensure_binder_epoch(binder);
    if (!binder->spines)
        alloc_guarded_table((void **)&binder->spines, &binder->spines_guard,
                            (size_t)binder->edit_mask + 1u, sizeof *binder->spines);
    SpineEntry *cache = binder->spines;
    uint32_t idx = call & binder->edit_mask;
    SpineEntry *slot = cache ? cache + idx : NULL;
    if (slot && stripe_live(&binder->spines_guard, idx, binder->epoch) &&
        slot->tag == tag && slot->call == call) {
        *argc = slot->arity;
        return slot->head;
    }
    TcTerm root = call;
    call = f1;
    uint32_t n = 1;
    while (call && call < tc_total_nodes(terms)) {
        const TcNode *node = tc_node_fast(terms, call);
        if (node->kind != TC_EXPRESSION || !node->length || tc_expression_label(node->value) != tag) break;
        ++n;
        call = node->length < 2 ? 0 : ((node->head & TC_INLINE_FLAG)
            ? (node->start & ~TC_INLINE_HEAD_SYM)
            : tc_read_item(tc_owner(terms, call), (size_t)node->start + 1));
    }
    if (slot) {
        stripe_prepare_write(&binder->spines_guard, cache, sizeof *cache, idx, binder->epoch);
        *slot = (SpineEntry){tag, root, call, n};
    }
    *argc = n;
    return call;
}

TcBinderTag tc_binder_tag(const TcTerms *terms, TcTerm value) {
    const TcNode *node = tc_node_fast(terms, value);
    if (node->kind != TC_EXPRESSION || !node->length || tc_node_head_sym(node)) return TC_SYNTAX;
    const TcNode *head = tc_node_fast(terms, tc_expression_label(node->value));
    if (head->kind != TC_BINDING && (head->kind != TC_INTEGER || !terms->integer_marks)) return TC_SYNTAX;
    int64_t tag = head->value;
    int64_t last = head->kind == TC_BINDING ? TC_BINDER_DROP : TC_BINDER_BUILD_FRESH;
    return tag <= TC_BINDER_LAMBDA && tag >= last ? (TcBinderTag)tag : TC_SYNTAX;
}

static TcTerm form_with_head(TcTerms *terms, TcTerm head, const TcTerm *args, uint32_t count) {
    if (count == UINT32_MAX) return 0;
    TcTerm small[16];
    TcTerm *items = count < 16 ? small : malloc(((size_t)count + 1) * sizeof *items);
    if (!items) return 0;
    items[0] = head;
    if (count) memcpy(items + 1, args, (size_t)count * sizeof *items);
    TcTerm result = items[0] ? tc_expression(terms, items, count + 1) : 0;
    if (items != small) free(items);
    return result;
}

TcTerm tc_binder_term(TcTerms *terms, TcBinderTag tag, const TcTerm *args, uint32_t count) {
    TcTerm mark = terms->integer_marks && !tc_inverse_tag(tag)
        ? tc_integer(terms, tag) : tc_binding(terms, tag);
    return form_with_head(terms, mark, args, count);
}

TcTerm tc_binding_form(TcTerms *terms, TcBinderTag tag, const TcTerm *args, uint32_t count) {
    return form_with_head(terms, tc_binding(terms, tag), args, count);
}
static void *grow_work(void *old, size_t *capacity, size_t need, size_t width) {
    if (need <= *capacity) return tc_moved(old, need, *capacity, width);
    size_t n = *capacity ? *capacity : 32;
    while (n < need && n <= SIZE_MAX / 2) n *= 2;
    if (n < need || n > SIZE_MAX / width) return NULL;
    void *items = tc_memory(old, n, width);
    if (items) *capacity = n;
    return items;
}

/* An open expression with an edit summary uses its scratch word
 * for support. Without both the bound and the edit shape, every
 * argument remains a possible dependency. */
static inline bool has_slot_summary(const TcNode *node) {
    return (node->binder_flags & INFO_KNOWN) && (node->binder_flags & EDIT_MASK);
}

static inline uint32_t loose_slots(const TcNode *node) {
    return has_slot_summary(node) ? node->hash : UINT32_MAX;
}

static TermInfo saved_info(const TcNode *node) {
    uint64_t upper = node->binder_flags & RANGE_HIGH ? UINT64_C(1) << 32 : 0;
    uint64_t loose = upper | node->loose;
    uint32_t slots = loose ? loose_slots(node) : 0;
    return (TermInfo){loose, node->binder_flags & (HAS_APPLICATION | HAS_BUILDER | HAS_LOCAL_NAME), slots};
}

static unsigned edit_shape(const TcTerms *terms, TcTerm term, const TcNode *node, TcBinderTag tag) {
    (void)term;
    if (tag == TC_BINDER_INDEX) return EDIT_INDEX;
    if (tag == TC_BINDER_LAMBDA) return EDIT_LAMBDA;
    if (tag == TC_SYNTAX && !tc_node_head_sym(node) && node->kind == TC_EXPRESSION &&
        node->length && tc_node_fast(terms, tc_expression_label(node->value))->kind == TC_EXPRESSION)
        return EDIT_DYNAMIC;
    return EDIT_RIGID;
}

static void save_info(TcTerms *terms, TcTerm term, TermInfo info, TcBinderTag tag) {
    if (term < terms->base_nodes) return;
    TcNode *node = terms->node + (term - terms->base_nodes);
    if (info.loose <= (UINT64_C(1) << 32)) {
        if (info.loose) node->hash = info.slots;
        node->loose = (uint32_t)info.loose;
        node->binder_flags = (uint8_t)(INFO_KNOWN | info.flags | edit_shape(terms, term, node, tag) |
                                       (info.loose >> 32 ? RANGE_HIGH : 0));
    }
}

/* Postorder fold on the stored DAG. The import may contain arbitrarily deep
 * expressions even when the checker is only inspecting an outer constructor. */
static TcDecision compute_info(TcBinder *binder, TcTerm term, TermInfo *out) {
    TcTerms *t = binder->terms;
    size_t depth = 0;
    TermInfo answer = {0};
    for (;;) {
        if (term) {
            const TcNode *node = tc_node_fast(t, term);
            if (node->binder_flags & INFO_KNOWN) answer = saved_info(node);
            else {
                TcBinderTag tag = tc_binder_tag(t, term);
                answer = (TermInfo){0};
                if (tag == TC_BINDER_INDEX) {
                    if (node->length != 2) return TC_DECIDED_DECLINED;
                    const TcNode *digit = tc_node_fast(t, node_item_fast(t, term, node, 1));
                    if (digit->kind != TC_INTEGER || (uint64_t)digit->value > UINT32_MAX) return TC_DECIDED_DECLINED;
                    uint64_t index = (uint64_t)digit->value;
                    answer.loose = index + 1;
                    answer.slots = UINT32_C(1) << (index & 31);
                } else if (node->kind == TC_EXPRESSION) {
                    if (tag == TC_BINDER_APPLY) answer.flags = HAS_APPLICATION;
                    if (tag == TC_BINDER_NAME || tag == TC_BINDER_TEXT) answer.flags = HAS_LOCAL_NAME;
                    if (tag == TC_BINDER_BUILD_APPLY || tag == TC_BINDER_BUILD_FRESH)
                        answer.flags = HAS_BUILDER;
                    TcTerm ibuf[3];
                    const TcTerm *items = node_items_ro(t, term, node, ibuf);
                    uint32_t first = tag != TC_SYNTAX || tc_node_head_sym(node) ||
                        (node->length && tc_node_fast(t, items[0])->kind != TC_EXPRESSION)
                        ? 1u : 0u;
                    if (node->length > first) {
                        InfoFrame *more = grow_work(binder->info_frames, &binder->info_capacity,
                                                   depth + 1, sizeof *more);
                        if (!more) { t->failed = true; return TC_DECIDED_NO_MEMORY; }
                        binder->info_frames = more;
                        more[depth++] = (InfoFrame){term, first, answer};
                        term = items[first];
                        continue;
                    }
                }
                save_info(t, term, answer, tag);
            }
        }
        if (!depth) { *out = answer; return TC_DECIDED_ADMITTED; }
        InfoFrame *f = binder->info_frames + depth - 1;
        const TcNode *node = tc_node_fast(t, f->term);
        if (answer.loose > f->summary.loose) f->summary.loose = answer.loose;
        f->summary.flags |= answer.flags;
        f->summary.slots |= answer.slots;
        if (++f->next < node->length) {
            term = node_item_fast(t, f->term, node, f->next);
        } else {
            answer = f->summary;
            TcBinderTag tag = tc_binder_tag(t, f->term);
            if (tag == TC_BINDER_LAMBDA && answer.loose) {
                --answer.loose;
                /* The low bit may describe index 32 or a higher multiple.
                 * Keep that possibility only while the range permits it. */
                answer.slots = (answer.slots >> 1) | (answer.loose >= 32 ? answer.slots << 31 : 0);
            }
            save_info(t, f->term, answer, tag);
            --depth;
            term = 0;
        }
    }
}

static inline bool information(TcBinder *binder, TcTerm term, TermInfo *out) {
    const TcNode *node = tc_node_fast(binder->terms, term);
    if (!(node->binder_flags & INFO_KNOWN))
        return compute_info(binder, term, out) == TC_DECIDED_ADMITTED;
    *out = saved_info(node);
    return true;
}

/* Keep the temporary summary workspace off the common query path. */
static __attribute__((noinline)) TcDecision closed_unknown(TcTerms *terms, TcTerm term, unsigned excluded, unsigned *flags) {
    TcBinder binder = local_binder(terms);
    TermInfo info;
    TcDecision status = compute_info(&binder, term, &info);
    free(binder.info_frames);
    if (status != TC_DECIDED_ADMITTED) return status;
    *flags = info.flags;
    return info.loose || (info.flags & excluded) ?
        TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED;
}

static TcDecision closed_frame(TcTerms *terms, TcTerm term, unsigned excluded, unsigned *flags) {
    if (!term || term >= tc_total_nodes(terms)) return TC_DECIDED_DECLINED;
    const TcNode *node = tc_node_fast(terms, term);
    if (!(node->binder_flags & INFO_KNOWN)) return closed_unknown(terms, term, excluded, flags);
    *flags = node->binder_flags;
    return node->loose || (node->binder_flags & (RANGE_HIGH | excluded)) ?
        TC_DECIDED_DECLINED : TC_DECIDED_ADMITTED;
}

/* A dependent sort may bind indices of its own. Only loose indices
 * and references to a private opening prevent its use at the root. */
TcDecision tc_locally_closed(TcTerms *terms, TcTerm term) {
    unsigned flags;
    if (!tc_ground(terms, term)) return TC_DECIDED_DECLINED;
    return closed_frame(terms, term, HAS_LOCAL_NAME | HAS_BUILDER, &flags);
}

bool tc_indices_within(TcTerms *terms, TcTerm term, uint64_t binders) {
    TcBinder binder = local_binder(terms);
    TermInfo info;
    bool known = information(&binder, term, &info);
    free(binder.info_frames);
    return known && info.loose <= binders;
}

bool tc_loose_indices(const TcTerms *terms, TcTerm term, uint32_t *range, uint32_t *slots) {
    if (!term || term >= tc_total_nodes(terms) || !tc_node_fast(terms, term)->ground) return false;
    const TcNode *node = tc_node_fast(terms, term);
    if (!(node->binder_flags & INFO_KNOWN) || (node->binder_flags & (RANGE_HIGH | HAS_BUILDER))) return false;
    *range = node->loose;
    *slots = saved_info(node).slots;
    return true;
}

typedef struct {
    TcBinderReadArgument read;
    const void *view;
    bool lower_outer;
} ArgumentProjection;

typedef struct {
    const TcBinderImage *row;
    uint32_t verified;
    bool reverse;
} ScopeImages;

typedef struct {
    TcBinder *binder;
    TcTerm replacement;
    uint32_t amount;
    union { ScopeImages *image; const ArgumentProjection *row; };
    const TcTerm *arguments;
    uint32_t images;
    bool scoped, missing, projected;
} BinderEdit;

static TcTerm edit_term(BinderEdit *edit, TcTerm term, uint32_t depth);

/* Substitution can itself shift an argument under many binders. Keep
 * the two operations separate even when an amount and a term id agree.
 * A miss or allocation failure always leaves the traversal available. */
static inline uint32_t edit_hash(TcBinder *binder, TcTerm body, uint32_t parameter) {
    ensure_binder_epoch(binder);
    uint32_t hash = body * 0x9e3779b9u ^ parameter * 0x85ebca6bu;
    return hash ^ (hash >> 16);
}

static inline uint32_t edit_index(TcBinder *binder, TcTerm body, uint32_t parameter) {
    return edit_hash(binder, body, parameter) & binder->edit_mask;
}

static EditEntry *edit_slot(TcBinder *binder, EditEntry **table, StripeGuard *guard,
                            TcTerm body, uint32_t parameter) {
    /* A short telescope can open just one field before it is discarded.
     * Delay the large direct-mapped table until this binder sees reuse. */
    if (!*table && !binder->tuples && binder->tuple_requests < 16) return NULL;
    uint32_t slot = edit_index(binder, body, parameter);
    if (!*table) alloc_guarded_table((void **)table, guard, (size_t)binder->edit_mask + 1u, sizeof **table);
    return *table ? *table + slot : NULL;
}

static inline __attribute__((always_inline)) bool node_is_closed(const TcTerms *t, TcTerm x) {
    const TcNode *n = tc_node_fast(t, x);
    return (n->binder_flags & (INFO_KNOWN | RANGE_HIGH)) == INFO_KNOWN && !n->loose;
}

TcTerm tc_binder_shift(TcBinder *binder, TcTerm value, uint32_t amount) {
    if (!amount || !value) return value;
    if (node_is_closed(binder->terms, value)) return value;
    TermInfo info;
    if (!information(binder, value, &info)) return 0;
    if (!info.loose) return value;
    EditEntry *cached = edit_slot(binder, &binder->shifts, &binder->shifts_guard, value, amount);
    if (cached && stripe_live(&binder->shifts_guard, (size_t)(cached - binder->shifts), binder->epoch) &&
        cached->body == value && cached->parameter == amount)
        return cached->result;
    BinderEdit edit = {.binder = binder, .amount = amount};
    TcTerm result = edit_term(&edit, value, 0);
    if (result && cached) {
        stripe_prepare_write(&binder->shifts_guard, binder->shifts, sizeof *binder->shifts,
                             (size_t)(cached - binder->shifts), binder->epoch);
        *cached = (EditEntry){value, amount, result};
    }
    return result;
}

static TcTerm index_term(TcTerms *terms, TcTerm head, uint64_t index) {
    if (index > UINT32_MAX) return 0;
    TcTerm n = tc_integer(terms, (int64_t)index);
    return n ? form_with_head(terms, head, &n, 1) : 0;
}

/* An index keeps its original tag even when native syntax and rule
 * templates share the same pool. */
static inline TcTerm shifted_index(TcBinder *binder, TcTerm head, uint64_t index) {
    if (index >= INDEX_COUNT || binder->terms->measure || binder->terms->failed)
        return index_term(binder->terms, head, index);
    IndexTerm *item = binder->indices + index;
    if (item->label != head) {
        TcTerm value = index_term(binder->terms, head, index);
        if (!value) return 0;
        *item = (IndexTerm){head, value};
    }
    return item->value;
}

static TcTerm scope_image(BinderEdit *edit, uint64_t index) {
    ScopeImages *images = edit->image;
    const TcBinderImage *row = images->row;
    uint32_t n = edit->images;
    if (!row) { edit->missing = true; return 0; }
    /* In either order a dense prefix assigns each key exactly once.
     * Establish only as much as this request needs. At the first
     * discrepancy search the remaining keys in their original order. */
    if (index < n) {
        if (!images->verified) images->reverse = row[0].index == n - 1;
        uint32_t at = images->reverse ? n - 1 - (uint32_t)index : (uint32_t)index;
        while (images->verified <= at) {
            uint32_t i = images->verified;
            if (row[i].index != (images->reverse ? n - 1 - i : i)) break;
            ++images->verified;
        }
        if (at < images->verified) return row[at].value;
    }
    for (uint32_t i = images->verified; i < n; ++i)
        if (row[i].index == index) return row[i].value;
    edit->missing = true;
    return 0;
}

/* The table is private to one simultaneous substitution. Nested lifts
 * have their own workspace. On a collision retain the old binding in
 * the ordinary memo, so a shared DAG never turns into a tree walk. */
static inline EditRow *edit_row(EditWork *work, TcTerm t, uint32_t depth) {
    return work->rows ? work->rows + ((t ^ depth) & (LOCAL_EDIT_ROWS - 1)) : NULL;
}

static inline TcTerm recalled(EditWork *work, TcTerm t, uint32_t depth) {
    EditRow *slot = edit_row(work, t, depth);
    if (slot) {
        if (slot->walk != work->walk) return 0;
        if (slot->key == (((uint64_t)t << 32) | depth)) return slot->result;
    }
    return tc_stamped_memo_get(&work->overflow, ((uint64_t)t << 32) | depth);
}

static inline void remember(EditWork *work, TcTerm t, uint32_t depth, TcTerm result) {
    EditRow *slot = edit_row(work, t, depth);
    if (slot && slot->walk != work->walk)
        *slot = (EditRow){((uint64_t)t << 32) | depth, work->walk, result};
    else
        tc_stamped_memo_put(&work->overflow, ((uint64_t)t << 32) | depth, result);
}

/* An inner shift is keyed by its cutoff as well as by the shift.
 * A subterm below a binder may have a different image elsewhere. */
static inline uint32_t lift_index(const TcBinder *binder, TcTerm term, uint32_t depth, uint32_t amount) {
    uint32_t key = term ^ (amount * 0x9e3779b9u) ^ (depth * 0x85ebca6bu);
    return (key ^ (key >> 16)) & binder->table_mask;
}

/* Only complete tuples are reusable. Every child id is nonzero, so
 * the zero in the third position distinguishes a pair from a triple. */
static inline TcTerm edited_expression(TcBinder *binder, EditedTuple *tuples, uint32_t len, const TcTerm *args) {
    TcTerms *terms = binder->terms;
    if (tuples && (len == 3 || len == 2)) {
        TcTerm x = args[1], y = len == 3 ? args[2] : 0;
        uint32_t h = (x * 0x9e3779b9u) ^ (y * 0x85ebca6bu) ^ args[0];
        uint32_t idx = (h ^ (h >> 16)) & binder->table_mask;
        EditedTuple *slot = tuples + idx;
        if (stripe_live(&binder->tuples_guard, idx, binder->epoch) &&
            slot->x == x && slot->y == y && slot->label == args[0])
            return slot->result;
        TcTerm result = tc_expression(terms, args, len);
        if (result) {
            stripe_prepare_write(&binder->tuples_guard, tuples, sizeof *tuples, idx, binder->epoch);
            *slot = (EditedTuple){args[0], x, y, result};
        }
        return result;
    }
    return tc_expression(terms, args, len);
}

/* A plan is optional. The ordinary iterative traversal handles wide
 * records, nonrigid heads and terms outside the bounded plan store. */
static bool make_plan(TcTerms *t, PlanStore *store, Plan *plan) {
    TcTerm term = plan->source;
    uint32_t depth = 0, stack = 0;
    uint16_t count = 0, answer = 0;
    PlanWord *more = grow_work(store->word, &store->capacity, store->used + PLAN_LIMIT, sizeof *more);
    if (!more) return false;
    store->word = more;
    PlanWord *word = more + store->used;
    if (!++store->seen_walk) {
        memset(store->seen, 0, sizeof store->seen);
        ++store->seen_walk;
    }
    uint32_t sw = store->seen_walk;
    for (;;) {
        if (term) {
            const TcNode *node = tc_node_fast(t, term);
            unsigned flags = node->binder_flags;
            if (!(flags & INFO_KNOWN)) return false;
            answer = 0;
            if ((flags & RANGE_HIGH) || node->loose > depth) {
                unsigned bucket = (term ^ (depth * 0x9e3779b9u)) & 255;
                PlanKey *key = store->seen + bucket;
                if (key->walk == sw && key->source == term && key->depth == depth) answer = key->output;
                else {
                    if (count >= PLAN_LIMIT || node->kind != TC_EXPRESSION) return false;
                    unsigned shape = flags & EDIT_MASK;
                    if (!shape || shape == EDIT_DYNAMIC) return false;
                    if (shape == EDIT_INDEX) {
                        if (node->length != 2) return false;
                        uint64_t i = ((flags & RANGE_HIGH) ? (UINT64_C(1) << 32) : (uint64_t)node->loose) - 1u;
                        if (i > UINT32_MAX || i < depth) return false;
                        word[count++] = (PlanWord){.label=tc_expression_label(node->value),
                            .slot=(uint32_t)i - depth, .depth=depth};
                        answer = count;
                        *key = (PlanKey){term, depth, sw, count};
                    } else {
                        if ((node->length != 2 && node->length != 3) || stack >= PLAN_LIMIT)
                            return false;
                        bool binds = shape == EDIT_LAMBDA;
                        store->frame[stack++] = (PlanFrame){term, depth, 0, 1, binds};
                        term = node_item_fast(t, term, node, 1);
                        depth += binds;
                        continue;
                    }
                }
            }
        }
        if (!stack) {
            if (!count || count != answer) return false;
            plan->start = store->used;
            plan->count = count;
            store->used += count;
            return true;
        }
        PlanFrame *frame = store->frame + stack - 1;
        const TcNode *node = tc_node_fast(t, frame->term);
        TcTerm a0, a1, a2;
        if (node->head & TC_INLINE_FLAG) {
            a0 = tc_expression_label(node->value);
            a1 = node->start & ~TC_INLINE_HEAD_SYM;
            a2 = node->head & ~TC_INLINE_FLAG;
        } else {
            const TcTerm *args = tc_owner(t, frame->term)->item + node->start;
            a0 = args[0];
            a1 = args[1];
            a2 = node->length == 3 ? args[2] : 0;
        }
        if (frame->next == 1) {
            frame->left = answer;
            if (node->length == 3) {
                frame->next = 2;
                term = a2;
                depth = frame->depth + frame->binds;
                continue;
            }
        }
        if (count >= PLAN_LIMIT) return false;
        word[count++] = (PlanWord){.label=a0, .x=a1,
            .y=node->length == 3 ? a2 : 0, .length=node->length,
            .result=frame->term, .left=frame->left, .right=node->length == 3 ? answer : 0};
        unsigned bucket = (frame->term ^ (frame->depth * 0x9e3779b9u)) & 255;
        store->seen[bucket] = (PlanKey){frame->term, frame->depth, sw, count};
        answer = count;
        term = 0;
        --stack;
    }
}

/* Avoid building a directory for short-lived binders and compiling
 * one-off bodies. An unsuitable body continues to use the ordinary
 * traversal until the slot changes. */
static Plan *request_plan(TcBinder *binder, TcTerm term) {
    PlanStore *store = binder->plans;
    if (!store) {
        if (++binder->plan_requests < 256) return NULL;
        binder->plan_requests = 0;
        store = calloc(1, sizeof *store);
        if (!store) return NULL;
        if (!stripe_init(&store->guard, PLAN_SLOTS)) { free(store); return NULL; }
        store->plan_epoch = 1;
        binder->plans = store;
    }
    uint32_t idx = term & (PLAN_SLOTS - 1);
    Plan *plan = store->table + idx;
    if (!stripe_live(&store->guard, idx, store->plan_epoch) || plan->source != term) {
        stripe_prepare_write(&store->guard, store->table, sizeof *store->table, idx, store->plan_epoch);
        *plan = (Plan){.source=term, .attempts_left=1};
        return NULL;
    }
    if (plan->count) return plan;
    if (plan->attempts_left == 0) return NULL;
    if (store->used > PLAN_WORDS - PLAN_LIMIT) {
        bump_plan_epoch(store);
        stripe_prepare_write(&store->guard, store->table, sizeof *store->table, idx, store->plan_epoch);
        *plan = (Plan){.source=term};
    }
    plan->attempts_left = 0;
    return make_plan(binder->terms, store, plan) ? plan : NULL;
}

/* A constructor carries its last two actual children. A hit makes
 * the same term as rebuilding it. Slots are read afresh, including
 * lifts under binders and lowering of references past the arguments. */
static TcTerm run_plan(TcBinder *binder, Plan *plan, const TcTerm *args, uint32_t count,
                       EditedTuple *tuples) {
    TcTerms *terms = binder->terms;
    PlanWord *words = binder->plans->word + plan->start;
    for (unsigned j = 0; j < plan->count; ++j) {
        PlanWord *op = words + j;
        if (!op->length) {
            if (op->slot < count) {
                TcTerm value = args[count - 1 - op->slot];
                op->result = (op->depth && !node_is_closed(terms, value)) ? tc_binder_shift(binder, value, op->depth) : value;
            } else op->result = shifted_index(binder, op->label, op->depth + op->slot - count);
            if (!op->result) return 0;
            continue;
        }
        TcTerm x = op->left ? words[op->left - 1].result : op->x;
        TcTerm y = op->right ? words[op->right - 1].result : op->y;
        if (x != op->x || y != op->y) {
            TcTerm items[] = {op->label, x, y};
            TcTerm made = edited_expression(binder, tuples, op->length, items);
            if (!made) return 0;
            op->x = x;
            op->y = y;
            op->result = made;
        }
    }
    return words[plan->count - 1].result;
}

typedef enum { EDIT_LIFT, EDIT_OPEN, EDIT_APPLY, EDIT_SCOPE } EditMode;

static inline EditMode edit_mode(const BinderEdit *edit) {
    if (edit->arguments) return EDIT_APPLY;
    if (edit->scoped) return EDIT_SCOPE;
    return edit->replacement ? EDIT_OPEN : EDIT_LIFT;
}

static inline __attribute__((always_inline)) TcTerm edit_variable(
        EditMode mode, BinderEdit *edit, TcTerm term, const TcNode *source, uint32_t depth) {
    TcBinder *binder = edit->binder;
    TcTerms *terms = binder->terms;
    TcTerm head = tc_expression_label(source->value);
    uint64_t index;
    if (source->binder_flags & INFO_KNOWN) {
        index = ((source->binder_flags & RANGE_HIGH) ? (UINT64_C(1) << 32) : (uint64_t)source->loose) - 1u;
    } else {
        TcTerm digit = node_item_fast(terms, term, source, 1);
        index = (uint64_t)tc_node_fast(terms, digit)->value;
    }
    if (mode == EDIT_LIFT) return shifted_index(binder, head, index + edit->amount);
    uint64_t slot = index - depth;
    if (mode == EDIT_SCOPE) {
        TcTerm image;
        if (edit->projected) {
            if (slot >= edit->images) {
                if (edit->row->lower_outer) return shifted_index(binder, head, index - edit->images);
                edit->missing = true;
                return 0;
            }
            image = edit->row->read(edit->row->view, edit->images - 1 - (uint32_t)slot);
            if (!image || image >= tc_total_nodes(terms) ||
                tc_node_fast(terms, image)->kind == TC_RECYCLED_NODE) return 0;
        } else image = scope_image(edit, slot);
        return image ? tc_binder_shift(binder, image, depth) : 0;
    }
    uint32_t count = mode == EDIT_OPEN ? 1 : edit->images;
    if (slot >= count) return shifted_index(binder, head, index - count);
    TcTerm argument = mode == EDIT_OPEN ? edit->replacement : edit->arguments[count - 1 - slot];
    if (!argument) return 0;
    return (depth && !node_is_closed(terms, argument)) ? tc_binder_shift(binder, argument, depth) : argument;
}

static inline void ensure_edit_walk(EditWork *work) {
    if (!work->rows) work->rows = calloc(LOCAL_EDIT_ROWS, sizeof *work->rows);
    if (!++work->walk) {
        if (work->rows) memset(work->rows, 0, LOCAL_EDIT_ROWS * sizeof *work->rows);
        ++work->walk;
    }
    tc_stamped_memo_shrink_or_clear(&work->overflow, 4096);
}

static TcTerm edit_records(BinderEdit *edit, TcTerm term, uint32_t depth, EditWork *work,
                           EditedTuple *tuples, LiftEntry *lifts) {
    TcBinder *binder = edit->binder;
    TcTerms *t = binder->terms;
    size_t used = 0, arguments = 0;
    TcTerm result = 0;
    for (;;) {
        if (term) {
            const TcNode *read = tc_node_fast(t, term);
            bool open;
            if (read->binder_flags & INFO_KNOWN) {
                open = read->loose > depth || (read->binder_flags & RANGE_HIGH);
            } else {
                TermInfo info;
                if (compute_info(binder, term, &info) != TC_DECIDED_ADMITTED) return 0;
                open = info.loose > depth;
            }
            result = term;
            if (open) {
                result = recalled(work, term, depth);
                if (lifts && !result) {
                    uint32_t lidx = lift_index(binder, term, depth, edit->amount);
                    if (stripe_live(&binder->lifts_guard, lidx, binder->epoch)) {
                        const LiftEntry *e = lifts + lidx;
                        if (e->source == term && e->depth == depth && e->amount == edit->amount)
                            result = e->result;
                    }
                }
                if (!result) {
                    const TcNode node = *tc_node_fast(t, term);
                    unsigned flags = node.binder_flags;
                    if (!(flags & EDIT_MASK)) flags = edit_shape(t, term, &node, tc_binder_tag(t, term));
                    if ((flags & EDIT_MASK) == EDIT_INDEX) {
                        result = edit_variable(edit_mode(edit), edit, term, &node, depth);
                        if (!result) return 0;
                        /* Only a child can recur in this traversal. */
                        if (used) remember(work, term, depth, result);
                    } else {
                        uint32_t first = (flags & EDIT_MASK) != EDIT_DYNAMIC;
                        bool binds = (flags & EDIT_LAMBDA) != 0;
                        if (node.length <= first || (binds && depth == UINT32_MAX) ||
                            arguments > SIZE_MAX - node.length) return 0;
                        EditFrame *f = grow_work(work->frames, &work->frame_capacity, used + 1, sizeof *f);
                        if (!f) return 0;
                        work->frames = f;
                        TcTerm *args = grow_work(work->arguments, &work->arg_capacity,
                                                 arguments + node.length, sizeof *args);
                        if (!args) return 0;
                        work->arguments = args;
                        TcTerm sbuf[3];
                        const TcTerm *src_items = node_items_ro(t, term, &node, sbuf);
                        f[used++] = (EditFrame){term, depth, first, arguments, false, binds};
                        args[arguments] = src_items[0];
                        arguments += node.length;
                        term = src_items[first];
                        depth += binds;
                        continue;
                    }
                }
            }
        }
        if (!used) return result;
        EditFrame *f = work->frames + used - 1;
        const TcNode node = *tc_node_fast(t, f->term);
        TcTerm sbuf[3];
        const TcTerm *src_items = node_items_ro(t, f->term, &node, sbuf);
        TcTerm *args = work->arguments + f->output;
        args[f->next] = result;
        f->changed |= result != src_items[f->next];
        if (++f->next < node.length) {
            term = src_items[f->next];
            depth = f->depth + f->binds;
        } else {
            result = f->term;
            if (f->changed) {
                result = edited_expression(binder, tuples, node.length, args);
                if (!result) return 0;
            }
            if (lifts) {
                uint32_t lidx = lift_index(binder, f->term, f->depth, edit->amount);
                stripe_prepare_write(&binder->lifts_guard, lifts, sizeof *lifts, lidx, binder->epoch);
                lifts[lidx] = (LiftEntry){f->term, f->depth, edit->amount, result};
            }
            if (used > 1) remember(work, f->term, f->depth, result);
            arguments = f->output;
            --used;
            term = 0;
        }
    }
}

/* A lift can start anywhere in the gap above the last protected
 * index. An opening may do so only when it reads no replacement
 * there. Deep cutoffs retain the complete depth. */
static inline uint32_t effective_cutoff(uint32_t slots, uint32_t depth, bool replace) {
    if (!depth || depth >= 31) return depth;
    uint32_t next = UINT32_C(1) << depth;
    if (replace && (slots & next)) return depth;
    uint32_t lower = slots & (next - 1);
    return lower ? 32u - (unsigned)__builtin_clz(lower) : 0;
}

/* An earlier lift inserted an interval of unused positions. A
 * simultaneous opening wholly inside that interval cannot observe any
 * argument. A later lift anywhere in the interval extends it. */
static inline TcTerm previous_shift(TcBinder *binder, TcTerm term, uint32_t depth,
                                    EditMode mode, const BinderEdit *edit) {
    uint32_t oidx = term & binder->table_mask;
    if (!stripe_live(&binder->origins_guard, oidx, binder->epoch)) return 0;
    const LiftEntry *origin = binder->origins + oidx;
    if (origin->result != term || depth < origin->depth) return 0;
    uint32_t start = depth - origin->depth;
    uint32_t drop = mode == EDIT_LIFT ? 0 : mode == EDIT_OPEN ? 1 : edit->images;
    if (start > origin->amount || drop > origin->amount - start ||
        edit->amount > UINT32_MAX - origin->amount) return 0;
    uint32_t amount = origin->amount - drop + edit->amount;
    if (!amount) return origin->source;
    uint32_t lidx = lift_index(binder, origin->source, origin->depth, amount);
    if (!stripe_live(&binder->lifts_guard, lidx, binder->epoch)) return 0;
    const LiftEntry *e = binder->lifts + lidx;
    return e->source == origin->source && e->depth == origin->depth && e->amount == amount ? e->result : 0;
}

/* Index a shift in both directions. If two inserted intervals meet,
 * retain the combined displacement from their original source. Both
 * tables belong to one binder and are cleared when identifiers recycle. */
static inline void remember_shift(TcBinder *binder, LiftEntry entry) {
    uint32_t epoch = binder->epoch;
    uint32_t lidx = lift_index(binder, entry.source, entry.depth, entry.amount);
    stripe_prepare_write(&binder->lifts_guard, binder->lifts, sizeof *binder->lifts, lidx, epoch);
    binder->lifts[lidx] = entry;
    if (!binder->origins || entry.source == entry.result) return;
    uint32_t pidx = entry.source & binder->table_mask;
    if (stripe_live(&binder->origins_guard, pidx, epoch)) {
        const LiftEntry *prior = binder->origins + pidx;
        if (prior->result == entry.source && prior->depth <= entry.depth &&
            entry.depth - prior->depth <= prior->amount &&
            prior->amount <= UINT32_MAX - entry.amount) {
            entry.source = prior->source;
            entry.depth = prior->depth;
            entry.amount += prior->amount;
            uint32_t cidx = lift_index(binder, entry.source, entry.depth, entry.amount);
            stripe_prepare_write(&binder->lifts_guard, binder->lifts, sizeof *binder->lifts, cidx, epoch);
            binder->lifts[cidx] = entry;
        }
    }
    uint32_t ridx = entry.result & binder->table_mask;
    stripe_prepare_write(&binder->origins_guard, binder->origins, sizeof *binder->origins, ridx, epoch);
    binder->origins[ridx] = entry;
    binder->has_origins = true;
    if (entry.result < binder->origin_min) binder->origin_min = entry.result;
    if (entry.result > binder->origin_max) binder->origin_max = entry.result;
    if (entry.amount > binder->origin_max_amount) binder->origin_max_amount = entry.amount;
    uint32_t ob = (entry.result * 0x9e3779b9u) >> 18;
    binder->origin_bloom[ob >> 6] |= UINT64_C(1) << (ob & 63u);
}

TcTerm tc_binder_shift_origin(const TcBinder *binder, const TcTerms *terms,
                              TcTerm result, uint32_t *amount) {
    if (!binder || !terms || !amount || !result || binder->terms != terms ||
        binder->collection != terms->collections || !binder->epoch || !binder->origins)
        return 0;
    size_t slot = result & binder->table_mask;
    if (!stripe_live(&binder->origins_guard, slot, binder->epoch)) return 0;
    const LiftEntry *entry = binder->origins + slot;
    if (entry->result != result || entry->depth || !entry->amount ||
        !entry->source || entry->source == result) return 0;
    /* A worker can discard its view between waves. Never dereference
     * a node in a prefix whose snapshot has gone out of date. */
    const TcTerms *base = terms->base;
    if (terms->base_nodes != binder->base_nodes) return 0;
    if (terms->base_nodes || base) {
        if (!base || base->collections != binder->base_collection ||
            base->nodes != terms->base_nodes || base->items != terms->base_items ||
            base->node != terms->base_node || base->item != terms->base_item) return 0;
    }
    if (result >= tc_total_nodes(terms) || entry->source >= tc_total_nodes(terms) ||
        tc_node_fast(terms, result)->kind != TC_EXPRESSION ||
        tc_node_fast(terms, entry->source)->kind != TC_EXPRESSION) return 0;
    *amount = entry->amount;
    return entry->source;
}

/* The three frequent edits share this walk. Specialize at its entry
 * so that a lift never probes openings and a substitution never
 * updates the lift table. Sparse scope images use the general walker. */
static inline __attribute__((always_inline)) TcTerm edit_narrow(
        EditMode mode, BinderEdit *edit, TcTerm term, uint32_t depth,
        EditWork *work, EditedTuple *tuples, LiftEntry *lifts) {
    TcBinder *binder = edit->binder;
    TcTerms *t = binder->terms;
    uint32_t epoch = binder->epoch;
    if (!work->stack) work->stack = malloc(NARROW_DEPTH * sizeof *work->stack);
    NarrowFrame *stack = work->stack;
    if (mode == EDIT_OPEN && !binder->openings)
        alloc_guarded_table((void **)&binder->openings, &binder->openings_guard,
                            (size_t)binder->edit_mask + 1u, sizeof *binder->openings);
    CachedOpening *openings = mode == EDIT_OPEN ? binder->openings : NULL;
    if (!stack) return edit_records(edit, term, depth, work, tuples, lifts);
    /* The summary fold visits every edge the edit can follow. All
     * those children have summaries by the time the root is known.
     * An index is a leaf. It needs no traversal memo of its own. */
    if (!(tc_node_fast(t, term)->binder_flags & INFO_KNOWN)) {
        TermInfo info;
        if (compute_info(binder, term, &info) != TC_DECIDED_ADMITTED) return 0;
    }
    unsigned height = 0, visited = 0;
    bool memo_active = false;
    TcTerm result;
    for (;;) {
        const TcNode *node = tc_node_fast(t, term);
        unsigned flags = node->binder_flags;
        if (!(flags & RANGE_HIGH) && node->loose <= depth) {
            result = term;
        } else if ((flags & EDIT_MASK) == EDIT_INDEX) {
            result = edit_variable(mode, edit, term, node, depth);
            if (!result) return 0;
        } else if (node->length < 2 || node->length > 4 ||
                   !(flags & EDIT_MASK) || (flags & EDIT_MASK) == EDIT_DYNAMIC || height >= NARROW_DEPTH) {
            if (!memo_active) { ensure_edit_walk(work); memo_active = true; }
            result = edit_records(edit, term, depth, work, tuples, lifts);
            if (!result) return 0;
            if (height) remember(work, term, depth, result);
        } else {
            result = memo_active ? recalled(work, term, depth) : 0;
            if (lifts && !result) {
                uint32_t at = effective_cutoff(loose_slots(node), depth, false);
                uint32_t lidx = lift_index(binder, term, at, edit->amount);
                if (stripe_live(&binder->lifts_guard, lidx, epoch)) {
                    const LiftEntry *e = lifts + lidx;
                    if (e->source == term && e->depth == at && e->amount == edit->amount)
                        result = e->result;
                }
            }
            if (!result && openings) {
                uint32_t oidx = term & binder->edit_mask;
                if (stripe_live(&binder->openings_guard, oidx, epoch)) {
                    const CachedOpening *e = openings + oidx;
                    if (e->source == term &&
                        e->depth == effective_cutoff(loose_slots(node), depth, true) &&
                        (!e->argument || edit->replacement == e->argument))
                        result = e->result;
                }
            }
            if (!result && binder->has_origins &&
                term >= binder->origin_min && term <= binder->origin_max &&
                (mode != EDIT_APPLY || edit->images <= binder->origin_max_amount)) {
                uint32_t ob = (term * 0x9e3779b9u) >> 18;
                if (binder->origin_bloom[ob >> 6] & (UINT64_C(1) << (ob & 63u)))
                    result = previous_shift(binder, term, depth, mode, edit);
            }
            if (!result) {
                if (!memo_active && ++visited >= 24u) { ensure_edit_walk(work); memo_active = true; }
                stack[height++] = (NarrowFrame){term, 0, 0, depth};
                if (flags & EDIT_LAMBDA) {
                    if (depth == UINT32_MAX) return 0;
                    ++depth;
                }
                if (node->head & TC_INLINE_FLAG) {
                    TcTerm c1 = node->start & ~TC_INLINE_HEAD_SYM;
                    TcTerm c2 = node->head & ~TC_INLINE_FLAG;
                    term = c1;
                    if (node->length == 3) {
                        const TcNode *first = tc_node_fast(t, c1);
                        if (!(first->binder_flags & RANGE_HIGH) && first->loose <= depth) {
                            stack[height - 1].left = c1;
                            term = c2;
                        }
                    }
                } else {
                    const TcTerm *nitems = tc_owner(t, term)->item + node->start;
                    term = nitems[1];
                    const TcNode *first = tc_node_fast(t, term);
                    if (node->length >= 3 &&
                        !(first->binder_flags & RANGE_HIGH) &&
                        first->loose <= depth) {
                        stack[height-1].left = term;
                        term = nitems[2];
                        if (node->length == 4) {
                            const TcNode *middle = tc_node_fast(t, term);
                            if (!(middle->binder_flags & RANGE_HIGH) &&
                                middle->loose <= depth) {
                                stack[height-1].middle = term;
                                term = nitems[3];
                            }
                        }
                    }
                }
                continue;
            }
        }
        for (;;) {
            if (!height) return result;
            NarrowFrame *frame = stack + height - 1;
            const TcNode *parent = tc_node_fast(t, frame->source);
            if (parent->head & TC_INLINE_FLAG) {
                TcTerm c0 = tc_expression_label(parent->value);
                TcTerm c1 = parent->start & ~TC_INLINE_HEAD_SYM;
                TcTerm c2 = parent->head & ~TC_INLINE_FLAG;
                uint32_t plen = parent->length;
                if (!frame->left && plen == 3) {
                    frame->left = result;
                    term = c2;
                    depth = frame->cutoff + !!(parent->binder_flags & EDIT_LAMBDA);
                    const TcNode *right = tc_node_fast(t, c2);
                    if ((right->binder_flags & RANGE_HIGH) || right->loose > depth) break;
                    result = c2;
                }
                uint32_t slots = loose_slots(parent);
                TcTerm left = frame->left ? frame->left : result;
                if (left == c1 && (plen == 2 || result == c2)) {
                    result = frame->source;
                } else {
                    TcTerm parts[3] = {c0, left, result};
                    result = edited_expression(binder, tuples, plen, parts);
                    if (!result) return 0;
                }
                if (lifts) {
                    uint32_t at = effective_cutoff(slots, frame->cutoff, false);
                    remember_shift(binder, (LiftEntry){frame->source, at, edit->amount, result});
                }
                if (openings) {
                    TcTerm argument = edit->replacement;
                    if (!(slots & (UINT32_C(1) << (frame->cutoff & 31))))
                        argument = 0;
                    uint32_t oidx = frame->source & binder->edit_mask;
                    stripe_prepare_write(&binder->openings_guard, openings, sizeof *openings, oidx, epoch);
                    openings[oidx] = (CachedOpening){frame->source,
                        effective_cutoff(slots, frame->cutoff, true),
                        argument, result};
                }
                if (--height && memo_active) remember(work, frame->source, frame->cutoff, result);
                continue;
            }
            const TcTerm *children = tc_owner(t, frame->source)->item + parent->start;
            if (!frame->left && parent->length >= 3) {
                frame->left = result;
                term = children[2];
                depth = frame->cutoff + !!(parent->binder_flags & EDIT_LAMBDA);
                const TcNode *right = tc_node_fast(t, term);
                if ((right->binder_flags & RANGE_HIGH) ||
                    right->loose > depth) break;
                result = term;
            }
            if (parent->length == 4 && !frame->middle) {
                frame->middle = result;
                term = children[3];
                depth = frame->cutoff + !!(parent->binder_flags & EDIT_LAMBDA);
                const TcNode *last = tc_node_fast(t, term);
                if ((last->binder_flags & RANGE_HIGH) ||
                    last->loose > depth) break;
                result = term;
            }
            /* Interning the result may move the parent. */
            uint32_t slots = loose_slots(parent);
            TcTerm left = frame->left ? frame->left : result;
            TcTerm middle = frame->middle ? frame->middle : result;
            if (left == children[1] && (parent->length == 2 || middle == children[2]) &&
                (parent->length < 4 || result == children[3])) {
                result = frame->source;
            } else {
                TcTerm parts[] = {children[0], left, middle, result};
                result = edited_expression(binder, tuples, parent->length, parts);
                if (!result) return 0;
            }
            if (lifts) {
                uint32_t at = effective_cutoff(slots, frame->cutoff, false);
                remember_shift(binder, (LiftEntry){frame->source, at, edit->amount, result});
            }
            if (openings) {
                TcTerm argument = edit->replacement;
                if (!(slots & (UINT32_C(1) << (frame->cutoff & 31))))
                    argument = 0;
                uint32_t oidx = frame->source & binder->edit_mask;
                stripe_prepare_write(&binder->openings_guard, openings, sizeof *openings, oidx, epoch);
                openings[oidx] = (CachedOpening){frame->source,
                    effective_cutoff(slots, frame->cutoff, true),
                    argument, result};
            }
            if (--height && memo_active) remember(work, frame->source, frame->cutoff, result);
        }
    }
}

/* Closed values at the loose indices of a body. Nothing has to be shifted below
 * a binder, so a part changes at its own indices alone, and each part on the way
 * to one becomes another term. A node waits for the item it is at; the items
 * before it are finished. Zero leaves the body to the general walk: a node of
 * more than four items, a summary that is not known, an index beyond the values,
 * or a walk so long that its memory forgets too much. */
typedef struct { TcTerm source, item[4]; uint32_t depth, inner; uint8_t length, at; } FillFrame;
enum { FILL_DEPTH = 192, FILL_MEMORY = 24, FILL_VISITS = 1 << 20 };

static TcTerm fill_values(TcBinder *binder, TcTerm term, const TcTerm *values, uint32_t count, EditedTuple *tuples) {
    TcTerms *t = binder->terms;
    EditWork *work = &binder->substitution;
    FillFrame stack[FILL_DEPTH];
    unsigned height = 0, visited = 0;
    uint32_t depth = 0;
    EditRow *rows = NULL;
    for (;;) {
        const TcNode *node = tc_node_fast(t, term);
        unsigned flags = node->binder_flags, shape = flags & EDIT_MASK;
        if ((flags & (INFO_KNOWN | RANGE_HIGH)) != INFO_KNOWN) return 0;
        if (node->loose > depth) {
            if (shape == EDIT_INDEX) {
                uint32_t slot = node->loose - 1 - depth;
                if (slot >= count) return 0;
                term = values[count - 1 - slot];
            } else {
                if (++visited >= FILL_MEMORY) {
                    if (!rows) {
                        ensure_edit_walk(work);
                        if (!(rows = work->rows)) return 0;
                    } else if (visited > FILL_VISITS) return 0;
                    const EditRow *row = rows + ((term ^ depth) & (LOCAL_EDIT_ROWS - 1));
                    if (row->key == (((uint64_t)term << 32) | depth) && row->walk == work->walk) {
                        term = row->result;
                        goto finished;
                    }
                }
                uint32_t length = node->length;
                if (!shape || shape == EDIT_DYNAMIC || length < 2 || length > 4 || height == FILL_DEPTH) return 0;
                FillFrame *f = stack + height++;
                if (node->head & TC_INLINE_FLAG) {
                    f->item[0] = tc_expression_label(node->value);
                    f->item[1] = node->start & ~TC_INLINE_HEAD_SYM;
                    f->item[2] = node->head & ~TC_INLINE_FLAG;
                } else memcpy(f->item, tc_owner(t, term)->item + node->start, length * sizeof *f->item);
                f->source = term;
                f->depth = depth;
                f->length = (uint8_t)length;
                f->at = 1;
                depth = f->inner = depth + (shape == EDIT_LAMBDA);
                term = f->item[1];
                continue;
            }
        }
    finished:
        for (;;) {
            if (!height) return term;
            FillFrame *f = stack + height - 1;
            f->item[f->at] = term;
            if (++f->at < f->length) {
                term = f->item[f->at];
                depth = f->inner;
                break;
            }
            term = edited_expression(binder, tuples, f->length, f->item);
            if (!term) return 0;
            if (rows) rows[(f->source ^ f->depth) & (LOCAL_EDIT_ROWS - 1)] =
                (EditRow){((uint64_t)f->source << 32) | f->depth, work->walk, term};
            --height;
        }
    }
}

static bool closed_values(const TcTerms *t, const TcTerm *values, uint32_t count) {
    for (uint32_t i = 0; i < count; ++i) if (!values[i] || !node_is_closed(t, values[i])) return false;
    return true;
}

static TcTerm edit_term(BinderEdit *edit, TcTerm term, uint32_t depth) {
    TcBinder *binder = edit->binder;
    TcTerms *t = binder->terms;
    EditWork *work = edit->replacement || edit->scoped ? &binder->substitution : &binder->shift;
    ensure_binder_epoch(binder);
    if (!binder->tuples && ++binder->tuple_requests >= 128) {
        binder->tuple_requests = 0;
        alloc_guarded_table((void **)&binder->tuples, &binder->tuples_guard,
                            (size_t)binder->table_mask + 1u, sizeof *binder->tuples);
    }
    EditedTuple *tuples = t->measure || t->failed ? NULL : binder->tuples;
    if (!depth && !t->measure && !t->failed && (edit->replacement || edit->arguments)) {
        Plan *plan = request_plan(binder, term);
        if (plan) {
            if (edit->replacement) return run_plan(binder, plan, &edit->replacement, 1, tuples);
            return run_plan(binder, plan, edit->arguments, edit->images, tuples);
        }
        if (!edit->projected) {
            const TcTerm *values = edit->replacement ? &edit->replacement : edit->arguments;
            uint32_t count = edit->replacement ? 1 : edit->images;
            if (term && closed_values(t, values, count)) {
                TcTerm filled = fill_values(binder, term, values, count, tuples);
                if (filled) return filled;
                if (t->failed) return 0;
            }
        }
    }
    LiftEntry *lifts = NULL;
    if (edit->amount) {
        if (!binder->lifts)
            alloc_guarded_table((void **)&binder->lifts, &binder->lifts_guard,
                                (size_t)binder->table_mask + 1u, sizeof *binder->lifts);
        if (tuples && binder->lifts && !binder->origins)
            alloc_guarded_table((void **)&binder->origins, &binder->origins_guard,
                                (size_t)binder->table_mask + 1u, sizeof *binder->origins);
        lifts = binder->lifts;
    }
    /* Only bump walk & touch work->rows if edit_narrow enters DAG mode (>= 24 nodes) or edit_records runs. */
    if (!term) return 0;
    if (tuples) {
        if (edit->amount) return edit_narrow(EDIT_LIFT, edit, term, depth, work, tuples, lifts);
        if (edit->replacement) return edit_narrow(EDIT_OPEN, edit, term, depth, work, tuples, NULL);
        if (edit->arguments) return edit_narrow(EDIT_APPLY, edit, term, depth, work, tuples, NULL);
    }
    ensure_edit_walk(work);
    return edit_records(edit, term, depth, work, tuples, lifts);
}

static bool is_name(const TcTerms *terms, TcTerm term) {
    return tc_kind(terms, term) == TC_SYMBOL || tc_binder_tag(terms, term) == TC_BINDER_NAME;
}

/* The items of an expression, one behind the other. Those of a number are written to `pair`. */
static const TcTerm *items_of(const TcTerms *t, TcTerm term, TcTerm buf[3]) {
    const TcNode *n = tc_node_fast(t, term);
    if (n->head & TC_INLINE_FLAG) {
        buf[0] = tc_expression_label(n->value);
        buf[1] = n->start & ~TC_INLINE_HEAD_SYM;
        buf[2] = n->head & ~TC_INLINE_FLAG;
        return buf;
    }
    static const TcTerm empty_items[3] = {0};
    const TcTerms *owner = tc_owner(t, term);
    size_t start = n->start;
    if (!tc_is_number(t, term)) return owner->item ? owner->item + start : empty_items;
    buf[0] = owner->item[start];
    buf[1] = tc_read_item(owner, start + 1);
    return buf;
}

/* Whether the term is a number in which none of these stands. */
static bool number_without(const TcTerms *terms, TcTerm term, const TcTerm *names, uint32_t count) {
    if (!tc_is_number(terms, term)) return false;
    for (uint32_t i = 0; names && i < count; ++i)
        if (names[i] && tc_digits_hold(terms, term, names[i])) return false;
    return true;
}

/* Invert an application of an unknown to distinct names in opening order.
 * The subject is closed relative to those names and any surrounding scope.
 * At depth d the last parameter is index d. Existing inner indices stay
 * bound where they were. A loose index cannot stand for a supplied name.
 * A closed compound term is captured like a name, at each of its occurrences.
 * Memo keys include depth because a shared child may occur under two scopes. */
static TcTerm capture_body(TcTerms *terms, const TcTerm *names, const uint32_t *spine,
                           uint32_t count, TcTerm subject, uint64_t *remaining, const TcTermMemo *ranks) {
    EditFrame local_frames[32];
    TcTerm local_args[64];
    EditFrame *frames = local_frames;
    TcTerm *arg_buf = local_args;
    size_t frame_cap = 32, arg_cap = 64;
    TcTermMemo memo = {0};
    size_t used = 0, arguments = 0;
    uint32_t visited = 0;
    TcTerm term = subject, result = 0, answer = 0;
    uint32_t depth = 0;
    bool compound = false;
    bool only_binder_names = (names != NULL && spine == NULL && !remaining && !terms->integer_marks);
    for (uint32_t i = 0; names && i < count; ++i) {
        if (!ranks) compound |= names[i] && !is_name(terms, names[i]);
        if (only_binder_names && (!names[i] || tc_binder_tag(terms, names[i]) != TC_BINDER_NAME))
            only_binder_names = false;
    }
    for (;;) {
        if (term) {
            TcNode node = *tc_node_fast(terms, term);
            if (only_binder_names) {
                if (node.kind == TC_RECYCLED_NODE || node.kind == TC_LOCAL || node.kind == TC_UNKNOWN ||
                    node.kind == TC_BINDING) goto done;
                /* Exact subtree prune when capturing only TC_BINDER_NAMEs without a work
                 * budget: a ground, binding-free node contains no TC_LOCAL, TC_UNKNOWN,
                 * TC_BINDING, TC_BINDER_NAME, TC_BINDER_INDEX, or TC_BINDER_LAMBDA. */
                if ((node.ground & TC_NODE_GROUND) && !(node.binding & TC_NODE_BINDING)) {
                    result = term;
                    goto capture_advance;
                }
            }
            uint64_t key = ((uint64_t)term << 32) | depth;
            result = memo.used ? tc_memo_get(&memo, key) : 0;
            if (!result) {
                if (!only_binder_names) {
                    if (remaining && !*remaining) goto done;
                    if (remaining) --*remaining;
                    if (node.kind == TC_RECYCLED_NODE || node.kind == TC_LOCAL || node.kind == TC_UNKNOWN ||
                        node.kind == TC_BINDING) goto done;
                }
                bool tagged = false;
                bool head_pruned = false;
                TcTerm head_lbl = 0;
                if (node.kind == TC_EXPRESSION && node.length) {
                    head_lbl = tc_expression_label(node.value);
                    const TcNode *hn = tc_node_fast(terms, head_lbl);
                    if (hn->kind == TC_BINDING) tagged = true;
                    else if (only_binder_names && (hn->ground & TC_NODE_GROUND) &&
                             !(hn->binding & TC_NODE_BINDING) && hn->kind != TC_RECYCLED_NODE)
                        head_pruned = true;
                }
                /* Compiled tables also use reserved integer heads.
                 * Private marks outside the grammar still fail below. */
                TcBinderTag tag = tagged || terms->integer_marks ? tc_binder_tag(terms, term) : TC_SYNTAX;
                tagged |= tag != TC_SYNTAX;
                if (tagged && (tag == TC_SYNTAX || tag == TC_BINDER_BUILD_FRESH ||
                               tag == TC_BINDER_BUILD_APPLY || node.length < 2)) goto done;
                result = term;
                if (spine && !names && (tag == TC_BINDER_APPLY || tag == TC_BINDER_TEXT || tag == TC_BINDER_NAME))
                    goto done;
                bool name = node.kind == TC_SYMBOL || tag == TC_BINDER_NAME;
                uint32_t captured = count;
                if (name && ranks && ranks->used) {
                    uint32_t position = tc_memo_get(ranks, term);
                    if (position && position <= count) captured = position - 1;
                } else if (names && (name || compound)) {
                    for (captured = 0; captured < count && term != names[captured]; ++captured) {}
                }
                if (captured < count) {
                    uint64_t index = (uint64_t)depth + count - 1 - captured;
                    if (index > UINT32_MAX) goto done;
                    TcTerm n = tc_integer(terms, (int64_t)index);
                    if (!n || !(result = tc_binding_form(terms, TC_BINDER_INDEX, &n, 1))) goto done;
                } else if (names && name) {
                    /* another name stays */
                } else if (spine && !names && node.ground && !(node.binding & TC_NODE_BINDING)) {
                    /* No indices occur here, so permuting the spine preserves this subtree. */
                } else if (tag == TC_BINDER_INDEX) {
                    TcTerm n = node_item_fast(terms, term, &node, 1);
                    if (node.length != 2 || tc_kind(terms, n) != TC_INTEGER) goto done;
                    uint64_t index = (uint64_t)tc_value(terms, n);
                    if (index >= depth) {
                        if (!spine) goto done;
                        uint32_t i = 0;
                        while (i < count && ((names && names[i]) || spine[i] != index - depth)) ++i;
                        if (i == count) goto done;
                        result = index_term(terms, head_lbl, (uint64_t)depth + count - 1 - i);
                        if (!result) goto done;
                    }
                } else if (node.kind == TC_EXPRESSION && node.length && !number_without(terms, term, names, count)) {
                    if ((tag == TC_BINDER_LAMBDA && (node.length != 2 || depth == UINT32_MAX)) ||
                        arguments > SIZE_MAX - node.length) goto done;
                    uint32_t start = (tagged || head_pruned) ? 1u : 0u;
                    if (start >= node.length) {
                        result = term;
                        goto capture_advance;
                    }
                    ++visited;
                    if (used + 1 > frame_cap) {
                        size_t ncap = frame_cap * 2;
                        if (ncap < used + 1 || ncap > SIZE_MAX / sizeof *frames) goto done;
                        EditFrame *nf = tc_memory(frames == local_frames ? NULL : frames, ncap, sizeof *nf);
                        if (!nf) goto done;
                        if (frames == local_frames) memcpy(nf, local_frames, used * sizeof *nf);
                        frames = nf;
                        frame_cap = ncap;
                    }
                    if (arguments + node.length > arg_cap) {
                        size_t ncap = arg_cap;
                        while (ncap < arguments + node.length && ncap <= SIZE_MAX / 2) ncap *= 2;
                        if (ncap < arguments + node.length || ncap > SIZE_MAX / sizeof *arg_buf) goto done;
                        TcTerm *na = tc_memory(arg_buf == local_args ? NULL : arg_buf, ncap, sizeof *na);
                        if (!na) goto done;
                        if (arg_buf == local_args) memcpy(na, local_args, arguments * sizeof *na);
                        arg_buf = na;
                        arg_cap = ncap;
                    }
                    if (start) arg_buf[arguments] = head_lbl;
                    frames[used++] = (EditFrame){term, depth, start, arguments, false, false};
                    arguments += node.length;
                    term = (node.head & TC_INLINE_FLAG)
                        ? tc_node_item_inline(&node, start)
                        : tc_read_item(tc_owner(terms, term), (size_t)node.start + start);
                    depth += tag == TC_BINDER_LAMBDA;
                    continue;
                }
            }
        }
    capture_advance:
        if (!used) break;
        EditFrame *f = &frames[used - 1];
        TcNode node = *tc_node_fast(terms, f->term);
        TcTerm *args = arg_buf + f->output;
        args[f->next] = result;
        TcTerm old_it = (node.head & TC_INLINE_FLAG)
            ? tc_node_item_inline(&node, f->next)
            : tc_read_item(tc_owner(terms, f->term), (size_t)node.start + f->next);
        f->changed |= result != old_it;
        if (++f->next < node.length) {
            term = (node.head & TC_INLINE_FLAG)
                ? tc_node_item_inline(&node, f->next)
                : tc_read_item(tc_owner(terms, f->term), (size_t)node.start + f->next);
            depth = f->depth;
            continue;
        }
        result = f->changed ? tc_expression(terms, args, node.length) : f->term;
        if (!result) goto done;
        if (used > 1 && (visited >= 16u || remaining))
            tc_memo_put(&memo, ((uint64_t)f->term << 32) | f->depth, result);
        arguments = f->output;
        --used;
        term = 0;
    }
    answer = result;
done:
    free(memo.slots);
    if (frames != local_frames) free(frames);
    if (arg_buf != local_args) free(arg_buf);
    return answer;
}

static TcTerm wrap_capture(TcTerms *terms, uint32_t count, TcTerm result) {
    for (uint32_t i = 0; result && i < count; ++i)
        result = tc_binding_form(terms, TC_BINDER_LAMBDA, &result, 1);
    return result;
}

static TcTerm capture(TcTerms *terms, const TcTerm *names, const uint32_t *spine,
                      uint32_t count, TcTerm subject, uint64_t *remaining) {
    TcTerm body = capture_body(terms, names, spine, count, subject, remaining, NULL);
    return wrap_capture(terms, count, body);
}

#include "tcalc_spelling.inc"

/* Names in one capture have stable term numbers across relocation.
 * The rank map covers the whole row. A domain can use only its own
 * prefix. If the optional index cannot grow, keep checking by hand. */
static bool rank_names(TcTerms *terms, const TcTerm *names, uint32_t count, TcTermMemo *ranks) {
    bool indexed = count > 8;
    for (uint32_t i = 0; i < count; ++i) {
        TcTerm name = names[i];
        if (!name || name >= tc_total_nodes(terms) || !is_name(terms, name)) return false;
        if (indexed) {
            if (tc_memo_get(ranks, name)) return false;
            if (tc_memo_put(ranks, name, i + 1)) continue;
            free(ranks->slots);
            *ranks = (TcTermMemo){0};
            indexed = false;
        }
        for (uint32_t j = 0; j < i; ++j) if (name == names[j]) return false;
    }
    return true;
}

TcTerm tc_binder_capture(TcTerms *terms, const TcTerm *names, uint32_t count, TcTerm subject) {
    if (!terms || !subject || subject >= tc_total_nodes(terms) || (count && !names)) return 0;
    TcTermMemo ranks = {0};
    TcTerm body = rank_names(terms, names, count, &ranks) ?
        capture_body(terms, names, NULL, count, subject, NULL, &ranks) : 0;
    free(ranks.slots);
    return wrap_capture(terms, count, body);
}

bool tc_binder_capture_prefixes(TcTerms *terms, const TcTerm *names, uint32_t count,
                                TcTerm *domains, TcTerm *result) {
    if (!terms || (count && !names) || (!domains && !result)) return false;
    /* Check every input before interning any output, which could
     * recycle a missing term number. */
    size_t before = tc_total_nodes(terms);
    if (result && (!*result || *result >= before || tc_node_fast(terms, *result)->kind == TC_RECYCLED_NODE))
        return false;
    if (domains) for (uint32_t i = 0; i < count; ++i)
        if (!domains[i] || domains[i] >= before || tc_node_fast(terms, domains[i])->kind == TC_RECYCLED_NODE)
            return false;
    TcTermMemo ranks = {0};
    bool ok = rank_names(terms, names, count, &ranks);
    if (ok && result && count) {
        *result = capture_body(terms, names, NULL, count, *result, NULL, &ranks);
        ok = *result != 0;
    }
    if (domains) for (uint32_t i = count; ok && i > 1; --i) {
        domains[i-1] = capture_body(terms, names, NULL, i-1, domains[i-1], NULL, &ranks);
        ok = domains[i-1] != 0;
    }
    free(ranks.slots);
    return ok;
}

TcTerm tc_binder_abstract(TcTerms *terms, TcTerm argument, TcTerm subject) {
    return tc_binder_abstract_within(terms, argument, subject, NULL);
}

TcTerm tc_binder_abstract_within(TcTerms *terms, TcTerm argument, TcTerm subject, uint64_t *remaining) {
    if (!terms || !argument || argument >= tc_total_nodes(terms) || !subject || subject >= tc_total_nodes(terms)) return 0;
    TcBinder binder = local_binder(terms);
    TermInfo info;
    bool closed = tc_ground(terms, argument) && information(&binder, argument, &info) &&
                  !info.loose && !(info.flags & HAS_BUILDER);
    free(binder.info_frames);
    return closed ? capture(terms, &argument, NULL, 1, subject, remaining) : 0;
}

/* Each occurrence of F supplies a partial renaming from F's parameters
 * into its enclosing lambdas. Invert the first, then apply the resulting
 * body at every occurrence, including the first. A missing index or a
 * different arity cannot be repaired by binding a caller's variable. */
enum { PATTERN_WIDTH = 32 };  /* current decision limit, not a syntax limit */
typedef struct {
    uint32_t slot, width, index[PATTERN_WIDTH];
} PatternSpine;

static bool pattern_spine(const TcTerms *terms, TcTerm term, uint32_t depth,
                          uint32_t unknowns, PatternSpine *spine) {
    uint32_t length = tc_length(terms, term);
    if (length < 3 || length - 2 > depth || length - 2 > PATTERN_WIDTH ||
        tc_kind(terms, tc_item(terms, term, 0)) != TC_BINDING ||
        tc_binder_tag(terms, term) != TC_BINDER_APPLY) return false;
    TcTerm variable = tc_item(terms, term, 1);
    if (tc_kind(terms, variable) != TC_UNKNOWN || tc_index(terms, variable) >= unknowns) return false;
    spine->slot = tc_index(terms, variable);
    spine->width = length - 2;
    for (uint32_t i = 0; i < spine->width; ++i) {
        TcTerm arg = tc_item(terms, term, i + 2);
        if (tc_length(terms, arg) != 2 || tc_kind(terms, tc_item(terms, arg, 0)) != TC_BINDING ||
            tc_binder_tag(terms, arg) != TC_BINDER_INDEX) return false;
        TcTerm n = tc_item(terms, arg, 1);
        if (tc_kind(terms, n) != TC_INTEGER || (uint64_t)tc_value(terms, n) >= depth) return false;
        spine->index[i] = (uint32_t)tc_value(terms, n);
        for (uint32_t j = 0; j < i; ++j) if (spine->index[j] == spine->index[i]) return false;
    }
    return true;
}

typedef struct { TcTerm pattern, value; uint32_t depth; } PatternEquation;
typedef struct { TcTerm closure; uint32_t width; } PatternAnswer;

static bool reopen(TcBinder *binder, const PatternSpine *spine, TcTerm call, TcTerm closure,
                   TcTerm expected) {
    TcBinderImage images[PATTERN_WIDTH];
    TcTerms *terms = binder->terms;
    for (uint32_t i = 0; i < spine->width; ++i) {
        images[i] = (TcBinderImage){spine->width - 1 - i, tc_item(terms, call, i + 2)};
        closure = tc_item(terms, closure, 1);
    }
    TcTerm actual = 0;
    return tc_binder_substitute_scope(binder, closure, images, spine->width, &actual)
               == TC_DECIDED_ADMITTED && actual == expected;
}

/* At one closed equation, a flexible head may stand for the other
 * applied to a projection of its parameters. Only eliminate a head when
 * the other can express the entire intersection. A new representative
 * would require a separate generality check and a fresh frame slot. */
static bool project_heads(TcTerms *t, TcTerm left, TcTerm right, uint32_t unknowns,
                          TcTerm *values, uint64_t *fuel) {
    uint32_t depth = 0;
    while (tc_length(t, left) == 2 && tc_kind(t, tc_item(t, left, 0)) == TC_BINDING &&
           tc_binder_tag(t, left) == TC_BINDER_LAMBDA) {
        if (tc_length(t, right) != 2 || tc_item(t, left, 0) != tc_item(t, right, 0) ||
            ++depth >= *fuel) return false;
        left = tc_item(t, left, 1);
        right = tc_item(t, right, 1);
    }
    PatternSpine a, b;
    if (!depth || !pattern_spine(t, left, depth, unknowns, &a) ||
        !pattern_spine(t, right, depth, unknowns, &b) || a.slot == b.slot) return false;
    /* At equal widths retain the lower numbered variable, as for the
     * surrounding solver's frame aliases. Both heads are at level zero. */
    bool orient = a.width > b.width || (a.width == b.width && a.slot > b.slot);
    const PatternSpine *from = orient ? &a : &b;
    TcTerm call = orient ? left : right, body = orient ? right : left;
    TcBinderImage inverse[PATTERN_WIDTH];
    TcTerm head = tc_item(t, tc_item(t, call, 2), 0);
    for (uint32_t i = 0; i < from->width; ++i) {
        TcTerm target = index_term(t, head, from->width - 1 - i);
        if (!target) return false;
        inverse[i] = (TcBinderImage){from->index[i], target};
    }
    TcBinder *binder = tc_binder_new(t);
    if (!binder) return false;
    TcTerm closure = 0;
    bool ok = tc_binder_substitute_scope(binder, body, inverse, from->width, &closure)
              == TC_DECIDED_ADMITTED;
    for (uint32_t i = 0; ok && i < from->width; ++i)
        ok = (closure = tc_binding_form(t, TC_BINDER_LAMBDA, &closure, 1)) != 0;
    ok = ok && reopen(binder, from, call, closure, body);
    tc_binder_free(binder);
    if (!ok) return false;
    for (uint32_t i = 0; i < unknowns; ++i)
        if (!tc_unknown(t, i)) return false;
    for (uint32_t i = 0; i < unknowns; ++i)
        values[i] = i == from->slot ? closure : tc_unknown(t, i);
    *fuel -= depth + 1u;
    return true;
}

/* Source work is one unit per equation and one beta step for a
 * previously assigned head. Staging keeps a declined trial invisible,
 * including at a fuel cut in the last child of a constructor. */
bool tc_binder_solve_pattern(TcTerms *t, TcTerm pattern, TcTerm value,
                             uint32_t unknowns, TcTerm *values, uint64_t *fuel) {
    if (!t || t->failed || !pattern || pattern >= tc_total_nodes(t) || !value || value >= tc_total_nodes(t) ||
        !unknowns || !values || !fuel || !*fuel ||
        !(tc_node_fast(t, pattern)->binding & TC_NODE_BINDING) || tc_ground(t, pattern)) return false;
    if (!tc_ground(t, value)) return project_heads(t, pattern, value, unknowns, values, fuel);
    PatternAnswer small[8] = {0};
    PatternAnswer *answers = unknowns <= 8 ? small : calloc(unknowns, sizeof *answers);
    if (!answers) return false;
    TcBinder *binder = NULL;
    PatternEquation local[8], *pending = local;
    size_t capacity = sizeof local / sizeof *local, used = 0;
    uint64_t left = *fuel;
    uint32_t depth = 0;
    bool ok = false;
    for (;;) {
        if (!left) goto done;
        --left;
        TcNode node = *tc_node_fast(t, pattern);
        /* An ordinary field beside a higher-order one has an empty
         * parameter spine. Only a closed value can fill that slot. */
        if (node.kind == TC_UNKNOWN && !depth) {
            uint32_t slot = tc_index(t, pattern);
            TcTerm closed;
            if (slot >= unknowns || tc_closed_value(t, value, &closed, &left) != TC_DECIDED_ADMITTED ||
                closed != value || answers[slot].width ||
                (answers[slot].closure && answers[slot].closure != value)) goto done;
            answers[slot].closure = value;
        } else if (node.kind != TC_EXPRESSION || !node.length || node.ground) goto done;
        else if (tc_kind(t, tc_item(t, pattern, 0)) == TC_BINDING) {
            TcBinderTag tag = tc_binder_tag(t, pattern);
            if (tag == TC_BINDER_LAMBDA) {
                if (node.length != 2 || depth == UINT32_MAX || tc_length(t, value) != 2 ||
                    tc_item(t, value, 0) != tc_item(t, pattern, 0)) goto done;
                pattern = tc_item(t, pattern, 1);
                value = tc_item(t, value, 1);
                ++depth;
                continue;
            }
            PatternSpine spine;
            if (!pattern_spine(t, pattern, depth, unknowns, &spine)) goto done;
            PatternAnswer *answer = &answers[spine.slot];
            if (answer->closure) {
                if (spine.width != answer->width || !left) goto done;
                --left;
            } else {
                answer->width = spine.width;
                answer->closure = capture(t, NULL, spine.index, spine.width, value, NULL);
                if (!answer->closure) goto done;
            }
            if ((!binder && !(binder = tc_binder_new(t))) ||
                !reopen(binder, &spine, pattern, answer->closure, value)) goto done;
        } else {
            if (tc_length(t, value) != node.length || tc_kind(t, tc_item(t, value, 0)) == TC_BINDING ||
                node.length > left || used > SIZE_MAX - node.length) goto done;
            TcTerm pbuf[3];
            const TcTerm *pitems = node_items_ro(t, pattern, &node, pbuf);
            for (uint32_t i = node.length; i; --i) {
                TcTerm a = pitems[i - 1], b = tc_item(t, value, i - 1);
                if (a == b) {
                    /* Do not elide a conversion or text operation. */
                    if (tc_node_fast(t, a)->binding & TC_NODE_BINDING) goto done;
                    --left;
                    continue;
                }
                if (used == capacity) {
                    PatternEquation *items = grow_work(pending == local ? NULL : pending,
                                                        &capacity, used + 1, sizeof *items);
                    if (!items) goto done;
                    if (pending == local) memcpy(items, local, sizeof local);
                    pending = items;
                }
                pending[used++] = (PatternEquation){a, b, depth};
            }
        }
        if (!used) break;
        PatternEquation eq = pending[--used];
        pattern = eq.pattern;
        value = eq.value;
        depth = eq.depth;
    }
    for (uint32_t i = 0; i < unknowns; ++i)
        if (!answers[i].closure && !(answers[i].closure = tc_unknown(t, i))) goto done;
    for (uint32_t i = 0; i < unknowns; ++i) values[i] = answers[i].closure;
    *fuel = left;
    ok = true;
done:
    tc_binder_free(binder);
    if (pending != local) free(pending);
    if (answers != small) free(answers);
    return ok;
}

/* A view below d binders preserves indices below d, reads the next n
 * from the arguments in reverse order, and lowers outer indices by n.
 * On entering an argument it becomes a lift by d, starting at cut zero. */
typedef struct {
    TcTerm code;
    uint32_t cut;
    uint32_t lift;
    bool argument;
} ImageView;

typedef struct {
    ImageView left, right;
} ImagePair;

static bool view_variable(TcBinder *binder, const TcBinderInstance *image,
                          ImageView *view, TcTerm *head, uint64_t *index) {
    TcTerms *terms = binder->terms;
    *head = 0;
    for (;;) {
        TcTerm code = view->code;
        if (!code || code >= tc_total_nodes(terms) || tc_node_fast(terms, code)->kind == TC_RECYCLED_NODE)
            return false;
        if (tc_binder_tag(terms, code) != TC_BINDER_INDEX) return true;
        const TcNode *node = tc_node_fast(terms, code);
        if (node->length != 2u) return false;
        TcTerm cbuf[3];
        const TcTerm *citems = node_items_ro(terms, code, node, cbuf);
        TcTerm digit = citems[1];
        if (tc_node_fast(terms, digit)->kind != TC_INTEGER) return false;
        uint64_t i = (uint64_t)tc_node_fast(terms, digit)->value;
        if (i > UINT32_MAX) return false;
        if (i >= view->cut) {
            uint32_t slot = (uint32_t)i - view->cut;
            if (view->argument) i += view->lift;
            else if (slot < image->count) {
                TcTerm value = image->arguments[image->count-1-slot];
                *view = (ImageView){value, 0, view->cut, true};
                continue;
            } else i -= image->count;
        }
        *head = citems[0];
        *index = i;
        return i <= UINT32_MAX;
    }
}

static bool fixed_view(TcBinder *binder, const TcBinderInstance *image, ImageView view) {
    if (view.argument ? !view.lift : !image->count) return true;
    TermInfo info;
    return information(binder, view.code, &info) && info.loose <= view.cut;
}

static inline __attribute__((always_inline)) bool
view_place_variable(TcBinder *binder, const TcBinderPlace *place,
                    ImageView *view, TcTerm *head, uint64_t *index) {
    TcTerms *terms = binder->terms;
    size_t total = tc_total_nodes(terms);
    *head = 0;
    for (;;) {
        TcTerm code = view->code;
        if (!code || code >= total) return false;
        const TcNode *node = tc_node_fast(terms, code);
        if (node->kind == TC_RECYCLED_NODE) return false;
        unsigned fl = node->binder_flags;
        uint64_t i;
        TcTerm lbl;
        if (fl & INFO_KNOWN) {
            if ((fl & EDIT_MASK) != EDIT_INDEX) return true;
            if (node->length != 2u) return false;
            i = ((fl & RANGE_HIGH) ? (UINT64_C(1) << 32) : (uint64_t)node->loose) - 1u;
            lbl = tc_expression_label(node->value);
        } else {
            if (node->kind != TC_EXPRESSION || !node->length) return true;
            lbl = tc_expression_label(node->value);
            const TcNode *hn = tc_node_fast(terms, lbl);
            if (hn->kind != TC_BINDING || hn->value != TC_BINDER_INDEX) return true;
            if (node->length != 2u) return false;
            TcTerm digit = (node->head & TC_INLINE_FLAG)
                ? (node->start & ~TC_INLINE_HEAD_SYM)
                : tc_read_item(tc_owner(terms, code), (size_t)node->start + 1u);
            if (tc_node_fast(terms, digit)->kind != TC_INTEGER) return false;
            i = (uint64_t)tc_node_fast(terms, digit)->value;
            if (i > UINT32_MAX) return false;
        }
        if (i >= view->cut) {
            if (view->argument) {
                i += view->lift;
            } else {
                uint32_t slot = (uint32_t)i - view->cut;
                if (slot < place->count) {
                    if (view->cut > UINT32_MAX - view->lift) return false;
                    TcTerm value = place->arguments[place->count - 1u - slot];
                    *view = (ImageView){value, 0, view->cut + view->lift, true};
                    continue;
                }
                i = (i - place->count) + view->lift;
            }
        }
        *head = lbl;
        *index = i;
        return i <= UINT32_MAX;
    }
}

static inline bool fixed_place_view(TcBinder *binder, const TcBinderPlace *place, ImageView view) {
    if (view.argument ? !view.lift : (!place->count && !view.lift)) return true;
    const TcNode *n = tc_node_fast(binder->terms, view.code);
    if (n->binder_flags & INFO_KNOWN)
        return !(n->binder_flags & RANGE_HIGH) && n->loose <= view.cut;
    TermInfo info;
    return information(binder, view.code, &info) && info.loose <= view.cut;
}

static inline bool valid_live_node(const TcTerms *terms, size_t total, TcTerm t) {
    return t && t < total && tc_node_fast(terms, t)->kind != TC_RECYCLED_NODE;
}

static inline bool node_is_known_non_index(const TcNode *node) {
    return (node->binder_flags & INFO_KNOWN) &&
           (node->binder_flags & EDIT_MASK) != EDIT_INDEX;
}

typedef struct {
    TcTerm xc, yc;
    uint32_t xcut, ycut, xlift, ylift;
    uint8_t flags;
} PlaceSeenEntry;

static inline bool valid_place_args(const TcTerms *terms, size_t total,
                                    const TcBinderPlace *a, const TcBinderPlace *b) {
    for (uint32_t j = 0; j < a->count; ++j)
        if (!valid_live_node(terms, total, a->arguments[j])) return false;
    if (b->count && (b->arguments != a->arguments || b->count != a->count)) {
        for (uint32_t j = 0; j < b->count; ++j)
            if (!valid_live_node(terms, total, b->arguments[j])) return false;
    }
    return true;
}

static inline __attribute__((always_inline)) bool
places_agree_core(TcBinder *binder, TcBinderPlace a, TcBinderPlace b, bool validate_args) {
    enum { STACK_CAP = 64, LIMIT = 256, SEEN_SLOTS = 128, SEEN_MASK = SEEN_SLOTS - 1 };
    if (!binder || !a.body || !b.body ||
        (a.count && !a.arguments) || (b.count && !b.arguments))
        return false;
    TcTerms *terms = binder->terms;
    size_t total = tc_total_nodes(terms);
    if (validate_args &&
        (!valid_live_node(terms, total, a.body) ||
         !valid_live_node(terms, total, b.body)))
        return false;
    bool same_env = a.count == b.count && (!a.count || a.arguments == b.arguments);
    /* Fast identical-closure shortcut (still verifies all arguments if requested). */
    if (a.body == b.body && a.cut == b.cut && a.lift == b.lift && same_env)
        return !validate_args || valid_place_args(terms, total, &a, &b);
    ImagePair stack[STACK_CAP];
    PlaceSeenEntry seen[SEEN_SLOTS];
    uint64_t seen_mask[2] = {0u, 0u};
    ImageView x = {a.body, a.cut, a.lift, false};
    ImageView y = {b.body, b.cut, b.lift, false};
    unsigned size = 0, visited = 0, remaining = LIMIT;
    bool branched = false;
    for (;;) {
        if (!remaining--) return false;
        if (x.code == y.code && x.lift == y.lift) {
            bool x_free = x.argument || !a.count;
            bool y_free = y.argument || !b.count;
            if ((x_free && y_free && (!x.lift || x.cut == y.cut)) ||
                (x.cut == y.cut && x.argument == y.argument && same_env))
                goto pop_next;
        }
        const TcNode *u = tc_node_fast(terms, x.code);
        if (x.code == y.code &&
            (u->binder_flags & (INFO_KNOWN | RANGE_HIGH)) == INFO_KNOWN && !u->loose)
            goto pop_next;
        const TcNode *v = tc_node_fast(terms, y.code);
        TcTerm left = 0, right = 0;
        uint64_t i = 0, j = 0;
        if (!node_is_known_non_index(u)) {
            if (!view_place_variable(binder, &a, &x, &left, &i)) return false;
            u = tc_node_fast(terms, x.code);
        }
        if (!node_is_known_non_index(v)) {
            if (!view_place_variable(binder, &b, &y, &right, &j)) return false;
            v = tc_node_fast(terms, y.code);
        }
        if (left || right) {
            if (left != right || i != j) return false;
            goto pop_next;
        }
        if (x.code == y.code && fixed_place_view(binder, &a, x) &&
            fixed_place_view(binder, &b, y))
            goto pop_next;
        if (u->kind != TC_EXPRESSION || v->kind != TC_EXPRESSION ||
            u->length != v->length || !u->length)
            return false;
        /* Zero-init bitmask-guarded 2-probe DAG memo activates on branching traversals,
         * preventing exponential re-walks on shared dependent type sub-DAGs without
         * paying any hashing or memset cost on unbranched linear chains. */
        if (branched && ++visited >= 8u) {
            uint8_t fl = (uint8_t)((x.argument ? 1u : 0u) | (y.argument ? 2u : 0u));
            uint64_t h = ((uint64_t)x.code * UINT64_C(0x9e3779b97f4a7c15)) ^
                         ((uint64_t)y.code * UINT64_C(0xbf58476d1ce4e5b9)) ^
                         ((uint64_t)x.cut << 17) ^ ((uint64_t)y.cut << 9) ^
                         ((uint64_t)x.lift << 3) ^ (uint64_t)y.lift ^ (uint64_t)fl;
            unsigned s0 = (unsigned)((h ^ (h >> 32)) & SEEN_MASK);
            unsigned s1 = (s0 + 1u) & SEEN_MASK;
            uint64_t m0 = UINT64_C(1) << (s0 & 63u), m1 = UINT64_C(1) << (s1 & 63u);
            unsigned w0 = s0 >> 6, w1 = s1 >> 6;
            PlaceSeenEntry *e0 = seen + s0, *e1 = seen + s1;
            if (((seen_mask[w0] & m0) && e0->flags == fl && e0->xc == x.code && e0->yc == y.code &&
                 e0->xcut == x.cut && e0->ycut == y.cut &&
                 e0->xlift == x.lift && e0->ylift == y.lift) ||
                ((seen_mask[w1] & m1) && e1->flags == fl && e1->xc == x.code && e1->yc == y.code &&
                 e1->xcut == x.cut && e1->ycut == y.cut &&
                 e1->xlift == x.lift && e1->ylift == y.lift))
                goto pop_next;
            if (!(seen_mask[w0] & m0)) {
                seen_mask[w0] |= m0;
                *e0 = (PlaceSeenEntry){x.code, y.code, x.cut, y.cut, x.lift, y.lift, fl};
            } else if (!(seen_mask[w1] & m1)) {
                seen_mask[w1] |= m1;
                *e1 = (PlaceSeenEntry){x.code, y.code, x.cut, y.cut, x.lift, y.lift, fl};
            } else {
                *e0 = (PlaceSeenEntry){x.code, y.code, x.cut, y.cut, x.lift, y.lift, fl};
            }
        }
        if ((u->head & TC_INLINE_FLAG) && (v->head & TC_INLINE_FLAG) &&
            !((u->ground | v->ground) & TC_NODE_NUMBER)) {
            bool fast_inline = false;
            bool is_lam = false;
            if ((u->binder_flags & INFO_KNOWN) && (v->binder_flags & INFO_KNOWN)) {
                unsigned ush = u->binder_flags & EDIT_MASK;
                unsigned vsh = v->binder_flags & EDIT_MASK;
                if (!ush || ush != vsh || ush == EDIT_INDEX) return false;
                if (ush != EDIT_DYNAMIC) {
                    if (tc_expression_label(u->value) != tc_expression_label(v->value))
                        return false;
                    is_lam = (ush == EDIT_LAMBDA);
                    fast_inline = true;
                }
            } else {
                TcTerm ul = tc_expression_label(u->value);
                TcTerm vl = tc_expression_label(v->value);
                const TcNode *uh = tc_node_fast(terms, ul);
                const TcNode *vh = tc_node_fast(terms, vl);
                if (uh->kind != TC_EXPRESSION && vh->kind != TC_EXPRESSION) {
                    if (ul != vl) return false;
                    is_lam = (uh->kind == TC_BINDING && uh->value == TC_BINDER_LAMBDA);
                    fast_inline = true;
                }
            }
            if (fast_inline) {
                if (is_lam) {
                    if (x.cut == UINT32_MAX || y.cut == UINT32_MAX) return false;
                    ++x.cut;
                    ++y.cut;
                }
                bool same_view = x.lift == y.lift &&
                    (((x.argument || !a.count) && (y.argument || !b.count) && (!x.lift || x.cut == y.cut)) ||
                     (x.cut == y.cut && x.argument == y.argument && same_env));
                uint32_t len = u->length;
                if (len == 3u) {
                    TcTerm x2 = u->head & ~TC_INLINE_FLAG;
                    TcTerm y2 = v->head & ~TC_INLINE_FLAG;
                    TcTerm x1 = u->start & ~TC_INLINE_HEAD_SYM;
                    TcTerm y1 = v->start & ~TC_INLINE_HEAD_SYM;
                    bool need2 = x2 != y2 || (!same_view && !node_is_closed(terms, x2));
                    bool need1 = x1 != y1 || (!same_view && !node_is_closed(terms, x1));
                    if (need1 && need2) {
                        if (size == STACK_CAP) return false;
                        ImageView nx = x, ny = y;
                        nx.code = x2; ny.code = y2;
                        stack[size++] = (ImagePair){nx, ny};
                        branched = true;
                        x.code = x1; y.code = y1;
                        continue;
                    }
                    if (need2) { x.code = x2; y.code = y2; continue; }
                    if (need1) { x.code = x1; y.code = y1; continue; }
                    goto pop_next;
                }
                if (len == 2u) {
                    TcTerm x1 = u->start & ~TC_INLINE_HEAD_SYM;
                    TcTerm y1 = v->start & ~TC_INLINE_HEAD_SYM;
                    if (x1 != y1 || (!same_view && !node_is_closed(terms, x1))) {
                        x.code = x1; y.code = y1;
                        continue;
                    }
                }
                goto pop_next;
            }
        }
        TcTerm half_x[3], half_y[3];
        const TcTerm *xs = items_of(terms, x.code, half_x), *ys = items_of(terms, y.code, half_y);
        bool is_lam = false;
        unsigned head = 0u;
        if (!((u->ground | v->ground) & TC_NODE_NUMBER) &&
            (u->binder_flags & INFO_KNOWN) && (v->binder_flags & INFO_KNOWN)) {
            unsigned ush = u->binder_flags & EDIT_MASK;
            unsigned vsh = v->binder_flags & EDIT_MASK;
            if (!ush || ush != vsh || ush == EDIT_INDEX) return false;
            if (ush != EDIT_DYNAMIC) {
                if (xs[0] != ys[0]) return false;
                is_lam = (ush == EDIT_LAMBDA);
                head = 1u;
            }
        } else {
            TcBinderTag op = tc_binder_tag(terms, x.code);
            if (op != tc_binder_tag(terms, y.code)) return false;
            bool u_rigid = op != TC_SYNTAX || tc_node_head_sym(u) ||
                           tc_node_fast(terms, xs[0])->kind != TC_EXPRESSION;
            bool v_rigid = op != TC_SYNTAX || tc_node_head_sym(v) ||
                           tc_node_fast(terms, ys[0])->kind != TC_EXPRESSION;
            head = (u_rigid && v_rigid) ? 1u : 0u;
            if (head && xs[0] != ys[0]) return false;
            is_lam = (op == TC_BINDER_LAMBDA);
        }
        if (is_lam) {
            if (x.cut == UINT32_MAX || y.cut == UINT32_MAX) return false;
            ++x.cut;
            ++y.cut;
        }
        bool same_view = x.lift == y.lift &&
            (((x.argument || !a.count) && (y.argument || !b.count) && (!x.lift || x.cut == y.cut)) ||
             (x.cut == y.cut && x.argument == y.argument && same_env));
        bool have_first = false;
        TcTerm first_x = 0, first_y = 0;
        for (uint32_t k = u->length; k-- > head;) {
            TcTerm xk = xs[k], yk = ys[k];
            if (xk == yk && (same_view || node_is_closed(terms, xk))) continue;
            if (!have_first) {
                first_x = xk;
                first_y = yk;
                have_first = true;
            } else {
                if (size == STACK_CAP) return false;
                ImageView nx = x, ny = y;
                nx.code = first_x; ny.code = first_y;
                stack[size++] = (ImagePair){nx, ny};
                branched = true;
                first_x = xk;
                first_y = yk;
            }
        }
        if (have_first) {
            x.code = first_x;
            y.code = first_y;
            continue;
        }
    pop_next:
        if (!size) return !validate_args || valid_place_args(terms, total, &a, &b);
        ImagePair next = stack[--size];
        x = next.left;
        y = next.right;
    }
}

static __attribute__((noinline)) bool
places_agree_walk_live(TcBinder *binder, TcBinderPlace a, TcBinderPlace b) {
    return places_agree_core(binder, a, b, false);
}

bool tc_binder_places_agree(TcBinder *binder, TcBinderPlace a, TcBinderPlace b) {
    return places_agree_core(binder, a, b, true);
}

/* Do two bodies agree with these values in them? The usual question, in which
 * nothing is shifted and every value is closed. A term has one number, so two
 * parts that are written out, or that read no value, agree when they are the
 * same. Zero for no, one for yes, and two when the general walk has to decide. */
typedef struct { TcTerm a, b; uint32_t cut; bool a_done, b_done; } AgreeWait;

static unsigned values_agree(const TcTerms *t, const TcBinderPlace *p, const TcBinderPlace *q) {
    enum { STACK = 64, LIMIT = 256 };
    AgreeWait wait[STACK];
    unsigned size = 0, left = LIMIT;
    TcTerm a = p->body, b = q->body;
    uint32_t cut = 0;
    bool a_done = !p->count, b_done = !q->count;
    for (;;) {
        if (!left--) return 2;
        const TcNode *u = tc_node_fast(t, a), *v = tc_node_fast(t, b);
        if ((u->binder_flags & v->binder_flags & INFO_KNOWN) == 0 ||
            ((u->binder_flags | v->binder_flags) & RANGE_HIGH)) return 2;
        if (!a_done) {
            if (u->loose <= cut) a_done = true;
            else if ((u->binder_flags & EDIT_MASK) == EDIT_INDEX) {
                uint32_t slot = u->loose - 1 - cut;
                if (slot >= p->count) return 2;
                a = p->arguments[p->count - 1 - slot];
                if (cut && !node_is_closed(t, a)) return 2;
                a_done = true;
                u = tc_node_fast(t, a);
            }
        }
        if (!b_done) {
            if (v->loose <= cut) b_done = true;
            else if ((v->binder_flags & EDIT_MASK) == EDIT_INDEX) {
                uint32_t slot = v->loose - 1 - cut;
                if (slot >= q->count) return 2;
                b = q->arguments[q->count - 1 - slot];
                if (cut && !node_is_closed(t, b)) return 2;
                b_done = true;
                v = tc_node_fast(t, b);
            }
        }
        if (a_done & b_done) {
            if (a != b) return 0;
        } else {
            unsigned shape = u->binder_flags & EDIT_MASK, other = v->binder_flags & EDIT_MASK;
            /* A value can come to stand at a head that is not fixed. */
            if (!shape || !other || shape == EDIT_DYNAMIC || other == EDIT_DYNAMIC || shape == EDIT_INDEX) return 2;
            if (u->kind != TC_EXPRESSION || v->kind != TC_EXPRESSION || u->length != v->length ||
                tc_expression_label(u->value) != tc_expression_label(v->value)) return 0;
            if (shape != other || !(u->head & v->head & TC_INLINE_FLAG)) return 2;
            cut += shape == EDIT_LAMBDA;
            if (u->length == 3) {
                if (size == STACK) return 2;
                wait[size++] = (AgreeWait){u->head & ~TC_INLINE_FLAG, v->head & ~TC_INLINE_FLAG, cut, a_done, b_done};
            }
            a = u->start & ~TC_INLINE_HEAD_SYM; b = v->start & ~TC_INLINE_HEAD_SYM;
            continue;
        }
        if (!size) return 1;
        AgreeWait next = wait[--size];
        a = next.a; b = next.b; cut = next.cut; a_done = next.a_done; b_done = next.b_done;
    }
}

bool tc_binder_places_agree_live(TcBinder *binder, TcBinderPlace a, TcBinderPlace b) {
    if (!binder || !a.body || !b.body ||
        (a.count && !a.arguments) || (b.count && !b.arguments))
        return false;
    if (a.body == b.body) {
        if (a.cut == b.cut && a.lift == b.lift && a.count == b.count &&
            (!a.count || a.arguments == b.arguments))
            return true;
        if (node_is_closed(binder->terms, a.body)) return true;
    }
    if (!(a.lift | b.lift | a.cut | b.cut)) {
        unsigned answer = values_agree(binder->terms, &a, &b);
        if (answer != 2) return answer;
    }
    return places_agree_walk_live(binder, a, b);
}

static TcTerm readback_row(TcBinder *binder, TcTerm body, const TcTerm *args, uint32_t count,
                           TcTerm candidate);

TcTerm tc_binder_materialize_place(TcBinder *binder, TcBinderPlace place) {
    if (!binder || !place.body || (place.count && !place.arguments)) return 0;
    TcTerms *terms = binder->terms;
    size_t total = tc_total_nodes(terms);
    if (place.body >= total || tc_node_fast(terms, place.body)->kind == TC_RECYCLED_NODE) return 0;
    TcTerm t = place.body;
    if (place.count) {
        for (uint32_t j = 0; j < place.count; ++j) if (!place.arguments[j]) return 0;
    }
    if (!place.count && !place.lift) return t;
    {
        const TcNode *n = tc_node_fast(terms, t);
        if ((n->binder_flags & (INFO_KNOWN | RANGE_HIGH)) == INFO_KNOWN && n->loose <= place.cut)
            return t;
    }
    if (place.count) {
        if (!place.cut) {
            t = readback_row(binder, t, place.arguments, place.count, 0);
        } else {
            BinderEdit edit = {.binder = binder, .arguments = place.arguments,
                               .images = place.count, .scoped = true};
            t = edit_term(&edit, t, place.cut);
        }
        if (!t) return 0;
    }
    if (place.lift && !node_is_closed(terms, t)) {
        if (!place.cut) {
            t = tc_binder_shift(binder, t, place.lift);
        } else {
            BinderEdit edit = {.binder = binder, .amount = place.lift};
            t = edit_term(&edit, t, place.cut);
        }
    }
    return t;
}

/* Confirm agreement without interning either image. A failed trial
 * proves nothing. In particular a pair beyond the work bound goes
 * back to ordinary simultaneous substitution, including in replay. */
bool tc_binder_images_agree(TcBinder *binder, TcBinderInstance a, TcBinderInstance b) {
    enum { LIMIT = 32 };
    if (!binder || !a.body || !b.body ||
        (a.count && !a.arguments) || (b.count && !b.arguments)) return false;
    TcTerms *terms = binder->terms;
    size_t total = tc_total_nodes(terms);
    for (unsigned j = 0; j < a.count; ++j)
        if (!a.arguments[j] || a.arguments[j] >= total ||
            tc_node_fast(terms, a.arguments[j])->kind == TC_RECYCLED_NODE) return false;
    for (unsigned j = 0; j < b.count; ++j)
        if (!b.arguments[j] || b.arguments[j] >= total ||
            tc_node_fast(terms, b.arguments[j])->kind == TC_RECYCLED_NODE) return false;
    ImagePair stack[LIMIT];
    stack[0] = (ImagePair){{a.body,0,0,false}, {b.body,0,0,false}};
    unsigned size = 1, remaining = LIMIT;
    while (size) {
        if (!remaining--) return false;
        ImagePair pair = stack[--size];
        ImageView x = pair.left, y = pair.right;
        TcTerm left, right;
        uint64_t i = 0, j = 0;
        if (!view_variable(binder, &a, &x, &left, &i) ||
            !view_variable(binder, &b, &y, &right, &j)) return false;
        if (left || right) {
            if (left != right || i != j) return false;
            continue;
        }
        if (x.code == y.code && fixed_view(binder, &a, x) && fixed_view(binder, &b, y))
            continue;
        const TcNode *u = tc_node_fast(terms, x.code), *v = tc_node_fast(terms, y.code);
        if (u->kind != TC_EXPRESSION || v->kind != TC_EXPRESSION ||
            u->length != v->length || !u->length) return false;
        TcBinderTag op = tc_binder_tag(terms, x.code);
        if (op != tc_binder_tag(terms, y.code)) return false;
        unsigned head = op != TC_SYNTAX || tc_node_head_sym(u) ? 1u : 0u;
        if ((op != TC_SYNTAX || tc_node_head_sym(v) ? 1u : 0u) != head) return false;
        TcTerm half_x[3], half_y[3];
        const TcTerm *xs = items_of(terms, x.code, half_x), *ys = items_of(terms, y.code, half_y);
        if (head && xs[0] != ys[0]) return false;
        if (u->length - head > LIMIT - size) return false;
        if (op == TC_BINDER_LAMBDA) { ++x.cut; ++y.cut; }
        for (uint32_t k = head; k < u->length; ++k) {
            /* At the outer level an index in the body names exactly
             * its argument. Check it against a known child directly. */
            if (a.count && !b.count && !x.cut && !x.argument &&
                tc_binder_tag(terms, xs[k]) == TC_BINDER_INDEX) {
                const TcNode *var = tc_node_fast(terms, xs[k]);
                if (var->length != 2u) return false;
                TcTerm digit = node_item_fast(terms, xs[k], var, 1);
                if (tc_node_fast(terms, digit)->kind != TC_INTEGER) return false;
                uint64_t slot = (uint64_t)tc_node_fast(terms, digit)->value;
                if (slot < a.count) {
                    if (!remaining-- || a.arguments[a.count-1-slot] != ys[k]) return false;
                    continue;
                }
            }
            x.code = xs[k]; y.code = ys[k];
            stack[size++] = (ImagePair){x,y};
        }
    }
    return true;
}

TcTerm tc_binder_substitute(TcBinder *binder, TcTerm body, TcTerm argument) {
    if (!argument || !body) return 0;
    TcTerms *terms = binder->terms;
    if (node_is_closed(terms, body)) return body;
    const TcNode *node = tc_node_fast(terms, body);
    if (node->length == 2 && tc_binder_tag(terms, body) == TC_BINDER_INDEX) {
        TcTerm item = node_item_fast(terms, body, node, 1);
        const TcNode *digit = tc_node_fast(terms, item);
        if (digit->kind == TC_INTEGER && digit->value == 0) return argument;
    }
    if (!(node->binder_flags & INFO_KNOWN)) {
        TermInfo info;
        if (!information(binder, body, &info)) return 0;
        if (!info.loose) return body;
    }
    EditEntry *cached = edit_slot(binder, &binder->substitutions, &binder->substitutions_guard, body, argument);
    if (cached && stripe_live(&binder->substitutions_guard, (size_t)(cached - binder->substitutions), binder->epoch) &&
        cached->body == body && cached->parameter == argument && cached->result) return cached->result;
    BinderEdit edit = {.binder = binder, .replacement = argument};
    TcTerm result = edit_term(&edit, body, 0);
    if (result && cached) {
        stripe_prepare_write(&binder->substitutions_guard, binder->substitutions, sizeof *binder->substitutions,
                             (size_t)(cached - binder->substitutions), binder->epoch);
        *cached = (EditEntry){body, argument, result};
    }
    return result;
}

TcTerm tc_open_abstraction(TcTerms *terms, TcTerm abstraction, TcTerm argument) {
    if (tc_binder_tag(terms, abstraction) != TC_BINDER_LAMBDA) return 0;
    TcBinder *binder = tc_binder_new(terms);
    if (!binder) { terms->failed = true; return 0; }
    TcTerm result = tc_binder_substitute(binder, tc_item(terms, abstraction, 1), argument);
    tc_binder_free(binder);
    return result;
}

TcTerm tc_binder_substitute_at(TcBinder *binder, TcTerm body, uint32_t index, TcTerm argument) {
    if (!index || !argument) return tc_binder_substitute(binder, body, argument);
    BinderEdit edit = {.binder = binder, .replacement = argument};
    return edit_term(&edit, body, index);
}

/* Fast zero-allocation structural check of body[args[0..count-1]] == candidate.
 * Delegates to the shared TcBinderPlace agreement engine. */
static bool images_agree_candidate(TcBinder *binder, TcTerm body,
                                   const TcTerm *args, uint32_t count,
                                   TcTerm candidate) {
    TcTerms *terms = binder->terms;
    if (terms->norm_count || !valid_live_node(terms, tc_total_nodes(terms), candidate)) return false;
    return tc_binder_places_agree_live(binder,
                                       (TcBinderPlace){body, args, count, 0, 0},
                                       (TcBinderPlace){candidate, NULL, 0, 0, 0});
}

/* The body and every entry of this nonempty row have already
 * passed their caller's validation. */
static TcTerm readback_row(TcBinder *binder, TcTerm body, const TcTerm *args, uint32_t count,
                           TcTerm candidate) {
    /* These reads need no traversal and cannot evict a substitution. */
    const TcNode *node = tc_node_fast(binder->terms, body);
    /* Index zero denotes the last argument. If every loose index is
     * covered, earlier arguments cannot affect a substitution or a shift. */
    if (node->binder_flags & INFO_KNOWN) {
        uint64_t loose = saved_info(node).loose;
        if (!loose) return body;
        if (loose < count) {
            args += count - loose;
            count = (uint32_t)loose;
        }
    }
    if (node->length == 2 && tc_binder_tag(binder->terms, body) == TC_BINDER_INDEX) {
        TcTerm item = node_item_fast(binder->terms, body, node, 1);
        const TcNode *digit = tc_node_fast(binder->terms, item);
        if (digit->kind != TC_INTEGER || (uint64_t)digit->value > UINT32_MAX) return 0;
        uint64_t index = (uint64_t)digit->value;
        if (index < count) return args[count - 1 - index];
    }
    if (count == 1) {
        if (!(loose_slots(node) & 1u)) {
            EditEntry *ce = edit_slot(binder, &binder->substitutions, &binder->substitutions_guard, body, 0);
            if (ce && stripe_live(&binder->substitutions_guard, (size_t)(ce - binder->substitutions), binder->epoch) &&
                ce->body == body && ce->parameter == 0 && ce->result)
                return ce->result;
            TcTerm r = (candidate && images_agree_candidate(binder, body, args, 1, candidate))
                ? candidate : tc_binder_substitute(binder, body, args[0]);
            if (r && ce) {
                stripe_prepare_write(&binder->substitutions_guard, binder->substitutions, sizeof *binder->substitutions,
                                     (size_t)(ce - binder->substitutions), binder->epoch);
                *ce = (EditEntry){body, 0, r};
            }
            return r;
        }
        if (candidate) {
            EditEntry *ce = edit_slot(binder, &binder->substitutions, &binder->substitutions_guard, body, args[0]);
            if (ce && stripe_live(&binder->substitutions_guard, (size_t)(ce - binder->substitutions), binder->epoch) &&
                ce->body == body && ce->parameter == args[0] && ce->result)
                return ce->result;
            if (images_agree_candidate(binder, body, args, 1, candidate)) {
                if (ce) {
                    stripe_prepare_write(&binder->substitutions_guard, binder->substitutions, sizeof *binder->substitutions,
                                         (size_t)(ce - binder->substitutions), binder->epoch);
                    *ce = (EditEntry){body, args[0], candidate};
                }
                return candidate;
            }
        }
        return tc_binder_substitute(binder, body, args[0]);
    }
    TcTerm packed_buf[32];
    const TcTerm *key_args = args;
    uint32_t key_len = count;
    uint32_t key_hash = count * 0x9e3779b9u;
    if (count <= 32 && has_slot_summary(node)) {
        uint32_t live = (count == 32 ? 0xFFFFFFFFu : ((UINT32_C(1) << count) - 1u)) & loose_slots(node);
        key_len = 0;
        for (uint32_t m = live; m; m &= m - 1) {
            unsigned bit = (unsigned)__builtin_ctz(m);
            TcTerm v = args[count - 1 - bit];
            packed_buf[key_len++] = v;
            key_hash = (key_hash ^ v) * 0x85ebca6bu;
        }
        key_args = packed_buf;
    } else {
        key_hash ^= args[count-1] ^ (args[0] * 0x9e3779b9u) ^ (args[count/2] * 0x85ebca6bu);
    }
    InstanceEntry *cached = NULL;
    WideEntry *wide = NULL;
    uint32_t cache_slot = 0;
    if (key_len <= SHORT_SPINE) {
        cache_slot = edit_index(binder, body, key_hash);
        if (!binder->instances)
            alloc_guarded_table((void **)&binder->instances, &binder->instances_guard,
                                (size_t)binder->edit_mask + 1u, sizeof *binder->instances);
        if (binder->instances) {
            cached = binder->instances + cache_slot;
            if (stripe_live(&binder->instances_guard, cache_slot, binder->epoch) &&
                cached->body == body && cached->count == count &&
                cached->packed == key_len &&
                (!key_len || !memcmp(cached->args, key_args, key_len * sizeof(*key_args))))
                return cached->result;
        }
    } else if (key_len <= WIDE_ARGS) {
        cache_slot = edit_hash(binder, body, key_hash) & (WIDE_SLOTS - 1u);
        if (!binder->wide) {
            WideCache *wc = calloc(1, sizeof *wc);
            if (wc) {
                if (!stripe_init(&wc->guard, WIDE_SLOTS)) free(wc);
                else { wc->wide_epoch = 1; binder->wide = wc; }
            }
        }
        if (binder->wide) {
            wide = binder->wide->entries + cache_slot;
            if (stripe_live(&binder->wide->guard, cache_slot, binder->wide->wide_epoch) &&
                wide->body == body && wide->count == count && wide->packed == key_len &&
                !memcmp(binder->wide->arguments + wide->start, key_args, key_len * sizeof(*key_args)))
                return wide->result;
        }
    }
    TcTerm result = 0;
    if (candidate && images_agree_candidate(binder, body, args, count, candidate))
        result = candidate;
    else {
        BinderEdit edit = {.binder=binder, .arguments=args, .images=count, .scoped=true};
        result = edit_term(&edit, body, 0);
    }
    if (result && cached) {
        stripe_prepare_write(&binder->instances_guard, binder->instances, sizeof *binder->instances,
                             cache_slot, binder->epoch);
        cached->body = body;
        cached->count = count;
        cached->packed = key_len;
        cached->result = result;
        if (key_len) memcpy(cached->args, key_args, key_len * sizeof(*key_args));
    } else if (result && wide) {
        WideCache *cache = binder->wide;
        if (cache->used > WIDE_ARGS - key_len) bump_wide_epoch(cache);
        stripe_prepare_write(&cache->guard, cache->entries, sizeof *cache->entries,
                             cache_slot, cache->wide_epoch);
        *wide = (WideEntry){body, result, cache->used, count, key_len};
        memcpy(cache->arguments + cache->used, key_args, key_len * sizeof(*key_args));
        cache->used += key_len;
    }
    return result;
}

static inline TcTerm readback(TcBinder *binder, TcTerm body, const TcTerm *args, uint32_t count,
                              TcTerm candidate) {
    if (!count) return body;
    if (!args || !body) return 0;
    for (uint32_t j = 0; j < count; ++j) if (!args[j]) return 0;
    return readback_row(binder, body, args, count, candidate);
}

TcTerm tc_binder_instantiate(TcBinder *binder, TcTerm body, const TcTerm *args, uint32_t count) {
    return readback(binder, body, args, count, 0);
}

TcTerm tc_binder_instantiate_live(TcBinder *binder, TcTerm body, const TcTerm *args, uint32_t count) {
    if (!count) return body;
    if (!args || !body) return 0;
    return readback_row(binder, body, args, count, 0);
}

/* At most 64 earlier bindings can participate. A bit in a term's
 * modulo-32 summary may cover several positions, so an alias only adds
 * work. It never allows a live slot to be skipped. A null output still
 * checks the term when every argument is already concrete. */
static bool need_bindings(TcBinder *binder, const TcDelayedBinding *env,
                          TcDelayedTerm term, uint64_t *needed) {
    if (!term.scope) return true;
    TermInfo info;
    if (!information(binder, term.code, &info)) return false;
    if (!needed || !info.loose) return true;
    unsigned n = 0;
    for (unsigned i = term.scope; i && n < info.loose; i = env[i-1].outer, ++n) {
        if (info.slots & (UINT32_C(1) << (n & 31))) *needed |= UINT64_C(1) << (i-1);
    }
    return true;
}

static TcTerm read_binding(TcBinder *binder, const TcDelayedBinding *env,
                           const TcTerm *values, TcDelayedTerm term) {
    if (!term.scope) return term.code;
    const TcNode *node = tc_node_fast(binder->terms, term.code);
    unsigned limit = 64;
    if ((node->binder_flags & (INFO_KNOWN | RANGE_HIGH)) == INFO_KNOWN) {
        limit = node->loose;
        if (!limit) return term.code;
    }
    TcTerm args[64];
    unsigned n = 0;
    if ((node->binder_flags & EDIT_MASK) == EDIT_INDEX && node->length == 2) {
        TcTerm digit = node_item_fast(binder->terms, term.code, node, 1);
        uint64_t ix = (uint64_t)tc_node_fast(binder->terms, digit)->value;
        unsigned scope = term.scope;
        while (scope && ix) { scope = env[scope-1].outer; --ix; }
        if (scope) return values[scope-1];
    }
    /* Retain every position through the last possible loose index.
     * A shorter actual chain still lowers outer references by its
     * true length. Skipped holes never change the displacement. */
    for (unsigned i = term.scope; i && n < limit; i = env[i-1].outer)
        args[63 - n++] = values[i-1];
    return readback_row(binder, term.code, args + 64 - n, n, 0);
}

static bool valid_delayed(const TcTerms *terms, TcDelayedTerm term, unsigned count) {
    return term.code && term.code < tc_total_nodes(terms) && tc_node_fast(terms, term.code)->kind != TC_RECYCLED_NODE &&
           term.scope <= count;
}

bool tc_binder_delayed(TcBinder *binder, const TcDelayedBinding *env, uint32_t count,
                       const TcDelayedTerm *terms, TcTerm *answers, size_t roots) {
    if (!binder || count > 64 || (count && !env) || (roots && (!terms || !answers))) return false;
    TcTerm values[64];
    uint64_t needed = 0, deferred = 0;
    for (unsigned i = 0; i < count; ++i) {
        if (env[i].outer > i || !valid_delayed(binder->terms, env[i].argument, i)) return false;
        if (env[i].argument.scope && !node_is_closed(binder->terms, env[i].argument.code))
            deferred |= UINT64_C(1) << i;
        /* Unused argument positions retain their source handles. The
         * support test guarantees that no readback can observe them. */
        values[i] = env[i].argument.code;
    }
    for (size_t i = 0; i < roots; ++i)
        if (!valid_delayed(binder->terms, terms[i], count) ||
            !need_bindings(binder, env, terms[i], deferred ? &needed : NULL)) return false;
    /* A binding can depend only on earlier rows. Visit the greatest
     * outstanding index first. Scope-free and closed arguments already
     * have their final values, so they cannot add any dependency. */
    uint64_t pending = needed & deferred;
    needed = 0;
    while (pending) {
        unsigned i = 63u - (unsigned)__builtin_clzll(pending);
        uint64_t bit = UINT64_C(1) << i;
        pending ^= bit;
        needed |= bit;
        if (!need_bindings(binder, env, env[i].argument, &pending)) return false;
        pending &= deferred;
    }
    while (needed) {
        unsigned i = (unsigned)__builtin_ctzll(needed);
        needed &= needed - 1;
        values[i] = read_binding(binder, env, values, env[i].argument);
        if (!values[i]) return false;
    }
    for (size_t i = 0; i < roots; ++i) {
        answers[i] = read_binding(binder, env, values, terms[i]);
        if (!answers[i]) return false;
    }
    return true;
}

TcTerm tc_binder_readback(TcBinder *binder, TcBinderInstance image, TcTerm candidate) {
    return readback(binder, image.body, image.arguments, image.count, candidate);
}

static TcDecision apply_scope(BinderEdit *edit, TcTerm body, TcTerm *result) {
    *result = edit_term(edit, body, 0);
    if (edit->missing) return TC_DECIDED_DECLINED;
    return *result ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

/* No cache key contains an address into the caller's row. The edit
 * owns its traversal memo only through the end of this call. */
static TcDecision project_arguments(TcBinder *binder, TcTerm body, uint32_t count,
                                    ArgumentProjection row, TcTerm *result) {
    if (!binder || !body || body >= tc_total_nodes(binder->terms) ||
        tc_node_fast(binder->terms, body)->kind == TC_RECYCLED_NODE ||
        (count && !row.read)) {
        *result = 0;
        return TC_DECIDED_NO_MEMORY;
    }
    if ((!count && row.lower_outer) || node_is_closed(binder->terms, body)) {
        *result = body;
        return TC_DECIDED_ADMITTED;
    }
    BinderEdit edit = {.binder = binder, .row = &row, .images = count,
                       .scoped = true, .projected = true};
    return apply_scope(&edit, body, result);
}

TcTerm tc_binder_readback_projection(TcBinder *binder, TcTerm body, uint32_t count,
                                     TcBinderReadArgument read, const void *view) {
    TcTerm result;
    project_arguments(binder, body, count, (ArgumentProjection){read, view, true}, &result);
    return result;
}

TcDecision tc_binder_substitute_projection(TcBinder *binder, TcTerm body, uint32_t count,
                                           TcBinderReadArgument read, const void *view,
                                           TcTerm *result) {
    return project_arguments(binder, body, count, (ArgumentProjection){read, view, false}, result);
}

typedef struct { TcChildren fields; uint32_t first; } StoredArguments;

static TcTerm stored_argument(const void *view, uint32_t position) {
    const StoredArguments *row = view;
    return tc_child(row->fields, row->first + position);
}

/* Retain the suffix through the outermost possible read. Small rows
 * use ordinary readback. A wider slice stays in its immutable tuple.
 * Its width counts all intervening binders, including unused ones. */
TcTerm tc_binder_readback_fields(TcBinder *binder, TcTerm body, TcTerm tuple,
                                 uint32_t first, uint32_t count, TcTerm candidate) {
    if (!binder || !body || !tuple) return 0;
    TcTerms *terms = binder->terms;
    size_t total = tc_total_nodes(terms);
    if (body >= total || tuple >= total ||
        tc_node_fast(terms, body)->kind == TC_RECYCLED_NODE) return 0;
    const TcNode *source = tc_node_fast(terms, tuple);
    if (source->kind != TC_EXPRESSION || first > source->length ||
        count > source->length - first) return 0;
    if (!count) return body;
    TermInfo info;
    if (!information(binder, body, &info)) return 0;
    if (!info.loose) return body;
    if (count > info.loose) {
        first += count - (uint32_t)info.loose;
        count = (uint32_t)info.loose;
    }
    enum { LOCAL_FIELDS = 32 };
    if (count > LOCAL_FIELDS) {
        if (candidate && valid_live_node(terms, total, candidate)) {
            TcTerm pair[3];
            const TcTerm *slice = items_of(terms, tuple, pair) + first;
            if (tc_binder_places_agree_live(binder,
                                            (TcBinderPlace){body, slice, count, 0, 0},
                                            (TcBinderPlace){candidate, NULL, 0, 0, 0}))
                return candidate;
        }
        StoredArguments row = {tc_children(terms, tuple), first};
        return tc_binder_readback_projection(binder, body, count, stored_argument, &row);
    }
    TcTerm pair[3], local[LOCAL_FIELDS];
    memcpy(local, items_of(terms, tuple, pair) + first, count * sizeof *local);
    return readback(binder, body, local, count, candidate);
}

TcDecision tc_binder_substitute_scope(TcBinder *binder, TcTerm body, const TcBinderImage *image,
                                      uint32_t count, TcTerm *result) {
    ScopeImages images = {.row = image};
    BinderEdit edit = {.binder = binder, .image = &images, .images = count, .scoped = true};
    return apply_scope(&edit, body, result);
}

static TcTerm pending_application(TcBinder *binder, TcTerm function, const TcTerm *args, uint32_t count) {
    TcTerms *terms = binder->terms;
    uint32_t prefix = tc_binder_tag(terms, function) == TC_BINDER_APPLY ? tc_length(terms, function) - 1 : 1;
    if (count > UINT32_MAX - prefix) return 0;
    uint32_t total = prefix + count;
    TcTerm small[16];
    TcTerm *pending = total <= 16 ? small : malloc((size_t)total * sizeof *pending);
    if (!pending) return 0;
    if (tc_binder_tag(terms, function) == TC_BINDER_APPLY) {
        for (uint32_t i = 0; i < prefix; ++i) pending[i] = tc_item(terms, function, i + 1);
    } else {
        pending[0] = function;
    }
    memcpy(pending + prefix, args, (size_t)(count) * sizeof *args);
    TcTerm result = tc_binder_term(terms, TC_BINDER_APPLY, pending, total);
    if (pending != small) free(pending);
    return result;
}

/* Retain the remaining spine without evaluating its operands. */
TcTerm tc_binder_append(TcBinder *binder, TcTerm function, TcTerm spine, uint32_t first) {
    TcTerms *terms = binder->terms;
    TcNode node = *tc_node_fast(terms, spine);
    if (node.length <= first) return function;
    TcTerm pair[3];
    return pending_application(binder, function, items_of(terms, spine, pair) + first, node.length - first);
}

/* What is made of a term: of a template the term with fresh names in place of
 * its marks, of any other term the one with its applications computed. The
 * parts of a graph can stand in it many times over. After the first few parts
 * the walk keeps what it has made of each, and the work follows the distinct
 * ones. */
typedef struct {
    uint64_t first_fresh;
    uint32_t fresh;
    uint64_t *remaining; /* one unit for each contraction, NULL without a limit */
    TcStampedMemo *done; /* by what is wanted and the term */
    uint32_t parts;
} Making;

/* A bare binding operation can become a semantic head, including
 * after cancelling a quotation against a drop. In either case a
 * later argument might now be under a different binder. An open
 * operand could overflow its first lift past the remaining binders. */
bool tc_binder_prefix_argument(const TcTerms *terms, TcTerm value) {
    if (!value || value >= tc_total_nodes(terms)) return false;
    const TcNode *n = tc_node_fast(terms, value);
    if (n->loose || n->kind == TC_RECYCLED_NODE || n->kind == TC_BINDING ||
        (n->kind == TC_INTEGER && n->value < 0) ||
        (n->binder_flags & (INFO_KNOWN | RANGE_HIGH)) != INFO_KNOWN)
        return false;
    return n->kind != TC_EXPRESSION || n->length != 2 || !tc_inverse_tag(tc_binder_tag(terms, value));
}

static bool inert_argument(const TcTerms *terms, TcTerm value) {
    if (!tc_binder_prefix_argument(terms, value)) return false;
    const TcNode *n = tc_node_fast(terms, value);
    return (n->ground & TC_NODE_GROUND) && !(n->binder_flags & (HAS_APPLICATION | HAS_BUILDER));
}

/* The caller sees an abstraction and at least one operand. A longer
 * prefix admits one simultaneous substitution when no computation
 * can intervene. Only operands with no loose indices qualify. This
 * preserves failed lifts at the index limit even for an open body.
 * An operator exposed by substitution starts a new run. */
static TcBinderInstance visible_opening(const TcTerms *terms, TcTerm function,
                                        const TcTerm *args, uint32_t count) {
    TcTerm body = tc_item_at(terms, function, 1);
    uint32_t used = 1;
    const TcNode *node = tc_node_fast(terms, function);
    if (count > 1 && node->length == 2 &&
        (node->binder_flags & (INFO_KNOWN | HAS_APPLICATION | HAS_BUILDER)) == INFO_KNOWN &&
        inert_argument(terms, args[0])) {
        while (used < count && body && tc_binder_tag(terms, body) == TC_BINDER_LAMBDA &&
               tc_length(terms, body) == 2 && inert_argument(terms, args[used])) {
            body = tc_item(terms, body, 1);
            ++used;
        }
    }
    return (TcBinderInstance){body, args, used};
}

/* The caller owns this row until the readback has finished. */
static TcTerm open_arguments(TcBinder *binder, TcTerm function, const TcTerm *args,
                             uint32_t count, uint32_t *used) {
    TcBinderInstance row = visible_opening(binder->terms, function, args, count);
    *used = row.count;
    if (row.count == 1) return tc_binder_substitute(binder, row.body, args[0]);
    return row.body ? readback_row(binder, row.body, args, row.count, 0) : 0;
}

TcTerm tc_binder_open_arguments(TcBinder *binder, TcTerm function, const TcTerm *args,
                                uint32_t count, uint32_t *used) {
    if (!used) return 0;
    *used = 0;
    if (!binder || !function || (!args && count)) return 0;
    TcTerms *terms = binder->terms;
    if (function >= tc_total_nodes(terms) || tc_node_fast(terms, function)->kind == TC_RECYCLED_NODE) return 0;
    if (!count || tc_binder_tag(terms, function) != TC_BINDER_LAMBDA || tc_length(terms, function) != 2)
        return function;
    uint32_t opened;
    TcTerm result = open_arguments(binder, function, args, count, &opened);
    if (result) *used = opened;
    return result;
}

TcTerm tc_binder_open_fields(TcBinder *binder, TcTerm function, TcTerm tuple,
                             uint32_t first, uint32_t count, uint32_t *used) {
    if (!used) return 0;
    *used = 0;
    if (!binder || !tuple || !function) return 0;
    TcTerms *terms = binder->terms;
    if (tuple >= tc_total_nodes(terms) || function >= tc_total_nodes(terms) ||
        tc_node_fast(terms, function)->kind == TC_RECYCLED_NODE) return 0;
    const TcNode *source = tc_node_fast(terms, tuple);
    if (source->kind != TC_EXPRESSION || first > source->length || count > source->length - first) return 0;
    if (!count || tc_binder_tag(terms, function) != TC_BINDER_LAMBDA || tc_length(terms, function) != 2)
        return function;
    TcTerm local[3];
    const TcTerm *args = items_of(terms, tuple, local) + first;
    TcBinderInstance row = visible_opening(terms, function, args, count);
    /* A field pointer is good only until the first allocation. */
    TcTerm result = row.count == 1 ? tc_binder_substitute(binder, row.body, args[0]) :
        tc_binder_readback_fields(binder, row.body, tuple, first, row.count, 0);
    if (result) *used = row.count;
    return result;
}

static uint64_t making_key(TcTerm term, unsigned wanted) {
    return (uint64_t)wanted << 32 | term;
}

static TcDecision make_parts(TcBinder *binder, TcTerm term, unsigned wanted, Making *making, TcTerm *made) {
    enum { PLAIN_PARTS = 64 };
    TcTerms *t = binder->terms;
    ProductWork *work = &binder->products;
    size_t used = 0, arguments = 0;
    TcTerm result = 0;
    for (;;) {
        if (term) {
            TermInfo info;
            if (!information(binder, term, &info)) return TC_DECIDED_NO_MEMORY;
            result = info.flags & wanted ? tc_stamped_memo_get(making->done, making_key(term, wanted)) : term;
            if (!result) {
                TcBinderTag tag = tc_binder_tag(t, term);
                if (tag == TC_BINDER_BUILD_FRESH) {
                    uint64_t offset = (uint64_t)tc_value(t, tc_item(t, term, 1));
                    if (offset >= making->fresh || making->first_fresh > (uint64_t)INT64_MAX - offset)
                        return TC_DECIDED_NO_MEMORY;
                    TcTerm name = tc_integer(t, (int64_t)(making->first_fresh + offset));
                    result = name ? tc_binder_term(t, TC_BINDER_NAME, &name, 1) : 0;
                    if (!result) return TC_DECIDED_NO_MEMORY;
                } else {
                    const TcNode node = *tc_node_fast(t, term);
                    uint32_t first = tag != TC_SYNTAX || tc_node_head_sym(&node) ||
                        (node.length && tc_node_fast(t, tc_expression_label(node.value))->kind != TC_EXPRESSION)
                        ? 1u : 0u;
                    if (node.length <= first)
                        return tag == TC_BINDER_APPLY || tag == TC_BINDER_BUILD_APPLY
                            ? TC_DECIDED_DECLINED : TC_DECIDED_NO_MEMORY;
                    if (arguments > SIZE_MAX - node.length) return TC_DECIDED_NO_MEMORY;
                    ProductFrame *more = grow_work(work->frames, &work->frame_capacity, used + 1, sizeof *more);
                    if (!more) return TC_DECIDED_NO_MEMORY;
                    work->frames = more;
                    TcTerm *args = grow_work(work->arguments, &work->arg_capacity,
                                             arguments + node.length, sizeof *args);
                    if (!args) return TC_DECIDED_NO_MEMORY;
                    work->arguments = args;
                    TcTerm mbuf[3];
                    const TcTerm *mitems = node_items_ro(t, term, &node, mbuf);
                    more[used++] = (ProductFrame){.term = term, .wanted = wanted, .next = first,
                                                    .count = node.length, .output = arguments};
                    if (first) args[arguments] = mitems[0];
                    arguments += node.length;
                    term = mitems[first];
                    continue;
                }
            }
        }
        if (!used) {
            *made = result;
            return TC_DECIDED_ADMITTED;
        }
        ProductFrame *f = work->frames + used - 1;
        TcTerm *args = work->arguments + f->output;
        if (!f->applying) {
            const TcNode node = *tc_node_fast(t, f->term);
            TcTerm fbuf[3];
            const TcTerm *fitems = node_items_ro(t, f->term, &node, fbuf);
            args[f->next] = result;
            f->changed |= result != fitems[f->next];
            wanted = f->wanted;
            if (++f->next < node.length) {
                term = fitems[f->next];
                continue;
            }
            TcBinderTag tag = tc_binder_tag(t, f->term);
            if (tag == TC_BINDER_BUILD_APPLY || (tag == TC_BINDER_APPLY && wanted == HAS_APPLICATION)) {
                /* Resume any remaining arguments after reducing the body. */
                result = args[1];
                f->applying = true;
                f->next = 2;
            } else if (!(result = f->changed ? tc_expression(t, args, node.length) : f->term)) {
                return TC_DECIDED_NO_MEMORY;
            }
        }
        if (f->applying && f->next < f->count) {
            if (tc_binder_tag(t, result) == TC_BINDER_LAMBDA) {
                /* The allowance limits how far we may look. Debit only
                 * abstractions consumed before the next computation. */
                uint32_t offered = f->count - f->next;
                if (making->remaining) {
                    if (!*making->remaining) return TC_DECIDED_INTERRUPTED;
                    if (*making->remaining < offered) offered = (uint32_t)*making->remaining;
                }
                uint32_t opened;
                term = open_arguments(binder, result, args + f->next, offered, &opened);
                f->next += opened;
                if (making->remaining) *making->remaining -= opened;
                if (!term) return TC_DECIDED_NO_MEMORY;
                wanted = HAS_APPLICATION;
                continue;
            }
            result = pending_application(binder, result, args + f->next, f->count - f->next);
            if (!result) return TC_DECIDED_NO_MEMORY;
        }
        if (++making->parts > PLAIN_PARTS && !tc_stamped_memo_put(making->done, making_key(f->term, f->wanted), result))
            return TC_DECIDED_NO_MEMORY;
        arguments = f->output;
        --used;
        term = 0;
    }
}

static TcDecision make_term(TcBinder *binder, TcTerm term, unsigned wanted, Making making, TcTerm *made) {
    tc_stamped_memo_shrink_or_clear(&binder->products.done, 4096);
    making.done = &binder->products.done;
    return make_parts(binder, term, wanted, &making, made);
}

TcDecision tc_binder_compute(TcBinder *binder, TcTerm term, uint64_t *remaining, TcTerm *computed) {
    return make_term(binder, term, HAS_APPLICATION, (Making){.remaining = remaining}, computed);
}

bool tc_fixed_form(TcTerms *terms, TcTerm term) {
    if (!tc_has_binding(terms, term)) return tc_ground(terms, term);
    return tc_locally_closed(terms, term) == TC_DECIDED_ADMITTED &&
        !(tc_node_fast(terms, term)->binder_flags & HAS_APPLICATION);
}

static TcDecision frame_result(TcTerms *terms, TcTerm term, TcTerm *value, uint64_t *remaining, unsigned excluded) {
    /* A state unknown is a leaf of the current substitution. Its
     * arguments may be open in a surrounding lambda. Leave that spine
     * intact, just as for a rigid variable, until it has a value. */
    unsigned flags;
    TcDecision status = closed_frame(terms, term, excluded, &flags);
    if (status != TC_DECIDED_ADMITTED) return status;
    *value = term;
    if (!(flags & HAS_APPLICATION)) return TC_DECIDED_ADMITTED;
    TcBinder *binder = tc_binder_new(terms);
    if (!binder) return TC_DECIDED_NO_MEMORY;
    status = tc_binder_compute(binder, term, remaining, value);
    tc_binder_free(binder);
    return status;
}

TcDecision tc_frame_value(TcTerms *terms, TcTerm term, TcTerm *value, uint64_t *remaining) {
    unsigned excluded = tc_rigid_names(terms) ? HAS_BUILDER : HAS_LOCAL_NAME | HAS_BUILDER;
    return frame_result(terms, term, value, remaining, excluded);
}

TcDecision tc_closed_value(TcTerms *terms, TcTerm term, TcTerm *value, uint64_t *remaining) {
    if (!tc_ground(terms, term)) return TC_DECIDED_DECLINED;
    return frame_result(terms, term, value, remaining, HAS_LOCAL_NAME | HAS_BUILDER);
}

TcTerm tc_binder_apply(TcBinder *binder, TcTerm function, const TcTerm *args, uint32_t count) {
    TcTerms *terms = binder->terms;
    uint32_t consumed = 0;
    while (consumed < count && tc_binder_tag(terms, function) == TC_BINDER_LAMBDA) {
        uint32_t opened;
        function = open_arguments(binder, function, args + consumed, count - consumed, &opened);
        consumed += opened;
        if (!function) return 0;
        if (make_term(binder, function, HAS_APPLICATION, (Making){0}, &function) != TC_DECIDED_ADMITTED) return 0;
    }
    if (consumed == count) return function;
    return pending_application(binder, function, args + consumed, count - consumed);
}

TcTerm tc_binder_make(TcBinder *binder, TcTerm closed_template, uint64_t first_fresh, uint32_t fresh) {
    TcTerm made;
    return make_term(binder, closed_template, HAS_BUILDER, (Making){.first_fresh = first_fresh, .fresh = fresh}, &made) ==
        TC_DECIDED_ADMITTED ? made : 0;
}
