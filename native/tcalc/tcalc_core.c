/* tcalc_core.c - the transform calculus.
 *
 * tcalc is a moving target: a family of transform steps that differ in a few
 * choices, of which each implementation is one point (tcalc_core.h).  This file
 * reaches the points where rules sit beside one store of knowledge.
 *
 * The definition is the Lean development RuleSyntax (Mettapedia/Languages/
 * ProcessCalculi/ConstraintMultisetRewriting), with equations as knowledge.
 * Ordinary terms use the first-order fragment. Binding forms use the scoped
 * equation checker of the Transform reference implementation.
 *
 *   state   a bag of atoms, each occurrence with an identity of its own,
 *           and the knowledge, a set of equations          (Core.lean: State)
 *   rule    take patterns, read patterns, tells (equations), checks (an
 *           equation, an absence, a count) and made atoms  (Core.lean: Rule)
 *   firing  the rule opened apart from the state (its unknowns renamed fresh)
 *           and a selection of occurrences for its take and read patterns
 *   admits  the selection is enabled: the taken occurrences are present and
 *           distinct, the read occurrences are present and none is taken; the
 *           information (the knowledge, each pattern equal to its atom, the
 *           tells) is solvable; every check holds at every solution of the
 *           information                                  (Core.lean: Firing.Admits)
 *   result  the taken occurrences leave, the made atoms arrive with new
 *           identities, and the information becomes the knowledge
 *                                                         (Core.lean: Firing.result)
 *
 * What one step commits is a discipline over bags of such matches
 * (RuleSyntax/JointFirings); see section 6.  Which discipline runs, whether the
 * checks see the firing's own tells, and whether the store is a multiset or a
 * set are all chosen by the caller (TcInterpretation).
 *
 * Two facts of this frame keep the code small.
 *  - Knowledge made only of equations, when solvable, is its most general
 *    unifier.  A state keeps its atoms with that unifier applied and no other
 *    record of the knowledge: an unknown no atom mentions can never matter again,
 *    since rules mention only their own unknowns.
 *  - "At every solution" is decided at the most general solution (the solver
 *    licence of the first-order frame): an equation holds everywhere when both
 *    sides are equal under it; an atom can match a pattern at some solution
 *    exactly when the two still unify under it.  So an absence holds when no
 *    present atom unifies with the pattern, and a count of N holds when exactly N
 *    atoms equal the pattern and no other atom unifies with it.
 *
 * States are taken up to the identities of their occurrences and the names of
 * their unknowns; a canonical form (section 3) decides when two states are
 * one.  No size is capped: the caller's budget bounds the work, and running
 * out of it is reported, never mistaken for an answer. */

#include "tcalc_core.h"
#include "tcalc_actions.h"
#include "tcalc_find.h"
#include "tcalc_binder.h"
#include "tcalc_collection.h"
#include "tcalc_derivation.h"
#include "tcalc_digits.h"
#include "tcalc_formation.h"
#include "tcalc_memory.h"
#include "tcalc_records.h"
#include "tcalc_scoped.h"
#include "tcalc_lists.generated.h"
#include "tcalc_flat_layout.h"
#include "../mam/cetta_mam_decimal.h"
#include "../mam/cetta_mam_joint_choices.h"
#include "../kernel/kernel.h"
#include "../kernel/batch.h"
#include "../kernel/tcalc_bridge.h"
#include "../../src/runner.h"   /* the budget, the schedule and the exploration, shared with rho */

#include <stdlib.h>
#include <string.h>

/* ======================================================================
 * 1. Terms
 * ====================================================================== */

static uint32_t hash_mix(uint32_t h, uint64_t v) {
    v ^= v >> 33; v *= UINT64_C(0xff51afd7ed558ccd); v ^= v >> 33;
    return (h ^ (uint32_t)v ^ (uint32_t)(v >> 32)) * 16777619u;
}

static const TcNode *node_of(const TcTerms *t, TcTerm id) {
    if (id < t->base_nodes) return tc_overlay_node(t, id);
    return t->node + (id - t->base_nodes);
}

static inline __attribute__((always_inline)) TcNode node_val(const TcTerms *t, TcTerm id) {
    if (id < t->base_nodes && t->base_node) return t->base_node[id];
    return t->node[id - t->base_nodes];
}

/* ---- Element access --------------------------------------------------------
 * The core's growable arrays are its storage.  The functions that keep them
 * (interning, growth, the tables and the orders) index them directly; every
 * other function reads and writes them only through these accessors, by value.
 * tcalc_core.cesta checks those functions for ownership and states the bounds
 * these accessors rely on. */
static inline TcNode term_node(const TcTerms *t, TcTerm id) { return node_val(t, id); }
static inline TcTerm term_item(const TcTerms *t, size_t at) { return tc_read_item(t, at); }
static bool reserve(TcTerm **table, size_t *cap, size_t count);

bool tc_ground(const TcTerms *terms, TcTerm term) {
    return term && term < tc_total_nodes(terms) && term_node(terms, term).ground;
}

bool tc_has_binding(const TcTerms *terms, TcTerm term) {
    return term && term < tc_total_nodes(terms) && (term_node(terms, term).binding & TC_NODE_BINDING) != 0;
}

uint8_t tc_param_mask(const TcTerms *terms, TcTerm term) {
    return tc_node_param_mask(terms, term);
}

static inline uint8_t tracked_key_bit(const TcTerms *t, TcTerm key) {
    for (unsigned m = 0; m < t->tracked_count; ++m)
        if (t->tracked_keys[m] == key) return (uint8_t)(2u << m);
    return TC_NODE_PARAM_OTHER;
}

bool tc_terms_enable_inline_small(TcTerms *t) {
    if (!t || t->nodes > 1 || t->base_nodes || t->digits || t->readers || t->programs || t->failed)
        return false;
    t->inline_small = true;
    return true;
}

void tc_terms_track_param_head(TcTerms *t, TcTerm head, const TcTerm *keys, unsigned count) {
    if (!t || !head || head >= t->nodes) return;
    if (t->tracked_head == head) return;
    if (count > TC_TRACKED_SLOTS) count = TC_TRACKED_SLOTS;
    t->tracked_head = head;
    t->tracked_count = count;
    for (unsigned m = 0; m < count; ++m) t->tracked_keys[m] = keys[m];
    /* Propagate over any already-interned expressions (tiny set at init time). */
    for (size_t id = 1; id < t->nodes; ++id) {
        TcNode n = t->node[id];
        if (n.kind != TC_EXPRESSION || (n.ground & TC_NODE_NUMBER)) continue;
        uint8_t mask = 0;
        if (n.head & TC_INLINE_FLAG) {
            if (n.length >= 2 && tc_inline_item_words(n.value, n.start, n.head, 0) == head)
                mask |= tracked_key_bit(t, tc_inline_item_words(n.value, n.start, n.head, 1));
            for (uint32_t j = 0; j < n.length; ++j)
                mask |= t->node[tc_inline_item_words(n.value, n.start, n.head, j)].binding & TC_NODE_PARAM_MASK;
        } else {
            if (n.length >= 2 && t->item[n.start] == head)
                mask |= tracked_key_bit(t, t->item[n.start + 1]);
            for (uint32_t j = 0; j < n.length; ++j)
                mask |= t->node[t->item[n.start + j]].binding & TC_NODE_PARAM_MASK;
        }
        t->node[id].binding |= mask;
    }
}

bool tc_terms_have_binding(const TcTerms *terms) { return terms->has_binding; }

/* Whether this is the term without items that the probe is. */
static bool same_leaf(const TcTerms *t, TcTerm id, const TcNode *probe, const char *bytes) {
    if (id < t->base_nodes)
        return tc_overlay_same_leaf(t, id, probe->kind, probe->length, probe->value, bytes);
    const TcNode *n = t->node + (id - t->base_nodes);
    if (n->kind != probe->kind || n->length != probe->length || n->value != probe->value) return false;
    return !n->length || memcmp(t->byte + n->start, bytes, n->length) == 0;
}

/* Whether an expression has these items. */
static inline __attribute__((always_inline)) bool has_items_in(
        const TcNode *n, const uint32_t *item_arr, const TcTerm *items, uint32_t count) {
    if (n->kind != TC_EXPRESSION || n->length != count) return false;
    if (!count) return true;
    if (tc_expression_label(n->value) != items[0]) return false;
    if (n->head & TC_INLINE_FLAG) {
        if (count >= 2 && (n->start & ~TC_INLINE_HEAD_SYM) != items[1]) return false;
        if (count == 3 && (n->head & ~TC_INLINE_FLAG) != items[2]) return false;
        return true;
    }
    if (!item_arr) return false;
    for (uint32_t i = 1; i < count; ++i) if (item_arr[n->start + i] != items[i]) return false;
    return true;
}

static inline __attribute__((always_inline)) bool has_items(const TcTerms *t, TcTerm id, const TcTerm *items, uint32_t count) {
    if (!t->base_nodes)
        return has_items_in(t->node + id, t->item, items, count);
    if (id < t->base_nodes && t->base_node)
        return has_items_in(t->base_node + id, t->base_item, items, count);
    return has_items_in(t->node + (id - t->base_nodes), t->item, items, count);
}

void tc_terms_note_dirty_anchor(TcTerms *t, TcTerm anchor) {
    if (t->dirty_anchor_overflow) return;
    size_t limit = t->nodes / 4 + 64;
    if (limit > 16384) limit = 16384;
    if (t->dirty_anchors >= limit) {
        t->dirty_anchor_overflow = true;
        t->track_anchor_limit = 0;
        return;
    }
    if (t->dirty_anchors == t->dirty_anchor_cap) {
        size_t cap = t->dirty_anchor_cap ? t->dirty_anchor_cap * 2 : 64;
        if (cap > SIZE_MAX / sizeof *t->dirty_anchor) {
            t->dirty_anchor_overflow = true;
            t->track_anchor_limit = 0;
            return;
        }
        TcTerm *p = realloc(t->dirty_anchor, cap * sizeof *p);
        if (!p) {
            t->dirty_anchor_overflow = true;
            t->track_anchor_limit = 0;
            return;
        }
        t->dirty_anchor = p;
        t->dirty_anchor_cap = cap;
    }
    t->dirty_anchor[t->dirty_anchors++] = anchor;
}

void tc_terms_note_reused(TcTerms *t, TcTerm id) {
    if (t->reused_overflow) return;
    size_t limit = t->nodes / 8 + 64;
    if (limit > 16384) limit = 16384;
    if (t->reused_len >= limit) {
        t->reused_overflow = true;
        t->track_reused_limit = 0;
        return;
    }
    if (t->reused_len == t->reused_cap) {
        size_t cap = t->reused_cap ? t->reused_cap * 2 : 64;
        if (cap > SIZE_MAX / sizeof *t->reused) {
            t->reused_overflow = true;
            t->track_reused_limit = 0;
            return;
        }
        TcTerm *p = realloc(t->reused, cap * sizeof *p);
        if (!p) {
            t->reused_overflow = true;
            t->track_reused_limit = 0;
            return;
        }
        t->reused = p;
        t->reused_cap = cap;
    }
    t->reused[t->reused_len++] = id;
}

static bool grow_index(TcTerms *t) {
    if (!tc_table_grows(t->indexed, t->slots)) return true;
    size_t slots = t->slots ? t->slots * 2 : 1024;
    uint64_t *slot = calloc(slots, sizeof *slot);
    if (!slot) return tc_table_room(t->indexed, t->slots);
    for (size_t old = 0; old < t->slots; ++old) {
        uint64_t entry = t->slot[old];
        if (!entry) continue;
        size_t i = (entry >> 32) & (slots - 1);
        while (slot[i]) i = (i + 1) & (slots - 1);
        slot[i] = entry;
    }
    free(t->slot);
    t->slot = slot;
    t->slots = slots;
    return true;
}

static bool resize_nodes(TcTerms *t, size_t cap) {
    if (cap > TC_HALF) return false;
    TcNode *node = realloc(t->node, cap * sizeof *node);
    if (!node) return false;
    t->node = node;
    t->node_cap = cap;
    return true;
}

/* Room for one term more: for twice as many, or for fewer where memory has no room for these. */
static bool grow_nodes(TcTerms *t) {
    size_t cap = t->node_cap;
    return resize_nodes(t, cap ? 2 * cap : 64) || resize_nodes(t, cap + cap / 8 + 64) ||
           (tc_memory_refused() && resize_nodes(t, cap + 1024));
}

/* The next term of the table, which nothing finds yet. */
static inline __attribute__((always_inline)) TcTerm add_node(TcTerms *t, const TcNode *node) {
    if (t->base_nodes != 0) {
        if (t->base_nodes + t->nodes >= TC_HALF) { t->failed = true; return 0; }
        if (t->nodes == t->node_cap && !grow_nodes(t)) { t->failed = true; return 0; }
        TcTerm id = (TcTerm)(t->base_nodes + t->nodes);
        t->node[t->nodes++] = *node;
        ++t->live;
        return id;
    }
    TcTerm id = (TcTerm)t->nodes;
    if (t->recycled && t->recycled < t->nodes) {
        id = t->recycled;
        t->recycled = t->node[id].start;
        if (!t->recycled) { t->recycled_min = 0; t->recycled_max = 0; }
        t->node[id] = *node;
        if (id < t->track_reused_limit) tc_terms_note_reused(t, id);
    } else if (t->nodes == t->node_cap && !grow_nodes(t)) {
        t->failed = true; return 0;
    } else t->node[t->nodes++] = *node;
    if (id < t->spelling_cap) t->spelling[id] = 0;
    ++t->live;
    return id;
}

/* Every address in the tables of the terms can be another one now. */
static inline void move_tables(TcTerms *t) {
#ifdef TC_MOVE_TABLES
    t->node = tc_moved(t->node, t->live, t->node_cap, sizeof *t->node);
    t->item = tc_moved(t->item, t->live, t->item_cap, sizeof *t->item);
    t->byte = tc_moved(t->byte, t->live, t->byte_cap, sizeof *t->byte);
    if (t->compact_index) {
        t->buckets = tc_moved(t->buckets, t->live, t->bucket_count, sizeof *t->buckets);
        t->extra_keys = tc_moved(t->extra_keys, t->live, t->extra_keys_cap, sizeof *t->extra_keys);
    } else {
        t->slot = tc_moved(t->slot, t->live, t->slots, sizeof *t->slot);
    }
    t->dirty_anchor = tc_moved(t->dirty_anchor, t->live, t->dirty_anchor_cap, sizeof *t->dirty_anchor);
    t->reused = tc_moved(t->reused, t->live, t->reused_cap, sizeof *t->reused);
#else
    (void)t;
#endif
}

/* For a report: how many slots or buckets were looked at for a term, and whether it was there. */
static __attribute__((cold)) void count_probe_distance(TcTerms *t, size_t distance, bool hit) {
    t->probes += distance;
    if (distance > t->max_probe) t->max_probe = distance;
    if (hit) ++t->hits;
    else ++t->misses;
}

static __attribute__((cold)) void count_probe(TcTerms *t, uint32_t hash, size_t at) {
    count_probe_distance(t, ((at - hash) & (t->slots - 1)) + 1, t->slot[at] != 0);
}

static bool ensure_compact_room(TcTerms *t, bool *rehashed) {
    bool grow = cetta_mam_b10_needs_grow(t->indexed, t->bucket_count);
    bool repack = !grow &&
                  cetta_mam_b10_needs_repack(t->bucket_count, t->bucket_overflows, t->compact_deletes);
    if (grow || repack) {
        if (repack) t->compact_deletes = 0; /* spend credit on every attempt, including OOM failure */
        bool double_size = grow || t->indexed >= t->bucket_count * 5u;
        size_t target = double_size
            ? (t->bucket_count <= SIZE_MAX / 2u ? t->bucket_count * 2u : 0u)
            : t->bucket_count;
        if (target && tc_compact_rehash(t, target)) {
            *rehashed = true;
            return true;
        }
        return cetta_mam_b10_has_room(t->indexed, t->bucket_count, tc_memory_refused());
    }
    return true;
}

/* Puts a new term in the free slot at which the search for it has ended, or without memory for a larger index nowhere. */
static inline bool index_new(TcTerms *t, size_t at, uint32_t hash, TcTerm id) {
    if (t->compact_index) {
        bool rehashed = false;
        if (!ensure_compact_room(t, &rehashed)) { t->failed = true; return false; }
        bool placed = (rehashed || t->digits || at >= t->bucket_count)
            ? cetta_mam_b10_insert_raw(t->buckets, t->bucket_count, &t->bucket_overflows, hash, id)
            : cetta_mam_b10_insert_at(t->buckets, t->bucket_count, &t->bucket_overflows, at, hash, id);
        if (!placed) { t->failed = true; return false; }
        ++t->indexed;
        return true;
    }
    if (tc_table_grows(t->indexed, t->slots)) {
        if (!grow_index(t)) { t->failed = true; return false; }
        for (at = hash & (t->slots - 1); t->slot[at];) at = (at + 1) & (t->slots - 1);
    }
    t->slot[at] = ((uint64_t)hash << 32) | id;
    ++t->indexed;
    return true;
}

/* The one term without items that the probe is, made if it does not exist yet. */
static TcTerm intern(TcTerms *t, TcNode probe, const char *bytes) {
    if (t->failed) return 0;
    uint32_t h = hash_mix(hash_mix(probe.kind, (uint64_t)probe.value), probe.length);
    for (uint32_t k = 0; k < probe.length; ++k) h = hash_mix(h, (uint8_t)bytes[k]);
    if (t->base_nodes != 0) {
        TcTerm existing = tc_overlay_find_leaf(t, h, probe.kind, probe.length, probe.value, bytes);
        if (existing) return existing;
    }
    size_t at = 0;
    if (t->compact_index) {
        size_t mask = t->bucket_count - 1u, bi = cetta_mam_b10_home(h, t->bucket_count);
        uint16_t tag = cetta_mam_b10_filter_tag(h);
        size_t first_free = SIZE_MAX, last_bi = bi, steps = 0;
        for (size_t step = 0; step < t->bucket_count; ++step, bi = (bi + 1u) & mask) {
            steps = step + 1u;
            uint8_t cnt = 0;
            for (uint32_t m = cetta_mam_b10_match_at(t->buckets, bi, tag, &cnt); m; m &= m - 1u) {
                TcTerm id = t->buckets[bi].slot[cetta_mam_b10_ctz10(m)];
                if (same_leaf(t, id, &probe, bytes)) {
                    if (t->measure) count_probe_distance(t, steps, true);
                    return id;
                }
            }
            if (cnt < CETTA_MAM_B10_SLOTS && first_free == SIZE_MAX) first_free = bi;
            last_bi = bi;
            if (!t->buckets[bi].pad[0]) break;
        }
        if (t->measure) count_probe_distance(t, steps, false);
        at = first_free != SIZE_MAX ? first_free : last_bi;
    } else {
        at = h & (t->slots - 1);
        for (uint64_t entry; (entry = t->slot[at]); at = (at + 1) & (t->slots - 1))
            if (entry >> 32 == h && same_leaf(t, (TcTerm)entry, &probe, bytes)) break;
        if (t->measure) count_probe(t, h, at);
        if (t->slot[at]) return (TcTerm)t->slot[at];
    }
    probe.hash = h;
    if (probe.ground) {
        if (probe.kind != TC_SYMBOL || probe.length != 4 || memcmp(bytes, "Free", 4))
            probe.ground |= TC_NODE_NO_FREE;
        /* Every fresh name made by tc_private_name begins with a zero byte. */
        if (probe.kind != TC_SYMBOL || !probe.length || bytes[0])
            probe.ground |= TC_NODE_NO_PRIVATE;
    }
    probe.binder_flags = TC_INFO_KNOWN | TC_INFO_EDIT_RIGID;
    if (tc_kind_has_bytes((TcKind)probe.kind)) {
        if (probe.length > UINT32_MAX - t->bytes) { t->failed = true; return 0; }
        probe.start = (uint32_t)t->bytes;
        for (uint32_t k = 0; k < probe.length; k++)
            if (!tc_push_char(realloc, &t->byte, &t->bytes, &t->byte_cap, bytes[k])) {
                t->failed = true; return 0;
            }
    }
    TcTerm id = add_node(t, &probe);
    if (!id || !index_new(t, at, h, id)) return 0;
    if (probe.kind == TC_STRING && probe.length == 2 && !memcmp(t->byte + probe.start, "~>", 2))
        t->rewrite_label = id;
    if (probe.kind == TC_SYMBOL && probe.length) {
        const char *name = t->byte + probe.start;
        if (probe.length == 2 && !memcmp(name, "~>", 2)) t->rewrite_head = id;
        if (probe.length == 7 && !memcmp(name, "clauses", 7)) t->clauses_head = id;
        if (probe.length == 5 && !memcmp(name, "@rest", 5)) t->rest_head = id;
        if (probe.length == 5 && !memcmp(name, "await", 5)) t->await_head = id;
        if (probe.length == 6 && !memcmp(name, "@scope", 6)) t->scope_head = id;
        if (probe.length == 8 && !memcmp(name, "whenever", 8)) t->whenever_head = id;
    }
    move_tables(t);
    return id;
}

/* The first four bytes of a node, to look at those of all items of an expression together. */
typedef struct { uint8_t kind, ground, binder_flags, binding; } NodeMarks;
_Static_assert(sizeof(NodeMarks) == sizeof(uint32_t) && offsetof(TcNode, length) == sizeof(NodeMarks), "the marks of a node");

enum { TC_PROPAGATED_FLAGS = TC_INFO_HAS_APPLICATION | TC_INFO_HAS_BUILDER | TC_INFO_HAS_LOCAL_NAME };

/* The first word is four bytes of metadata. Form masks from the
 * fields themselves so the fold is independent of byte order. */
static inline uint32_t mark_word(NodeMarks marks) {
    uint32_t bits = 0;
    memcpy(&bits, &marks, sizeof bits);
    return bits;
}

static inline uint32_t rigid_marks(uint32_t all, uint32_t any) {
    uint32_t fixed = mark_word((NodeMarks){.kind = TC_EXPRESSION, .binder_flags = TC_INFO_KNOWN | TC_INFO_EDIT_RIGID});
    uint32_t common = mark_word((NodeMarks){.ground = TC_NODE_GROUND | TC_NODE_NO_FREE | TC_NODE_NO_PRIVATE});
    uint32_t either = mark_word((NodeMarks){.binder_flags = TC_PROPAGATED_FLAGS, .binding = UINT8_MAX});
    return fixed | (all & common) | (any & either);
}

/* A closed part contributes no slots. A partial summary can still
 * carry an ordinary hash. Treat every slot as a possible dependency
 * until both the loose bound and the edit shape are available. */
static inline uint32_t child_support(const TcNode *n) {
    if (!(n->loose | (n->binder_flags & TC_INFO_RANGE_HIGH))) return 0;
    return (n->binder_flags & TC_INFO_KNOWN) && (n->binder_flags & TC_INFO_EDIT_MASK)
        ? n->hash : UINT32_MAX;
}

static inline __attribute__((always_inline)) void finish_node_head(
        const TcTerms *t, TcNode *made, const TcNode *head, const TcTerm *items, uint32_t count,
        bool is_inline, uint8_t each_bf, uint8_t some_bf, uint32_t slots, uint32_t reach) {
    uint64_t loose = some_bf & TC_INFO_RANGE_HIGH ? UINT64_C(1) << 32 : reach;
    bool known = (each_bf & TC_INFO_KNOWN) != 0;
    unsigned flags = some_bf & TC_PROPAGATED_FLAGS;
    unsigned shape = TC_INFO_EDIT_RIGID;
    uint8_t hk = head->kind;
    if (hk == TC_STRING) {
        if (items[0] == t->tracked_head && count >= 2)
            made->binding |= tracked_key_bit(t, items[1]);
    } else if (hk == TC_SYMBOL) {
        if (is_inline) made->start |= TC_INLINE_HEAD_SYM;
        else made->head = items[0];
        if (items[0] == t->tracked_head && count >= 2)
            made->binding |= tracked_key_bit(t, items[1]);
    } else {
        if (hk == TC_EXPRESSION) shape = TC_INFO_EDIT_DYNAMIC;
        if (count >= 2 && items[0] == t->tracked_head) made->binding |= tracked_key_bit(t, items[1]);
        int64_t hform = hk == TC_BINDING ? head->value :
            (hk == TC_INTEGER && t->integer_marks &&
             head->value <= TC_BINDER_LAMBDA && head->value >= TC_BINDER_BUILD_FRESH)
            ? head->value : TC_SYNTAX;
        if (hform != TC_SYNTAX) switch (hform) {
        case TC_BINDER_LAMBDA:
            shape = TC_INFO_EDIT_LAMBDA;
            if (loose) {
                --loose;
                slots = (slots >> 1) | (loose >= 32 ? slots << 31 : 0);
            }
            break;
        case TC_BINDER_INDEX: {
            TcNode number = node_val(t, items[count - 1]);
            known = count == 2 && number.kind == TC_INTEGER && (uint64_t)number.value <= UINT32_MAX;
            shape = TC_INFO_EDIT_INDEX;
            loose = known ? (uint64_t)number.value + 1 : 0;
            slots = UINT32_C(1) << (number.value & 31);
            break;
        }
        case TC_BINDER_APPLY: flags |= TC_INFO_HAS_APPLICATION; break;
        case TC_BINDER_NAME:
        case TC_BINDER_TEXT: flags |= TC_INFO_HAS_LOCAL_NAME; break;
        case TC_BINDER_BUILD_APPLY:
        case TC_BINDER_BUILD_FRESH: flags |= TC_INFO_HAS_BUILDER; break;
        default: break;
        }
    }
    if (known) {
        if (loose) made->hash = slots;
        made->loose = (uint32_t)loose;
        made->binder_flags = (uint8_t)(TC_INFO_KNOWN | flags | shape | (loose >> 32 ? TC_INFO_RANGE_HIGH : 0));
    }
}

static inline __attribute__((always_inline)) TcNode build_small_node(
        const TcTerms *t, const TcNode *n0, const TcNode *n1, const TcNode *n2,
        const TcTerm *items, uint32_t count, bool is_inline, size_t start, uint32_t hash) {
    TcTerm i0 = items[0], i1 = items[1], i2 = count == 3 ? items[2] : 0;
    uint8_t g_all = n0->ground & n1->ground;
    uint8_t b_any = n0->binding | n1->binding;
    uint8_t bf_all = n0->binder_flags & n1->binder_flags;
    uint8_t bf_any = n0->binder_flags | n1->binder_flags;
    uint32_t slots = child_support(n0) | child_support(n1);
    uint32_t reach = n0->loose;
    if (n1->loose > reach) reach = n1->loose;
    if (count == 3) {
        g_all &= n2->ground;
        b_any |= n2->binding;
        bf_all &= n2->binder_flags;
        bf_any |= n2->binder_flags;
        slots |= child_support(n2);
        if (n2->loose > reach) reach = n2->loose;
    }
    TcNode made = {.kind = TC_EXPRESSION, .ground = g_all & (TC_NODE_GROUND | TC_NODE_NO_FREE | TC_NODE_NO_PRIVATE), .binding = b_any, .length = count,
                   .start = is_inline ? i1 : (uint32_t)start,
                   .value = tc_expression_word(i0, 0),
                   .head = is_inline ? (i2 | TC_INLINE_FLAG) : 0u,
                   .hash = hash};
    finish_node_head(t, &made, n0, items, count, is_inline, bf_all, bf_any, slots, reach);
    return made;
}

/* A node of this table, or of the table it is laid over. */
static inline __attribute__((always_inline)) void
overlay_node_small_info(const TcTerms *t, TcTerm id, uint32_t *marks, uint32_t *loose,
                        uint32_t *slots, uint8_t *bf) {
    if (id < t->base_nodes && t->base_node) {
        const TcNode *n = t->base_node + id;
        memcpy(marks, n, sizeof *marks);
        *loose = n->loose;
        *slots = child_support(n);
        *bf = n->binder_flags;
    } else {
        const TcNode *n = t->node + (id - t->base_nodes);
        memcpy(marks, n, sizeof *marks);
        *loose = n->loose;
        *slots = child_support(n);
        *bf = n->binder_flags;
    }
}

static inline __attribute__((always_inline)) TcTerm add_expression_small(TcTerms *t, const TcTerm *items, uint32_t count, uint32_t hash) {
    TcTerm i0 = items[0], i1 = items[1], i2 = count == 3 ? items[2] : 0;
    bool is_inline = t->inline_small && ((i0 | i1 | i2) < TC_HALF);
    /* A literal, untracked head contributes no loose indices and no
     * inherited marks. Combine the two children without guessing at
     * an unknown summary or narrowing the top bit of a loose range. */
    if (count == 3 && is_inline && i0 != t->tracked_head && (!t->base_nodes || t->base_node)) {
        uint32_t mh = 0, mx = 0, my = 0, lh = 0, lx = 0, ly = 0, sx = 0, sy = 0;
        uint8_t bx = 0, by = 0;
        if (!t->base_nodes) {
            memcpy(&mh, t->node + i0, sizeof mh);
            memcpy(&mx, t->node + i1, sizeof mx);
            memcpy(&my, t->node + i2, sizeof my);
            lh = t->node[i0].loose;
            lx = t->node[i1].loose;
            ly = t->node[i2].loose;
            sx = child_support(t->node + i1);
            sy = child_support(t->node + i2);
            bx = t->node[i1].binder_flags;
            by = t->node[i2].binder_flags;
        } else {
            uint32_t sh = 0;
            uint8_t bh = 0;
            overlay_node_small_info(t, i0, &mh, &lh, &sh, &bh);
            overlay_node_small_info(t, i1, &mx, &lx, &sx, &bx);
            overlay_node_small_info(t, i2, &my, &ly, &sy, &by);
        }
        uint32_t sym = mark_word((NodeMarks){TC_SYMBOL, TC_NODE_GROUND | TC_NODE_NO_FREE | TC_NODE_NO_PRIVATE, TC_INFO_KNOWN | TC_INFO_EDIT_RIGID, 0});
        uint32_t str = mark_word((NodeMarks){TC_STRING, TC_NODE_GROUND | TC_NODE_NO_FREE | TC_NODE_NO_PRIVATE, TC_INFO_KNOWN | TC_INFO_EDIT_RIGID, 0});
        if ((mh == sym || mh == str) && !lh && (bx & by & TC_INFO_KNOWN) && !((bx | by) & TC_INFO_RANGE_HIGH)) {
            uint32_t bits = rigid_marks(mx & my, mx | my);
            uint32_t reach = lx > ly ? lx : ly;
            uint32_t slots = sx | sy;
            TcNode made = {.length = 3, .start = i1 | (mh == sym ? TC_INLINE_HEAD_SYM : 0),
                           .loose = reach, .value = tc_expression_word(i0, 0),
                           .head = i2 | TC_INLINE_FLAG, .hash = reach ? slots : hash};
            memcpy(&made, &bits, sizeof bits);
            return add_node(t, &made);
        }
    }
    size_t start = t->items;
    if (!is_inline) {
        if (count > UINT32_MAX - start || (count > t->item_cap - start && !reserve(&t->item, &t->item_cap, start + count))) {
            t->failed = true;
            return 0;
        }
        t->item[start] = i0;
        t->item[start + 1] = i1;
        if (count == 3) t->item[start + 2] = i2;
        t->items = start + count;
    }
    TcNode made;
    if (t->base_nodes) {
        TcNode h = node_val(t, i0), a = node_val(t, i1), b = node_val(t, i2);
        made = build_small_node(t, &h, &a, &b, items, count, is_inline, start, hash);
    } else {
        made = build_small_node(t, t->node + i0, t->node + i1, t->node + i2,
                                items, count, is_inline, start, hash);
    }
    return add_node(t, &made);
}

/* The node of a new expression with its items: which of them are ground, what binds in them, and how far their indices
 * reach. Zero without memory. */
static inline __attribute__((always_inline)) TcTerm add_expression(TcTerms *t, const TcTerm *items, uint32_t count, uint32_t hash) {
    if (count == 3 || count == 2)
        return add_expression_small(t, items, count, hash);
    bool is_inline = t->inline_small && count <= 1 && (count < 1 || items[0] < TC_HALF);
    size_t start = t->items;
    if (!is_inline) {
        if (count > UINT32_MAX - start || (count > t->item_cap - start && !reserve(&t->item, &t->item_cap, start + count))) {
            t->failed = true;
            return 0;
        }
    }
    uint32_t all = UINT32_MAX, any = 0, slots = 0, reach = 0;
    for (uint32_t i = 0; i < count; ++i) {
        TcTerm item = items[i];
        TcNode n = node_val(t, item);
        uint32_t marks = 0;
        memcpy(&marks, &n, sizeof marks);
        all &= marks;
        any |= marks;
        slots |= child_support(&n);
        if (n.loose > reach) reach = n.loose;
        if (!is_inline) t->item[start + i] = item;
    }
    if (!is_inline) t->items = start + count;
    NodeMarks each = {0}, some = {0};
    memcpy(&each, &all, sizeof each);
    memcpy(&some, &any, sizeof some);
    TcNode made = {.kind = TC_EXPRESSION, .ground = each.ground & (TC_NODE_GROUND | TC_NODE_NO_FREE | TC_NODE_NO_PRIVATE), .binding = some.binding, .length = count,
                   .start = is_inline ? 0u : (uint32_t)start,
                   .value = tc_expression_word(count ? items[0] : 0, 0),
                   .head = is_inline ? TC_INLINE_FLAG : 0u,
                   .hash = hash};
    if (count) {
        TcNode hnode = node_val(t, items[0]);
        finish_node_head(t, &made, &hnode, items, count, is_inline,
                         each.binder_flags, some.binder_flags, slots, reach);
    } else {
        made.binder_flags = TC_INFO_KNOWN | TC_INFO_EDIT_RIGID;
    }
    return add_node(t, &made);
}

/* Quotation and activation are inverse unary constructors. Apply the
 * equations also when substitution creates the redex under a binder. */
static inline TcTerm inverse_head(const TcTerms *t, TcTerm head) {
    return head == t->quote_head ? t->drop_head : head == t->drop_head ? t->quote_head : 0;
}

static inline TcTerm inverted_pair(TcTerms *t, const TcTerm *items) {
    if (items[0] != t->quote_head && items[0] != t->drop_head) return 0;
    if (!tc_ground(t, items[1]) || (node_of(t, items[1])->binder_flags & TC_INFO_HAS_APPLICATION))
        t->inverse_patterns = true;
    TcTerm inverse = inverse_head(t, items[0]);
    if (inverse && tc_length(t, items[1]) == 2 && tc_item(t, items[1], 0) == inverse)
        return tc_item(t, items[1], 1);
    return 0;
}

/* First expression anchored directly in a vacant anchor's weak parent word. */
static __attribute__((noinline)) TcTerm new_expression_direct(TcTerms *t, const TcTerm *items, uint32_t count,
                                                              TcTerm direct_anchor) {
    if (t->failed) return 0;
    if (count == 3) {
        if (!items[0] || !items[1] || !items[2]) return 0;
    } else if (count == 2) {
        if (!items[0] || !items[1]) return 0;
        if (t->digits != NULL) {
            TcTerm number = tc_digit_on(t, items);
            if (number != TC_HALF) return number;
        }
    } else {
        for (uint32_t i = 0; i < count; ++i) if (!items[i]) return 0;
    }
    TcTerm id = add_expression(t, items, count, 0);
    if (!id) return 0;
    size_t off = direct_anchor - t->base_nodes;
    t->node[off].value = tc_expression_word(tc_expression_label(t->node[off].value), id);
    if (!t->base_nodes && direct_anchor < t->track_anchor_limit) tc_terms_note_dirty_anchor(t, direct_anchor);
    move_tables(t);
    return id;
}

static inline __attribute__((always_inline)) TcTerm finish_indexed_expression(
        TcTerms *t, TcTerm id, TcTerm slot_anchor, uint32_t hash, size_t at) {
    if (!id) return 0;
    if (!index_new(t, at, hash, id)) return 0;
    if (slot_anchor && slot_anchor >= t->base_nodes) {
        size_t off = slot_anchor - t->base_nodes;
        if (t->node[off].kind == TC_EXPRESSION && !tc_expression_has_slot(t->node[off].value)) {
            int64_t oldv = t->node[off].value;
            t->node[off].value = tc_expression_word(tc_expression_label(oldv),
                                                    (TcTerm)oldv | TC_PARENT_HAS_SLOT);
        }
    }
    move_tables(t);
    return id;
}

/* Indexed 2- or 3-tuple expression: avoids general arity loop in the hot miss path. */
static __attribute__((noinline)) TcTerm new_expression_indexed_small(TcTerms *t, const TcTerm *items, uint32_t count,
                                                                     TcTerm slot_anchor, uint32_t hash, size_t at) {
    if (t->failed) return 0;
    if (count == 3) {
        if (!items[0] || !items[1] || !items[2]) return 0;
    } else {
        if (!items[0] || !items[1]) return 0;
        if (t->digits != NULL) {
            TcTerm number = tc_digit_on(t, items);
            if (number != TC_HALF) return number;
        }
    }
    return finish_indexed_expression(t, add_expression_small(t, items, count, hash), slot_anchor, hash, at);
}

/* Indexed general-arity expression (count != 2 && count != 3). */
static __attribute__((noinline)) TcTerm new_expression_indexed_other(TcTerms *t, const TcTerm *items, uint32_t count,
                                                                     TcTerm slot_anchor, uint32_t hash, size_t at) {
    if (t->failed) return 0;
    for (uint32_t i = 0; i < count; ++i) if (!items[i]) return 0;
    return finish_indexed_expression(t, add_expression(t, items, count, hash), slot_anchor, hash, at);
}

/* The expression of these items by the index, using a caller-supplied hash. */
static inline __attribute__((always_inline)) TcTerm indexed_items_h(TcTerms *t, const TcTerm *items,
                                                                    uint32_t count, TcTerm anchor, uint32_t h) {
    if (t->compact_index) {
        size_t mask = t->bucket_count - 1u, bi = cetta_mam_b10_home(h, t->bucket_count);
        uint16_t tag = cetta_mam_b10_filter_tag(h);
        size_t first_free = SIZE_MAX, last_bi = bi;
        for (size_t step = 0; step < t->bucket_count; ++step, bi = (bi + 1u) & mask) {
            uint8_t cnt = 0;
            for (uint32_t m = cetta_mam_b10_match_at(t->buckets, bi, tag, &cnt); m; m &= m - 1u) {
                TcTerm id = t->buckets[bi].slot[cetta_mam_b10_ctz10(m)];
                if (has_items(t, id, items, count))
                    return id;
            }
            if (cnt < CETTA_MAM_B10_SLOTS && first_free == SIZE_MAX) first_free = bi;
            last_bi = bi;
            if (!t->buckets[bi].pad[0]) break;
        }
        size_t place = first_free != SIZE_MAX ? first_free : last_bi;
        return (count == 3 || count == 2)
            ? new_expression_indexed_small(t, items, count, anchor, h, place)
            : new_expression_indexed_other(t, items, count, anchor, h, place);
    }
    size_t mask = t->slots - 1, at = h & mask;
    if (!t->base_nodes) {
        for (uint64_t entry; (entry = t->slot[at]); at = (at + 1) & mask) {
            if (entry >> 32 == h && has_items_in(t->node + (TcTerm)entry, t->item, items, count))
                return (TcTerm)entry;
        }
    } else {
        for (uint64_t entry; (entry = t->slot[at]); at = (at + 1) & mask) {
            if (entry >> 32 == h && has_items(t, (TcTerm)entry, items, count))
                return (TcTerm)entry;
        }
    }
    return (count == 3 || count == 2)
        ? new_expression_indexed_small(t, items, count, anchor, h, at)
        : new_expression_indexed_other(t, items, count, anchor, h, at);
}

/* The expression of these items by the index. */
static inline __attribute__((always_inline)) TcTerm indexed_items_a(TcTerms *t, const TcTerm *items,
                                                                    uint32_t count, TcTerm anchor) {
    return indexed_items_h(t, items, count, anchor, tc_items_hash(items, count));
}

/* Almost every expression has two or three items, so there is a copy of the text for each of these. */
static __attribute__((noinline)) TcTerm indexed_pair(TcTerms *t, const TcTerm *items, TcTerm anchor) {
    return indexed_items_a(t, items, 2, anchor);
}
static __attribute__((noinline)) TcTerm indexed_triple(TcTerms *t, const TcTerm *items, TcTerm anchor) {
    return indexed_items_a(t, items, 3, anchor);
}
static __attribute__((noinline)) TcTerm indexed_other(TcTerms *t, const TcTerm *items, uint32_t count, TcTerm anchor) {
    return indexed_items_a(t, items, count, anchor);
}
/* Base-prefix overlay slow path: compute hash once, probe frozen base table,
 * then reuse the same hash in the overlay's own table on miss. */
static inline __attribute__((always_inline)) TcTerm indexed_overlay_lookup_n(
        TcTerms *t, const TcTerm *items, uint32_t count, TcTerm anchor) {
    uint32_t h = tc_items_hash(items, count);
    TcTerm existing = tc_overlay_find_expr_hashed(t, items, count, h);
    if (existing) return existing;
    return indexed_items_h(t, items, count, anchor, h);
}
static __attribute__((noinline)) TcTerm indexed_overlay_pair(TcTerms *t, const TcTerm *items, TcTerm anchor) {
    return indexed_overlay_lookup_n(t, items, 2, anchor);
}
static __attribute__((noinline)) TcTerm indexed_overlay_triple(TcTerms *t, const TcTerm *items, TcTerm anchor) {
    return indexed_overlay_lookup_n(t, items, 3, anchor);
}
static __attribute__((noinline)) TcTerm indexed_overlay_other(TcTerms *t, const TcTerm *items,
                                                              uint32_t count, TcTerm anchor) {
    return indexed_overlay_lookup_n(t, items, count, anchor);
}

/* Overlay expression lookup kept out-of-line and arity-specialized so standalone
 * tc_expression stays a zero-push leaf and 2/3-tuple overlays avoid general loops. */
static inline __attribute__((always_inline)) TcTerm expression_overlay_n(
        TcTerms *t, const TcTerm *items, uint32_t count, TcTerm anchor) {
    if (anchor < t->base_nodes) {
        if (anchor && t->base_node && t->base_node[anchor].kind == TC_EXPRESSION) {
            TcTerm raw = (TcTerm)t->base_node[anchor].value;
            if (!raw) {
                if (t->base_simple) goto local_index;
                return count == 3 ? indexed_overlay_triple(t, items, anchor)
                     : count == 2 ? indexed_overlay_pair(t, items, anchor)
                                  : indexed_overlay_other(t, items, count, anchor);
            }
            TcTerm parent = raw & ~TC_PARENT_HAS_SLOT;
            if (parent != anchor) {
                if (parent && parent < t->base_nodes &&
                    has_items_in(t->base_node + parent, t->base_item, items, count))
                    return parent;
                if (!(raw & TC_PARENT_HAS_SLOT) && t->base_simple) goto local_index;
            }
        }
        return count == 3 ? indexed_overlay_triple(t, items, anchor)
             : count == 2 ? indexed_overlay_pair(t, items, anchor)
                          : indexed_overlay_other(t, items, count, anchor);
    }
    uint8_t akind;
    TcTerm parent;
    {
        const TcNode *an = t->node + (anchor - t->base_nodes);
        akind = an->kind;
        parent = (TcTerm)an->value;
    }
    if (akind == TC_EXPRESSION) {
        if (!parent) return new_expression_direct(t, items, count, anchor);
        TcTerm p = parent & ~TC_PARENT_HAS_SLOT;
        if (p != anchor && p >= t->base_nodes &&
            has_items_in(t->node + (p - t->base_nodes), t->item, items, count))
            return p;
    }
local_index:
    return count == 3 ? indexed_triple(t, items, anchor)
         : count == 2 ? indexed_pair(t, items, anchor)
                      : indexed_other(t, items, count, anchor);
}
static __attribute__((noinline)) TcTerm expression_overlay_pair(TcTerms *t, const TcTerm *items, TcTerm anchor) {
    return expression_overlay_n(t, items, 2, anchor);
}
static __attribute__((noinline)) TcTerm expression_overlay_triple(TcTerms *t, const TcTerm *items, TcTerm anchor) {
    return expression_overlay_n(t, items, 3, anchor);
}
static __attribute__((noinline)) TcTerm expression_overlay_other(TcTerms *t, const TcTerm *items,
                                                                 uint32_t count, TcTerm anchor) {
    return expression_overlay_n(t, items, count, anchor);
}

/* The anchor of the items knows the first expression that has it (tc_parent_anchor), and all others are in the index. */
static inline __attribute__((always_inline)) TcTerm expression(TcTerms *t, const TcTerm *items, uint32_t count) {
    TcTerm anchor = tc_largest_item(items, count);
    if (t->base_nodes != 0)
        return count == 3 ? expression_overlay_triple(t, items, anchor)
             : count == 2 ? expression_overlay_pair(t, items, anchor)
                          : expression_overlay_other(t, items, count, anchor);
    uint8_t akind;
    TcTerm parent;
    {
        const TcNode *an = t->node + anchor;
        akind = an->kind;
        parent = (TcTerm)an->value;
    }
    if (akind == TC_EXPRESSION) {
        if (!parent) return new_expression_direct(t, items, count, anchor);
        TcTerm p = parent & ~TC_PARENT_HAS_SLOT;
        if (p != anchor && has_items_in(t->node + p, t->item, items, count)) return p;
    }
    return count == 3 ? indexed_triple(t, items, anchor) : count == 2 ? indexed_pair(t, items, anchor) : indexed_other(t, items, count, anchor);
}

static TcTerm normalize_expression(TcTerms *t, const TcTerm *items, uint32_t count);

TcTerm tc_expression(TcTerms *t, const TcTerm *items, uint32_t count) {
    if (count == 2 && items[0] && items[1] &&
        items[0] < tc_total_nodes(t) && items[1] < tc_total_nodes(t) &&
        (items[0] == t->quote_head || items[0] == t->drop_head)) {
        TcTerm value = inverted_pair(t, items);
        if (value) return value;
    }
    if (t->rest_head && count >= 2 && tc_clause_sequence(t, items[0]) &&
        tc_clause_rest(t, items[count - 1])) {
        t->clause_patterns = true;
        TcTerm value = tc_splice_clauses(t, items, count);
        if (value || t->failed) return value;
    }
    if (t->norm_count && count) return normalize_expression(t, items, count);
    if (count == 3) return expression(t, items, 3);
    if (count == 2) return expression(t, items, 2);
    return expression(t, items, count);
}

static void mark_term_anchor_slot(TcTerms *t, TcTerm term) {
    if (!term || term < t->base_nodes || term >= tc_total_nodes(t)) return;
    TcNode n = t->node[term - t->base_nodes];
    if (n.kind != TC_EXPRESSION || !n.length || (n.ground & TC_NODE_NUMBER)) return;
    TcTerm largest = 0;
    if (n.head & TC_INLINE_FLAG) {
        for (uint32_t i = 0; i < n.length; ++i) {
            TcTerm it = tc_inline_item_words(n.value, n.start, n.head, i);
            if (it > largest) largest = it;
        }
    } else {
        for (uint32_t i = 0; i < n.length; ++i) {
            TcTerm it = t->item[n.start + i];
            if (it > largest) largest = it;
        }
    }
    if (largest && largest >= t->base_nodes && largest < tc_total_nodes(t)) {
        size_t off = largest - t->base_nodes;
        if (t->node[off].kind == TC_EXPRESSION && !tc_expression_has_slot(t->node[off].value)) {
            int64_t oldv = t->node[off].value;
            t->node[off].value = tc_expression_word(tc_expression_label(oldv),
                                                    (TcTerm)oldv | TC_PARENT_HAS_SLOT);
        }
    }
}

bool tc_index_term(TcTerms *t, TcTerm term, uint32_t hash) {
    if (t->compact_index) {
        if (t->extra_keys_len == t->extra_keys_cap) {
            size_t cap = t->extra_keys_cap ? t->extra_keys_cap * 2u : 16u;
            if (cap > SIZE_MAX / sizeof *t->extra_keys) { t->failed = true; return false; }
            TcExtraKey *p = realloc(t->extra_keys, cap * sizeof *p);
            if (!p) { t->failed = true; return false; }
            t->extra_keys = p;
            t->extra_keys_cap = cap;
        }
        bool rehashed = false;
        if (!ensure_compact_room(t, &rehashed)) { t->failed = true; return false; }
        if (!cetta_mam_b10_insert_raw(t->buckets, t->bucket_count, &t->bucket_overflows, hash, term)) {
            t->failed = true;
            return false;
        }
        t->extra_keys[t->extra_keys_len++] = (TcExtraKey){hash, term};
        ++t->indexed;
        t->extra_indexed = true;
        mark_term_anchor_slot(t, term);
        return true;
    }
    if ((t->indexed + 2) * 2 > t->slots && !grow_index(t)) { t->failed = true; return false; }
    size_t i = hash & (t->slots - 1);
    while (t->slot[i]) i = (i + 1) & (t->slots - 1);
    t->slot[i] = ((uint64_t)hash << 32) | term;
    ++t->indexed;
    t->extra_indexed = true;
    mark_term_anchor_slot(t, term);
    return true;
}

TcTerm tc_add_number(TcTerms *t, TcTerm name, uint32_t half, uint32_t hash, bool looked_at) {
    size_t start = t->items;
    if (start > UINT32_MAX - 2 || !reserve(&t->item, &t->item_cap, start + 2)) {
        t->failed = true;
        return 0;
    }
    t->item[start] = name;
    t->item[start + 1] = half;
    t->items = start + 2;
    TcNode node = {.kind = TC_EXPRESSION, .ground = TC_NODE_GROUND | TC_NODE_NUMBER,
                   .binder_flags = TC_INFO_KNOWN | TC_INFO_EDIT_RIGID, .length = 2, .start = (uint32_t)start,
                   .value = tc_expression_word(name, 0), .hash = hash};
    if (t->node[name].kind == TC_SYMBOL) node.head = name;
    TcTerm id = add_node(t, &node);
    if (!id || !(t->compact_index ? index_new(t, SIZE_MAX, hash, id) : tc_index_term(t, id, hash))) return 0;
    if (!looked_at) move_tables(t);
    return id;
}

TcTerms *tc_terms_new_compact(bool compact) {
    TcTerms *t = calloc(1, sizeof *t);
    TcNode none = {0};
    if (!t) return NULL;
    *t = (TcTerms){0};
    TcNode *node = realloc(NULL, 8 * sizeof *node);   /* the generated worklists' first capacity */
    if (!node) { free(t); return NULL; }
    node[0] = none;
    if (compact) {
        CettaMamBucket10 *buckets = calloc(CETTA_MAM_B10_INIT_BUCKETS, sizeof *buckets);
        if (!buckets) { free(node); free(t); return NULL; }
        *t = (TcTerms){.node = node, .nodes = 1, .node_cap = 8,
                       .buckets = buckets, .bucket_count = CETTA_MAM_B10_INIT_BUCKETS,
                       .compact_index = true};
        return t;
    }
    uint64_t *slot = calloc(1024, sizeof *slot);      /* grow_index's first table */
    if (!slot) { free(node); free(t); return NULL; }
    *t = (TcTerms){.node = node, .nodes = 1, .node_cap = 8,
                   .slot = slot, .slots = 1024};
    return t;
}

TcTerms *tc_terms_new(void) {
    TcTerms *t = calloc(1, sizeof *t);
    TcNode none = {0};
    if (!t) return NULL;
    *t = (TcTerms){0};
    TcNode *node = realloc(NULL, 8 * sizeof *node);   /* the generated worklists' first capacity */
    if (!node) { free(t); return NULL; }
    node[0] = none;
    if (tc_terms_default_compact_index()) {
        CettaMamBucket10 *buckets = calloc(CETTA_MAM_B10_INIT_BUCKETS, sizeof *buckets);
        if (!buckets) { free(node); free(t); return NULL; }
        *t = (TcTerms){.node = node, .nodes = 1, .node_cap = 8,
                       .buckets = buckets, .bucket_count = CETTA_MAM_B10_INIT_BUCKETS,
                       .compact_index = true};
        return t;
    }
    uint64_t *slot = calloc(1024, sizeof *slot);      /* grow_index's first table */
    if (!slot) { free(node); free(t); return NULL; }
    *t = (TcTerms){.node = node, .nodes = 1, .node_cap = 8,
                   .slot = slot, .slots = 1024, .norm_open_idx = UINT32_MAX};
    return t;
}

/* Releases the table and every pool it owns. */
static void terms_release(TcTerms *t) {
    if (t->free_binder) t->free_binder(t->idle_binder);
    if (t->free_solver) t->free_solver(t->solver);
    if (t->free_formed) t->free_formed(t->formed);
    tc_digits_free(t->digits);
    free(t->node); free(t->item); free(t->byte); free(t->slot);
    free(t->buckets); free(t->extra_keys);
    free(t->dirty_anchor); free(t->reused);
    free(t->seen); free(t->seen_value); free(t->decided);
    free(t->spelling); free(t->labels); free(t->norm_extra); free(t);
}

void tc_terms_free(TcTerms *t) { if (t) terms_release(t); }

/* Walks.  Terms are shared, so a term can be exponentially larger read as a
 * tree than stored as a graph: (g X X), with X itself (g Y Y), and so on.  A
 * walk over a term therefore records what it found for each subterm and meets
 * every subterm once.  walk_begin starts a walk; a record made in an earlier
 * walk is stale.  The record is only a shortcut: meeting a subterm again would
 * find the same result (every variable in it already met), so a record that
 * cannot be made costs time, never a different answer. */
static void walk_begin(TcTerms *t) {
    if (++t->walk == 0) {   /* the counter wrapped: forget every record */
        if (t->seen) memset(t->seen, 0, t->seen_cap * sizeof *t->seen);
        t->walk = 1;
    }
}

static bool walk_seen(const TcTerms *t, TcTerm id, TcTerm *value) {
    if (id >= t->seen_cap || t->seen[id] != t->walk) return false;
    *value = t->seen_value[id];
    return true;
}

/* Room for the records of the terms below count. */
static bool walk_reserve(TcTerms *t, size_t count) {
    if (count <= t->seen_cap) return true;
    size_t cap = t->seen_cap ? t->seen_cap : 1024;
    while (cap < count) cap *= 2;
    uint32_t *seen = realloc(t->seen, cap * sizeof *seen);
    if (!seen) return false;
    t->seen = seen;
    TcTerm *value_of = realloc(t->seen_value, cap * sizeof *value_of);
    if (!value_of) return false;
    t->seen_value = value_of;
    memset(t->seen + t->seen_cap, 0, (cap - t->seen_cap) * sizeof *t->seen);
    t->seen_cap = cap;
    return true;
}

static void walk_record(TcTerms *t, TcTerm id, TcTerm value) {
    if (!walk_reserve(t, (size_t)id + 1)) return;
    t->seen[id] = t->walk;
    t->seen_value[id] = value;
}

/* The interner is never handed a null pointer: a term without items or bytes
 * points at these. */
static const uint32_t no_items[1];
static const char no_bytes[1];
static const TcCheck no_checks[1];

static TcTerm leaf(TcTerms *t, TcKind kind, int64_t value, bool ground) {
    TcNode probe = {.kind = (uint8_t)kind, .ground = ground, .value = value};
    return intern(t, probe, no_bytes);
}

/* A text that is longer than a length can say is not another, shorter one. */
static TcTerm spelled(TcTerms *t, TcKind kind, const char *bytes, size_t length) {
    if (length > UINT32_MAX) { t->failed = true; return 0; }
    TcNode probe = {.kind = (uint8_t)kind, .ground = 1, .length = (uint32_t)length};
    return intern(t, probe, bytes ? bytes : no_bytes);
}

TcTerm tc_symbol(TcTerms *t, const char *bytes, size_t length) { return spelled(t, TC_SYMBOL, bytes, length); }
TcTerm tc_string(TcTerms *t, const char *bytes, size_t length) { return spelled(t, TC_STRING, bytes, length); }

TcTerm tc_integer(TcTerms *t, int64_t value) {
    return leaf(t, TC_INTEGER, value, true);
}

TcKind tc_number_kind(const char *text, size_t length, int64_t *small) {
    switch (cetta_mam_decimal_integer(text, length, small)) {
    case CETTA_DECIMAL_SMALL: return TC_INTEGER;
    case CETTA_DECIMAL_LARGE: return TC_BIG_INTEGER;
    default: return TC_SYMBOL;
    }
}

TcTerm tc_number(TcTerms *t, const char *text, size_t length) {
    int64_t small = 0;
    TcKind kind = tc_number_kind(text, length, &small);
    if (kind == TC_INTEGER) return tc_integer(t, small);
    if (kind != TC_BIG_INTEGER) return 0;
    bool negative = text[0] == '-';
    size_t i = negative ? 1 : 0;
    while (i < length && text[i] == '0') ++i;
    size_t digits = length - i;
    if (digits > UINT32_MAX - (negative ? 1u : 0u)) { t->failed = true; return 0; }
    TcNode probe = {.kind = TC_BIG_INTEGER, .ground = 1, .length = (uint32_t)digits + (negative ? 1u : 0u)};
    if (!negative || i == 1) return intern(t, probe, negative ? text : text + i);
    char *canonical = malloc(probe.length);
    if (!canonical) { t->failed = true; return 0; }
    canonical[0] = '-';
    memcpy(canonical + 1, text + i, digits);
    TcTerm number = intern(t, probe, canonical);
    free(canonical);
    return number;
}

/* Compare (a + b) and (c + d) by subtracting one decimal place at a time.
 * The signed remainder at each place is between -9 and 9. Its highest
 * nonzero place determines the sign since all the lower places together
 * are smaller. Thus the carry stays small even for two unbounded sums.
 * A missing addend (term 0) stands for the integer zero. */
typedef struct {
    uint64_t magnitude;
    TcTerm term;
    uint32_t first, past;
    int sign;
} IntegerDigits;

static IntegerDigits integer_digits(const TcTerms *t, TcTerm term) {
    if (!term) return (IntegerDigits){0};
    TcNode n = term_node(t, term);
    if (n.kind == TC_BIG_INTEGER) {
        size_t len = 0;
        const char *buf = tc_bytes(t, term, &len);
        bool neg = len && buf[0] == '-';
        return (IntegerDigits){0, term, neg ? 1u : 0u, (uint32_t)len, neg ? -1 : 1};
    }
    uint64_t mag = (uint64_t)n.value;
    return (IntegerDigits){n.value < 0 ? 0 - mag : mag, 0, 0, 0, n.value < 0 ? -1 : 1};
}

static bool has_digit(IntegerDigits n) { return n.magnitude || n.first < n.past; }

static int take_digit(const TcTerms *t, IntegerDigits *n) {
    if (n->first < n->past) {
        --n->past;
        size_t len = 0;
        const char *buf = tc_bytes(t, n->term, &len);
        return n->sign * (buf[n->past] - '0');
    }
    int value = n->sign * (int)(n->magnitude % 10);
    n->magnitude /= 10;
    return value;
}

static int integer_order(const TcTerms *t, TcTerm a, TcTerm b, TcTerm c, TcTerm d) {
    IntegerDigits x = integer_digits(t, a), y = integer_digits(t, b);
    IntegerDigits u = integer_digits(t, c), v = integer_digits(t, d);
    int carry = 0, sign = 0;
    while (has_digit(x) || has_digit(y) || has_digit(u) || has_digit(v)) {
        int column = carry + take_digit(t, &x) + take_digit(t, &y) - take_digit(t, &u) - take_digit(t, &v);
        if (column % 10) sign = column < 0 ? -1 : 1;
        carry = column / 10;
    }
    return carry ? (carry < 0 ? -1 : 1) : sign;
}

TcTerm tc_local(TcTerms *t, uint32_t index) { return leaf(t, TC_LOCAL, index, false); }
TcTerm tc_unknown(TcTerms *t, uint32_t index) { return leaf(t, TC_UNKNOWN, index, false); }
TcTerm tc_issue_name(TcTerms *terms, uint64_t *next) {
    if (*next > INT64_MAX) return 0;
    TcTerm name = leaf(terms, TC_ISSUED, (int64_t)*next, true);
    if (name) ++*next;
    return name;
}

TcTerm tc_binding(TcTerms *t, int64_t operation) {
    TcNode probe = {.kind = TC_BINDING, .ground = 1, .binding = 1, .value = operation};
    t->has_binding = true;
    TcTerm id = intern(t, probe, no_bytes);
    if (operation == TC_BINDER_QUOTE) t->quote_head = id;
    if (operation == TC_BINDER_DROP) t->drop_head = id;
    if (operation == TC_BINDER_TEXT) t->text_marker = true;
    return id;
}

TcKind tc_kind(const TcTerms *t, TcTerm id) { return (TcKind)node_val(t, id).kind; }
uint32_t tc_length(const TcTerms *t, TcTerm id) {
    TcNode n = node_val(t, id);
    return n.kind == TC_EXPRESSION ? n.length : 0;
}
TcTerm tc_item(const TcTerms *t, TcTerm id, uint32_t i) {
    if (id < t->base_nodes) return tc_overlay_item(t, id, i);
    const TcNode *n = t->node + (id - t->base_nodes);
    if (n->head & TC_INLINE_FLAG) return tc_inline_item_words(n->value, n->start, n->head, i);
    return tc_read_item(t, (size_t)n->start + i);
}
const char *tc_bytes(const TcTerms *t, TcTerm id, size_t *length) {
    if (id < t->base_nodes) return tc_overlay_bytes(t, id, length);
    const TcNode *n = t->node + (id - t->base_nodes);
    *length = n->length;
    return t->byte + n->start;
}
int64_t tc_value(const TcTerms *t, TcTerm id) {
    TcNode n = node_val(t, id);
    return n.kind == TC_EXPRESSION ? 0 : n.value;
}
uint32_t tc_index(const TcTerms *t, TcTerm id) { return (uint32_t)tc_value(t, id); }

/* Writes a term, except a list with items of its own: false for that one. */
static bool print_word(const TcTerms *t, TcTerm id, FILE *out) {
    TcNode n = node_val(t, id);
    switch ((TcKind)n.kind) {
    case TC_BIG_INTEGER:
    case TC_SYMBOL: {
        size_t len = 0;
        const char *bytes = tc_bytes(t, id, &len);
        if (n.kind == TC_SYMBOL && tc_name_label(bytes, len)) fputc('\\', out);
        fwrite(bytes, 1, len, out);
        return true;
    }
    case TC_INTEGER: fprintf(out, "%lld", (long long)n.value); return true;
    case TC_LOCAL:   fprintf(out, "$%lld", (long long)n.value); return true;
    case TC_UNKNOWN: fprintf(out, "?%lld", (long long)n.value); return true;
    case TC_ISSUED:  fprintf(out, "ν[%lld]", (long long)n.value); return true;
    case TC_BINDING:
        switch ((TcBinderTag)n.value) {
        case TC_BINDER_LAMBDA: fputs("lam", out); return true;
        case TC_BINDER_APPLY: fputs("@apply", out); return true;
        case TC_BINDER_TEXT: fputs("@text", out); return true;
        case TC_BINDER_QUOTE: fputs("@", out); return true;
        case TC_BINDER_DROP: fputs("*", out); return true;
        default: fputs("binding", out); return true;
        }
    case TC_STRING: {
        size_t len = 0;
        const char *bytes = tc_bytes(t, id, &len);
        fputc('"', out);
        for (size_t i = 0; i < len; i++) {
            char c = bytes[i];
            if (c == '"' || c == '\\') fputc('\\', out);
            fputc(c, out);
        }
        fputc('"', out);
        return true;
    }
    case TC_EXPRESSION:
        if (n.ground & TC_NODE_NUMBER) { tc_digits_print(t, id, out); return true; }
        if (n.length == 2) {
            TcTerm i0 = tc_item(t, id, 0);
            TcTerm i1 = tc_item(t, id, 1);
            TcNode n0 = node_val(t, i0);
            if (n0.kind == TC_BINDING) {
                int64_t op = n0.value;
                TcNode n1 = node_val(t, i1);
                if ((op == TC_BINDER_INDEX || op == TC_BINDER_NAME || op == TC_BINDER_BUILD_FRESH) &&
                    n1.kind == TC_INTEGER) {
                    fprintf(out, "%c%lld", op == TC_BINDER_INDEX ? '^' : op == TC_BINDER_NAME ? '@' : '#',
                            (long long)n1.value);
                    return true;
                }
            }
        }
        return false;
    }
    return true;
}

/* The lists around the place that is written: of each the place of its next
 * item and of its end. */
typedef struct { uint32_t *place; size_t count, capacity; } OpenLists;

bool tc_tuple_escape(const TcTerms *t, TcTerm id) {
    uint32_t count = tc_length(t, id);
    if (!count) return false;
    TcTerm head = tc_item(t, id, 0);
    if (tc_kind(t, head) != TC_SYMBOL) return false;
    size_t n = 0;
    const char *name = tc_bytes(t, head, &n);
    return n == 6 && !memcmp(name, "@tuple", 6);
}

static void print_open(const TcTerms *t, TcTerm id, FILE *out) {
    fputc('(', out);
    if (tc_tuple_escape(t, id)) fputs("@tuple ", out);
}

/* Without memory for an open list: a call for each level. */
static void print_list(const TcTerms *t, TcTerm id, FILE *out) {
    uint32_t len = node_val(t, id).length;
    print_open(t, id, out);
    for (uint32_t i = 0; i < len; i++) {
        if (i) fputc(' ', out);
        else if (len == 2 && tc_escape_head(t, tc_item(t, id, 0))) fputc('\\', out);
        tc_print(t, tc_item(t, id, i), out);
    }
    fputc(')', out);
}

/* The place of the next item of the innermost list, UINT32_MAX at its end,
 * where the list is left. */
static uint32_t next_item(OpenLists *open) {
    size_t list = open->count - 2;
    if (open->place[list] != open->place[list + 1]) return open->place[list]++;
    open->count = list;
    return UINT32_MAX;
}

void tc_print(const TcTerms *t, TcTerm id, FILE *out) {
    if (print_word(t, id, out)) return;
    if (t->base_nodes || t->inline_small) { print_list(t, id, out); return; }
    uint32_t *place = malloc(8 * sizeof *place);
    if (!place) { print_list(t, id, out); return; }
    OpenLists open = {.place = place, .capacity = 8};
    bool opened = true;
    for (;;) {
        if (opened) {
            TcNode n = node_val(t, id);
            opened = tc_push_u32(realloc, &open.place, &open.count, &open.capacity, n.start) &&
                     tc_push_u32(realloc, &open.place, &open.count, &open.capacity, n.start + n.length);
            if (opened) print_open(t, id, out);
            else { open.count -= open.count % 2; print_list(t, id, out); }
        }
        uint32_t next = UINT32_MAX;
        while (open.count && (next = next_item(&open)) == UINT32_MAX) {
            fputc(')', out);
            opened = false;
        }
        if (next == UINT32_MAX) break;
        if (!opened) fputc(' ', out);
        id = t->item[next];
        if (opened && open.place[open.count - 1] - next == 2 && tc_escape_head(t, id)) fputc('\\', out);
        opened = !print_word(t, id, out);
    }
    free(open.place);
}

/* ======================================================================
 * 2. Solutions under construction
 *
 * One solver holds the values chosen so far: for the locals of the rules being
 * matched (each match has its own frame of local slots, starting at its base)
 * and for the unknowns of the state.  Every assignment is recorded on a trail,
 * so that a failed attempt is undone exactly.  An unknown's value never
 * mentions a local: a local that would flow into an unknown is first opened to
 * a fresh unknown of its own (the opening of Core.lean, done on demand).
 * ====================================================================== */

typedef struct TcKernelSolver {
    TcTerm *local;   size_t local_cap;     /* slot -> value, 0 = unassigned   */
    TcTerm *unknown; size_t unknown_cap;   /* index -> value, 0 = unassigned  */
    uint32_t unknowns;                     /* indices in use                  */
    uint32_t closed;                       /* those of the state: each stands for a closed term */
    uint64_t issued;                       /* reserved prefix, restored with the trail */
    uint32_t *trail; size_t trail_len, trail_cap; /* (index << 1) | is-local  */
    uint32_t *work;  size_t work_len, work_cap;   /* unification work list    */
    TcTerm *build;   size_t build_len, build_cap; /* items of the expressions being remade */
    uint32_t *native_out;   size_t native_out_cap;   /* the native term builder's entries */
    uint32_t *native_stack; size_t native_stack_cap; /* its roots and frames, then the entries' terms */
    uint64_t native[TU_FACTS];             /* the native unifier's state words (tcunify.metta) */
    uint64_t native_build[TB_FACTS];       /* the native term builder's (tcbuild.metta) */
    bool failed;
    bool incomplete, unresolved;
    bool open_values;                      /* a value may hold an index that no binder of it binds */
    bool short_values;                     /* a value may have another one with fewer binders beside it */
    bool unfixed;                          /* an equation solved left an unknown of it without a fixed value */
    uint32_t *asked; size_t asked_len, asked_cap; /* the scoped equations so far, as push_pair writes them */
    uint64_t unifications;                 /* work counted: unifications asked */
} Solver;

typedef struct { size_t trail, asked; uint32_t unknowns; bool open_values, short_values, unfixed; uint64_t issued; } Mark;

static Mark mark(const Solver *s) {
    return (Mark){s->trail_len, s->asked_len, s->unknowns, s->open_values, s->short_values, s->unfixed, s->issued};
}

static void undo(Solver *s, Mark m) {
    while (s->trail_len > m.trail) {
        uint32_t e = s->trail[--s->trail_len];
        if (e & 1) s->local[e >> 1] = 0; else s->unknown[e >> 1] = 0;
    }
    s->unknowns = m.unknowns;
    s->issued = m.issued;
    s->asked_len = m.asked;
    s->open_values = m.open_values;
    s->short_values = m.short_values;
    s->unfixed = m.unfixed;
}

/* Room for `count` slots of a table, cleared. */
static bool resize_table(TcTerm **table, size_t *cap, size_t size) {
    TcTerm *grown = realloc(*table, size * sizeof *grown);
    if (!grown) return false;
    memset(grown + *cap, 0, (size - *cap) * sizeof *grown);
    *table = grown;
    *cap = size;
    return true;
}

/* Room for so many entries, and for more where memory has it. */
static bool reserve(TcTerm **table, size_t *cap, size_t count) {
    if (count <= *cap) return true;
    size_t size = *cap ? *cap : 64;
    while (size < count) size *= 2;
    return resize_table(table, cap, size) || resize_table(table, cap, count + count / 8) ||
           (tc_memory_refused() && resize_table(table, cap, count + 1024));
}

static bool assign(Solver *s, bool is_local, uint32_t index, TcTerm value) {
    if (!tc_push_u32(realloc, &s->trail, &s->trail_len, &s->trail_cap,
                     (index << 1) | (is_local ? 1u : 0u))) {
        s->failed = true;
        return false;
    }
    if (is_local) s->local[index] = value; else s->unknown[index] = value;
    return true;
}

static TcTerm fresh_unknown(TcTerms *terms, Solver *s) {
    if (!reserve(&s->unknown, &s->unknown_cap, (size_t)s->unknowns + 1)) {
        s->failed = true;
        return 0;
    }
    s->unknown[s->unknowns] = 0;
    return tc_unknown(terms, s->unknowns++);
}

/* The items of an expression being remade are pushed on the solver's build
 * stack; build_make interns the expression of the items pushed since `from`
 * and pops them.  0 when memory ran out. */
static bool build_push(Solver *s, TcTerm item) {
    if (tc_push_u32(realloc, &s->build, &s->build_len, &s->build_cap, item)) return true;
    s->failed = true;
    return false;
}

static TcTerm build_make(TcTerms *terms, Solver *s, size_t from) {
    TcTerm out = tc_expression(terms, s->build + from, (uint32_t)(s->build_len - from));
    s->build_len = from;
    return out;
}

/* The value of a local slot, of an unknown, and an entry of the work list. */
static inline TcTerm local_at(const Solver *s, size_t slot) { return s->local[slot]; }
static inline TcTerm unknown_at(const Solver *s, size_t index) { return s->unknown[index]; }
static inline uint32_t work_at(const Solver *s, size_t i) { return s->work[i]; }

/* Follows assignments until an unassigned variable or a non-variable. */
static TcTerm walk(const TcTerms *terms, const Solver *s, TcTerm t, uint32_t base) {
    for (TcTerm v = t; v;) {
        t = v;
        TcNode n = term_node(terms, t);
        v = n.kind == TC_LOCAL ? local_at(s, base + (size_t)n.value)
          : n.kind == TC_UNKNOWN ? unknown_at(s, (size_t)n.value) : 0;
    }
    return t;
}

/* The term with each local as the unknown it stands for. An unassigned local is
 * opened to a fresh unknown or, without `opens`, stays as written. */
static TcTerm opened_from(TcTerms *terms, Solver *s, TcTerm t, uint32_t base, bool opens) {
    TcNode n = term_node(terms, t);
    if (n.ground || n.kind == TC_UNKNOWN) return t;
    if (n.kind == TC_LOCAL) {
        uint32_t slot = base + (uint32_t)n.value;
        if (local_at(s, slot) || !opens) return local_at(s, slot) ? local_at(s, slot) : t;
        TcTerm u = fresh_unknown(terms, s);
        return u && assign(s, true, slot, u) ? u : 0;
    }
    TcTerm out = 0;
    if (walk_seen(terms, t, &out)) return out;
    size_t from = s->build_len;
    for (uint32_t i = 0; i < n.length; i++)
        if (!build_push(s, opened_from(terms, s, term_item(terms, n.start + i), base, opens))) return 0;
    out = build_make(terms, s, from);
    if (out) walk_record(terms, t, out);
    return out;
}

/* As resolve_from and close_from, where a value may hold an index that no binder
 * of it binds: what such an index means depends on the binders above the value. */
static TcTerm scoped_instance(TcTerms *terms, Solver *s, TcTerm t, uint32_t base, bool opens) {
    TcTerm open = opened_from(terms, s, t, base, opens);
    TcTerm out = open ? tc_scoped_instance(terms, open, s->unknown, s->unknowns) : 0;
    if (!out) s->failed = true;
    return out;
}

/* The term with every assignment applied; unassigned locals stay as written. */
static TcTerm resolve_from(TcTerms *terms, Solver *s, TcTerm t, uint32_t base) {
    if (s->open_values) return scoped_instance(terms, s, t, base, false);
    TcTerm done = 0;
    if (walk_seen(terms, t, &done)) return done;
    TcTerm at = walk(terms, s, t, base);
    TcNode n = term_node(terms, at);
    if (n.ground || n.kind != TC_EXPRESSION) return at;
    size_t from = s->build_len;
    for (uint32_t i = 0; i < n.length; i++)
        if (!build_push(s, resolve_from(terms, s, term_item(terms, n.start + i), base))) return 0;
    TcTerm out = build_make(terms, s, from);
    if (out) walk_record(terms, t, out);
    return out;
}

static bool tc_kernel_output(TcTerms *,Solver *,const TcTerm *,size_t,uint32_t,bool,TcTerm *);

/* The machine code reads the items of a term where they lie, and there a number has none for its half. */
static bool native_kernel(const TcTerms *terms) {
    return cetta_kernel_requested()==CETTA_KERNEL_X86 && tc_has_item_offsets(terms) && !terms->digits && !terms->norm_count && !tc_flexible_patterns(terms);
}

static TcTerm resolve(TcTerms *terms, Solver *s, TcTerm t, uint32_t base) {
    if (term_node(terms,t).ground) return t;
    if (!terms->has_binding && native_kernel(terms)) {
        TcTerm result=0;
        return tc_kernel_output(terms,s,&t,1,base,false,&result) ? result : 0;
    }
    if (cetta_kernel_note_c) cetta_kernel_note_c();
    walk_begin(terms);
    return resolve_from(terms, s, t, base);
}

/* As resolve, and every unassigned local is opened to a fresh unknown.  (Nodes
 * are read by value: the table may move when a term is made.) */
static TcTerm close_from(TcTerms *terms, Solver *s, TcTerm t, uint32_t base) {
    if (s->open_values) return scoped_instance(terms, s, t, base, true);
    TcTerm done = 0;
    if (walk_seen(terms, t, &done)) return done;
    TcTerm at = walk(terms, s, t, base);
    TcNode n = term_node(terms, at);
    if (n.ground || n.kind == TC_UNKNOWN) return at;
    if (n.kind == TC_LOCAL) {   /* met again, it walks to this unknown */
        uint32_t slot = base + (uint32_t)n.value;
        TcTerm u = fresh_unknown(terms, s);
        return u && assign(s, true, slot, u) ? u : 0;
    }
    size_t from = s->build_len;
    for (uint32_t i = 0; i < n.length; i++)
        if (!build_push(s, close_from(terms, s, term_item(terms, n.start + i), base))) return 0;
    TcTerm out = build_make(terms, s, from);
    if (out) walk_record(terms, t, out);
    return out;
}

static TcTerm close_term(TcTerms *terms, Solver *s, TcTerm t, uint32_t base) {
    if (term_node(terms,t).ground) return t;
    if (!terms->has_binding && native_kernel(terms)) {
        TcTerm result=0;
        return tc_kernel_output(terms,s,&t,1,base,true,&result) ? result : 0;
    }
    if (cetta_kernel_note_c) cetta_kernel_note_c();
    walk_begin(terms);
    return close_from(terms, s, t, base);
}

/* Whether the variable `var` (at `base`) occurs in t (at `tbase`).  A subterm
 * met before did not contain it: the search would have stopped there. */
static bool occurs_in(TcTerms *terms, const Solver *s, TcTerm var, uint32_t base, TcTerm t,
                      uint32_t tbase) {
    TcTerm done = 0;
    if (walk_seen(terms, t, &done)) return false;
    TcTerm at = walk(terms, s, t, tbase);
    TcNode n = term_node(terms, at);
    if (at == var) return n.kind == TC_UNKNOWN || tbase == base;
    if (n.ground || n.kind != TC_EXPRESSION) return false;
    for (uint32_t i = 0; i < n.length; i++)
        if (occurs_in(terms, s, var, base, term_item(terms, n.start + i), tbase)) return true;
    walk_record(terms, t, 0);
    return false;
}

static bool occurs(TcTerms *terms, const Solver *s, TcTerm var, uint32_t base, TcTerm t,
                   uint32_t tbase) {
    walk_begin(terms);
    return occurs_in(terms, s, var, base, t, tbase);
}

/* Assigns the unassigned variable v (at vbase) the term t (at tbase). */
static bool bind(TcTerms *terms, Solver *s, TcTerm v, uint32_t vbase, TcTerm t, uint32_t tbase) {
    TcNode vn = term_node(terms, v), tn = term_node(terms, t);
    bool local = vn.kind == TC_LOCAL, settled = tn.ground || tn.kind == TC_UNKNOWN;
    uint32_t index = (uint32_t)vn.value + (local ? vbase : 0);
    if (local) {
        if (settled) return assign(s, true, index, t);
        if (tbase == vbase)   /* a term of the same rule's frame */
            return !occurs(terms, s, v, vbase, t, tbase) && assign(s, true, index, t);
        TcTerm closed = close_term(terms, s, t, tbase);
        return closed && assign(s, true, index, closed);
    }
    TcTerm closed = tn.ground ? t : close_term(terms, s, t, tbase);
    if (!closed) return false;
    if (!term_node(terms, closed).ground && occurs(terms, s, v, 0, closed, 0)) return false;
    return assign(s, false, index, closed);
}

static bool push_pair(Solver *s, TcTerm a, uint32_t abase, TcTerm b, uint32_t bbase) {
    if (tc_push_u32(realloc, &s->work, &s->work_len, &s->work_cap, a) &&
        tc_push_u32(realloc, &s->work, &s->work_len, &s->work_cap, abase) &&
        tc_push_u32(realloc, &s->work, &s->work_len, &s->work_cap, b) &&
        tc_push_u32(realloc, &s->work, &s->work_len, &s->work_cap, bbase))
        return true;
    s->failed = true;
    return false;
}

/* Extends the assignments so that a (at abase) and b (at bbase) are equal, or
 * fails.  A failure may leave assignments behind: the caller undoes to a mark. */
static bool unify_c(TcTerms *terms, Solver *s, TcTerm a, uint32_t abase, TcTerm b, uint32_t bbase) {
    size_t floor = s->work_len;
    if (!push_pair(s, a, abase, b, bbase)) { s->work_len = floor; return false; }
    while (s->work_len > floor) {
        s->work_len -= 4;
        size_t top = s->work_len;
        abase = work_at(s, top + 1);
        bbase = work_at(s, top + 3);
        a = walk(terms, s, work_at(s, top), abase);
        b = walk(terms, s, work_at(s, top + 2), bbase);
        TcNode an = term_node(terms, a), bn = term_node(terms, b);
        /* one term is equal to itself unless it mentions locals of two frames */
        if (a == b && (abase == bbase || an.ground || an.kind == TC_UNKNOWN)) continue;
        bool ok;
        if (an.kind == TC_LOCAL) ok = bind(terms, s, a, abase, b, bbase);
        else if (bn.kind == TC_LOCAL) ok = bind(terms, s, b, bbase, a, abase);
        else if (an.kind == TC_UNKNOWN) ok = bind(terms, s, a, abase, b, bbase);
        else if (bn.kind == TC_UNKNOWN) ok = bind(terms, s, b, bbase, a, abase);
        else if (an.kind == TC_EXPRESSION && bn.kind == TC_EXPRESSION &&
                 an.length == bn.length) {
            ok = true;
            for (uint32_t i = an.length; ok && i-- > 0;)
                ok = push_pair(s, term_item(terms, an.start + i), abase,
                               term_item(terms, bn.start + i), bbase);
        } else ok = false;   /* distinct constants, or shapes that differ */
        if (!ok) { s->work_len = floor; return false; }
    }
    return true;
}

#include "tcalc_kernel.c"

static TcScopedVerdict scoped_request(TcTerms *terms, Solver *s, RunBudget *budget, TcScopedRequest request,
                                      TcTerm left, TcTerm right, TcTerm *values, uint32_t *total) {
    uint64_t before = budget->limit - budget->spent;
    uint64_t remaining = before ? before - 1 : 0;
    TcScopedVerdict answer = tc_scoped_request(terms, request, left, right, s->unknowns,
                                                values, total, &remaining);
    budget->spent += before - remaining;
    if (answer == TC_SCOPED_NO_MEMORY) s->failed = true;
    if (answer == TC_SCOPED_UNDECIDED) s->unresolved = true;
    if (answer == TC_SCOPED_UNDECIDED || answer == TC_SCOPED_EXHAUSTED) s->incomplete = true;
    return answer;
}

/* Whether some index of t may have no binder in t. */
static bool open_term(const TcTerms *terms, TcTerm t) {
    TcNode n = term_node(terms, t);
    return tc_has_binding(terms, t) &&
           (!(n.binder_flags & TC_INFO_KNOWN) || n.loose || (n.binder_flags & TC_INFO_RANGE_HIGH));
}

/* Whether the equations asked so far may have a solution together. */
static bool may_agree(TcTerms *terms, Solver *s, RunBudget *budget) {
    size_t from = s->build_len;
    TcTerm side[2] = {0};
    for (size_t k = 0; k < 2; ++k) {
        for (size_t i = 2 * k; i < s->asked_len; i += 4) {
            walk_begin(terms);
            if (!build_push(s, opened_from(terms, s, s->asked[i], s->asked[i + 1], false))) return true;
        }
        side[k] = build_make(terms, s, from);
    }
    uint32_t total = s->unknowns;
    TcTerm *values = calloc(total ? total : 1, sizeof(*values));
    if (!side[0] || !side[1] || !values) { s->failed = true; free(values); return true; }
    bool refused = scoped_request(terms, s, budget, TC_SCOPED_SOLVE, side[0], side[1], values, &total) ==
                   TC_SCOPED_REFUSED;
    free(values);
    return !refused;
}

/* A term with the text of its values written out. An unknown of the state is its own text, since it
 * stands for a closed term. The request is open where no term says what the text is, a value known
 * in part being copied. */
static TcTerm known_text(TcTerms *terms, Solver *s, TcTerm term) {
    term = tc_scoped_text(terms, term, s->closed);
    if (!term && !terms->failed) s->incomplete = true;
    return term;
}

/* A side of an equation under the values so far. */
static TcTerm equation_side(TcTerms *terms, Solver *s, TcTerm t, uint32_t base) {
    TcTerm side = close_term(terms, s, t, base);
    return side ? known_text(terms, s, side) : 0;
}

static bool remember_equation(Solver *s, TcTerm a, uint32_t abase, TcTerm b, uint32_t bbase) {
    if (tc_push_u32(realloc, &s->asked, &s->asked_len, &s->asked_cap, a) &&
        tc_push_u32(realloc, &s->asked, &s->asked_len, &s->asked_cap, abase) &&
        tc_push_u32(realloc, &s->asked, &s->asked_len, &s->asked_cap, b) &&
        tc_push_u32(realloc, &s->asked, &s->asked_len, &s->asked_cap, bbase)) return true;
    s->failed = true;
    return false;
}

static bool unify_scoped(TcTerms *terms, Solver *s, RunBudget *budget,
                         TcTerm a, uint32_t abase, TcTerm b, uint32_t bbase) {
    Mark start = mark(s);
    TcTerm left = equation_side(terms, s, a, abase), right = equation_side(terms, s, b, bbase);
    if (!left || !right) { undo(s, start); return false; }
    uint32_t count = s->unknowns, total = count;
    TcTerm *values = calloc(count ? count : 1, sizeof(*values));
    if (!values) { s->failed = true; undo(s, start); return false; }
    TcScopeCapture tail = tc_scoped_continuation(terms, left, right);
    bool separate = tail.slot && !occurs(terms, s, tail.slot, 0, tail.pattern, 0) &&
                    !occurs(terms, s, tail.slot, 0, right, 0);
    TcScopedVerdict answer = scoped_request(terms, s, budget, TC_SCOPED_SOLVE,
                                           separate ? tail.pattern : left,
                                           separate ? tail.subject : right, values, &total);
    bool ok = answer == TC_SCOPED_ADMITTED;
    if (ok && separate) values[tc_index(terms, tail.slot)] = tail.closure;
    if (!remember_equation(s, a, abase, b, bbase)) ok = false;
    /* With another value from an equation before, this one may have a solution. */
    if (answer == TC_SCOPED_REFUSED && s->short_values && !s->failed && may_agree(terms, s, budget))
        s->incomplete = true;
    while (ok && s->unknowns < total) ok = fresh_unknown(terms, s) != 0;
    for (uint32_t i = 0; ok && i < count; ++i) {
        if (unknown_at(s, i)) continue;
        s->unfixed = s->unfixed || !tc_ground(terms, values[i]);
        if (tc_kind(terms, values[i]) == TC_UNKNOWN && tc_index(terms, values[i]) == i) continue;
        ok = assign(s, false, i, values[i]);
        s->open_values = s->open_values || open_term(terms, values[i]);
        s->short_values = s->short_values || tc_scoped_shorter_form(terms, values[i]);
        if (terms->failed) { s->failed = true; ok = false; break; }
    }
    free(values);
    if (!ok) undo(s, start);
    return ok;
}

static void solver_free(Solver *s) {
    free(s->local); free(s->unknown); free(s->trail); free(s->work); free(s->build);
    free(s->native_out); free(s->native_stack); free(s->asked);
}

/* ======================================================================
 * 3. States up to identities
 *
 * A state is a bag of atoms.  Its canonical form lists the atoms sorted by head
 * and length (so the atoms a pattern can meet are one run of the list), with
 * its unknowns renamed 0, 1, ... in order of first appearance.  Two states with
 * one canonical form are one state: the identities of occurrences and the
 * names of unknowns carry no meaning.  The renaming is decided by the atoms'
 * shapes with unknowns blanked out, which identifies every pair of equal
 * states except some whose atoms differ only in how their unknowns are shared;
 * those are kept apart (counted twice, never merged wrongly).
 *
 * A state is kept as its atoms of fixed terms, a persistent map that shares
 * every node off the paths a step changed with the state it was made from
 * (tcalc_trie.c), and its atoms with unknowns in canonical form; its identity is
 * an incremental multiset hash, confirmed by comparing the maps.  The
 * representation, the canonical forms and the table of states, is
 * tcalc_store.c, included below with that of section 4.
 * ====================================================================== */

/* ======================================================================
 * 4. Rules and programs
 *
 * A program is a set of rules, each with its take and read patterns, its
 * tells, its checks and its made atoms, the rule's unknowns numbered by first
 * appearance (RuleSyntax/Core.lean: Rule, Program).  A rule equal to another
 * up to the names of its unknowns is that rule again.  The program's pools and
 * a firing's view of a rule are in tcalc_store.c.
 * ====================================================================== */

#include "tcalc_store.c"
#include "tcalc_plan.c"

/* ======================================================================
 * 5. One firing: matching, admission, result
 * ====================================================================== */

/* The firings met by an exploration under step one, each by its state, its
 * rule and the atom terms it selects (section 7, "Independent firings"). */
typedef struct {
    uint32_t *firing; size_t firings, firing_cap;   /* four words each: state, rule,
                                                       first term, successor */
    TcTerm *term; size_t terms, term_cap;            /* the atom terms each selects */
    uint32_t *slot; size_t slots;                    /* hash index: firing + 1, 0 empty */
    uint32_t *first; size_t firsts;                  /* state -> 1 + the firing that
                                                        first reached it, 0 none */
} Fired;

/* The store being matched (the view): a state of the table, the one store of
 * a run by delta (VIEW_ONE), or a store of no state (VIEW_BARE: the atoms
 * present partway through a round, section 6), whose indexes are not made.
 * Its atoms with unknowns are copied out of the table, which may grow while
 * the view is matched. */
enum { VIEW_ONE = UINT32_MAX - 1, VIEW_BARE = UINT32_MAX };

typedef struct {
    uint32_t atoms;       /* its atoms of fixed terms: a map (tcalc_store.c)       */
    uint32_t state;       /* its state, VIEW_ONE or VIEW_BARE                       */
    uint64_t sum;         /* the hash sum of its atoms of fixed terms              */
    uint32_t size;        /* its atoms, copies counted                             */
    uint32_t unknowns;    /* the unknowns its atoms mention: 0 .. unknowns-1       */
    TcTerm *loose; size_t looses, loose_cap;   /* its atoms with unknowns, canonical */
    TcTerm *shape; size_t shape_cap;           /* their shapes                       */
    uint32_t *copy; size_t copy_cap;           /* the copies before each of them     */
} View;

/* An occurrence of an atom: the atom's term and which of its copies, packed as
 * copy << 32 | term.  Distinct occurrences are distinct presences in the
 * state, whatever their terms (Core.lean: an occurrence has an identity of its
 * own). */
typedef uint64_t Occurrence;
#define NO_OCCURRENCE UINT64_MAX
static inline Occurrence occurrence(TcTerm atom, uint32_t copy) { return (uint64_t)copy << 32 | atom; }
static inline TcTerm occurrence_atom(Occurrence o) { return (TcTerm)o; }

/* Occurrences counted: an open-addressing table, key 0 empty (no atom is term
 * 0).  A key whose count falls to 0 stays, counted 0. */
typedef struct {
    Occurrence *key; size_t key_cap;
    uint32_t *count; size_t count_cap;
    size_t used;
} Occurrences;

static inline uint32_t occurrences_count(const Occurrences *s, Occurrence o) {
    if (!s->key_cap) return 0;
    size_t mask = s->key_cap - 1;
    for (size_t h = hash_atom((TcTerm)(o ^ (o >> 29))) & mask; s->key[h]; h = (h + 1) & mask)
        if (s->key[h] == o) return s->count[h];
    return 0;
}

/* Adds delta to the occurrence's count; false when memory ran out. */
static bool occurrences_add(Occurrences *s, Occurrence o, uint32_t delta) {
    if ((s->used + 1) * 2 > s->key_cap) {
        size_t cap = s->key_cap ? s->key_cap * 2 : 16;
        Occurrence *key = calloc(cap, sizeof *key);
        uint32_t *count = calloc(cap, sizeof *count);
        if (!key || !count) { free(key); free(count); return false; }
        for (size_t i = 0; i < s->key_cap; i++) {
            if (!s->key[i]) continue;
            size_t h = hash_atom((TcTerm)(s->key[i] ^ (s->key[i] >> 29))) & (cap - 1);
            while (key[h]) h = (h + 1) & (cap - 1);
            key[h] = s->key[i];
            count[h] = s->count[i];
        }
        free(s->key); free(s->count);
        s->key = key;
        s->count = count;
        s->key_cap = s->count_cap = cap;
    }
    size_t mask = s->key_cap - 1, h = hash_atom((TcTerm)(o ^ (o >> 29))) & mask;
    for (; s->key[h]; h = (h + 1) & mask)
        if (s->key[h] == o) { s->count[h] += delta; return true; }
    s->key[h] = o;
    s->count[h] = delta;
    s->used++;
    return true;
}

static void occurrences_clear(Occurrences *s) {
    if (s->used) {
        memset(s->key, 0, s->key_cap * sizeof *s->key);
        memset(s->count, 0, s->count_cap * sizeof *s->count);
    }
    s->used = 0;
}

static void occurrences_free(Occurrences *s) { free(s->key); free(s->count); }

/* Candidate deltas for one ground step-one expansion of observe=run or
 * observe=final, compared by the multiset lexicographic delta law without
 * materializing intermediate trie states.  Under canonical schedule only the
 * running minimum is kept; under rotating schedule distinct canonical reduced
 * deltas are deduplicated in a flat pool. */
typedef struct {
    bool active;
    bool rotating;
    bool fallback;
    bool has_best;
    bool top_ready;
    uint32_t max_takes;
    TcTerm *top_atom; size_t top_len, top_atom_cap;
    uint32_t *top_cnt; size_t top_cnt_cap;
    TcTerm *tmp_t; size_t tmp_t_cap;
    TcTerm *tmp_m; size_t tmp_m_cap;
    TcTerm *best_t; size_t best_t_len, best_t_cap;
    TcTerm *best_m; size_t best_m_len, best_m_cap;
    Occurrence *best_raw_t; size_t best_raw_t_len, best_raw_t_cap;
    TcTerm *best_raw_m; size_t best_raw_m_len, best_raw_m_cap;
    TcSpelling best_labels;
    uint32_t best_rule;
    Occurrence *best_pick; size_t best_pick_len, best_pick_cap;
    uint32_t *meta; size_t metas, meta_cap;
    TcTerm *pool_t; size_t pool_ts, pool_t_cap;
    TcTerm *pool_m; size_t pool_ms, pool_m_cap;
    Occurrence *pool_rt; size_t pool_rts, pool_rt_cap;
    TcTerm *pool_rm; size_t pool_rms, pool_rm_cap;
    Occurrence *pool_pk; size_t pool_pks, pool_pk_cap;
    uint32_t *slot; size_t slots;
    uint32_t *order; size_t order_cap;
    uint32_t *seen; size_t seen_cap;
} DeltaRun;

static void delta_run_free(DeltaRun *d) {
    free(d->top_atom); free(d->top_cnt);
    free(d->tmp_t); free(d->tmp_m);
    free(d->best_t); free(d->best_m);
    free(d->best_raw_t); free(d->best_raw_m); free(d->best_pick);
    free(d->meta); free(d->pool_t); free(d->pool_m);
    free(d->pool_rt); free(d->pool_rm); free(d->pool_pk);
    free(d->slot); free(d->order); free(d->seen);
}
/* Admission and publication often normalize the same scoped product.
 * The table holds immutable terms for one run. An open answer also
 * records how far it extended the numbering of unknowns. */
typedef struct {
    TcTerm input, output;
    uint32_t unknowns, total;
    uint64_t work;
} NormalProduct;

/* The cursor of a probe over a view (see "The atoms a probe meets"). */
typedef struct {
    TrieCursor ground;            /* the atoms of fixed terms: one range of a map,
                                     or (every) the runs of the atoms map in order  */
    bool open;                    /* the range is open                              */
    bool every;                   /* every run of the atoms map, in order           */
    uint32_t order_at;            /* every: the next run in the order of runs       */
    TcTerm g;                     /* the atom of fixed terms next (0: none left)    */
    uint32_t g_copies, g_copy;
    uint32_t lo[2], hi[2];        /* the atoms with unknowns met: two ranges of the
                                     view's, in canonical order                     */
    uint32_t keys;                /* the keys met, for passing atoms with unknowns  */
    uint32_t path[INDEX_PATHS];
    TcTerm key[INDEX_PATHS];
    Occurrence bound;             /* only the occurrences from it on, in canonical
                                     order (NO_OCCURRENCE: every one)               */
    TcTerm bound_shape;
} Candidates;

/* One of a transform's plans while it runs. The choices still open in it
 * are the explorer's (choice[]), the innermost last. The cursor of the
 * innermost probe is here, and those of the probes around it wait there. */
typedef struct PlanChoice PlanChoice;
typedef struct {
    Candidates atoms;
    DeltaCursor window;
    uint32_t probe;       /* the innermost probe's choice + 1, 0 when none is open */
    uint32_t rule, plan;
    uint32_t entry;       /* by delta: the pattern the delta's atoms enter by; UINT32_MAX: none */
    uint32_t delta_lo, size;
    TcTerm seed;          /* one closed operand, already present in the new multiset */
    uint32_t at, open;    /* the step the plan is at, and its open choices */
    bool live, back;      /* it is not over; the innermost choice is made anew */
} PlanRun;

/* The matches of one state while they are collected: the numbers of its
 * transforms, first those below `prefix` and then the explorer's actors. */
typedef struct {
    PlanRun plan;
    size_t before;        /* the matches met before the current transform's */
    size_t prefix, end;
    size_t at;
    uint32_t span;
    uint64_t keep;
    bool filtered, active;
} MemberScan;

/* The work of one exploration.  It holds the program's term table for its
 * duration (tc_explore and tc_successors hand it over and take it back), a
 * view of the program and a copy of the interpretation, so that the matching
 * below reaches every array it uses through the explorer. */
typedef struct {
    TcTerms *terms;
    ProgramView program;
    TcReflection reflection;
    uint32_t *actors; size_t actor_cap;
    bool dynamic, inspecting;
    TcInterpretation how;
    NormalProduct product;
    Solver solver;
    Trie trie;             /* the nodes of every map of atoms the exploration holds */
    uint32_t slot_view, slot_atoms, slot_map;
    bool slot_current, slot_valid;
    uint64_t reconsider;   /* potentially enabled readers on the current path */
    Places places;         /* the runs and indexes met                              */
    StateTable states;
    /* the store being matched; whether its atoms mention no unknown; its state's
     * index (UINT32_MAX outside the exploration); the entry view kept while a
     * round's check reads the atoms present partway through (section 6) */
    View view;
    bool ground;
    uint32_t at;
    View present;
    /* the bag being fitted (section 6): the occurrences its members take, and
     * those they read, counted per member */
    Occurrences taken, read;
    /* step one: the firings met, kept while `derive` (below); and whether a
     * shortcut, compared, ever found another successor than the full one */
    Fired fired;
    bool derive, disagreed;
    bool scheduling;  /* collect closed changes, defer the successor store */
    bool joint;       /* remember product ranges for closed joint choices */
    bool classified, fixed_changes;
    uint32_t *revive; size_t revivals, revive_cap; /* previously seen tuples offered again */
    /* shortcuts checked or sampled: the observations of each kind met, and the
     * verdicts of those compared (shortcut_compared, shortcut_verdict) */
    uint64_t shortcut_met[TC_SHORTCUT_POINTS], shortcut_agreed[TC_SHORTCUT_POINTS],
             shortcut_disagreements[TC_SHORTCUT_POINTS], shortcut_uncovered[TC_SHORTCUT_POINTS];
    TcTerm *key; size_t key_cap;   /* scratch: the atom terms of the match decided */
    /* the matches at it the discipline can use (match_from) */
    TcMember *member; size_t members, member_cap;
    TcSpelling *member_spelling; size_t member_spellings, member_spelling_cap;
    TcSpelling last_spelling;
    Occurrence *selection; size_t selections, selection_cap;
    /* The selected term and its occurrence spelling occupy consecutive
     * words. Neither changes the identity of the consumed occurrence. */
    TcTerm *selection_view; size_t selection_view_cap;
    /* those matches by their rule and the atom terms they select: member index
     * + 1 per slot, 0 empty (see known_selection) */
    uint32_t *known; size_t known_cap, known_used;
    /* scratch: the atoms of a successor under construction */
    TcTerm *next; size_t next_len, next_cap;
    TcSpelling next_labels;
    /* the selection being chosen: an occurrence for each pattern */
    Occurrence *pick; size_t pick_cap;
    TcTerm *pick_view; size_t pick_view_cap;
    TcTerm tell_view;
    /* the match being decided (the protocol tc_fire): its rule, as stored and
     * as an index, and the mark of the trail before its tells */
    TcStoredRule fire; uint32_t fire_rule; Mark fire_mark;
    RunBudget budget;   /* units of work: states expanded, bags examined, orders tried */
    bool out_of_memory;
    /* backend x86-flat: each rule's packed plan, the selected atoms packed four
     * words an atom, and whether the decider ever gave no verdict */
    struct FlatPlan *plans; size_t plans_len;
    uint32_t *flat_words; size_t flat_words_cap;
    bool flat_failed;
    uint32_t *batch_cursor; size_t batch_cursor_cap;
    uint32_t *batch_output; size_t batch_output_cap;
    uint64_t batch_used;
    /* the resident batch's atoms: the runs its rule meets, each copy, and each
     * one's occurrence */
    uint32_t *batch_atom; size_t batch_atoms, batch_atom_cap;
    Occurrence *batch_occurrence; size_t batch_occurrences, batch_occurrence_cap;
    /* tc_decide: the host's store the match is decided over (0 for the
     * explorer's own states), the selection, how the store answered (READY
     * until a cursor or an import fails) and how the host's commit went */
    TcStoreOps store;
    bool has_store;
    const TcOccurrence *selected;
    TcFiringImage *image;
    TcStoreStatus store_status;
    TcCommitStatus commit;
    /* scratch of a successor: its atoms with unknowns, their shapes, the
     * changes of its atoms of fixed terms (atom, copies added), the
     * occurrences gone, and atoms listed */
    TcTerm *loose_next; size_t loose_nexts, loose_next_cap;
    TcTerm *shape_next; size_t shape_next_cap;
    uint32_t *change; size_t changes, change_cap;
    Occurrence *gone; size_t gones, gone_cap;
    TcTerm *listed; size_t listed_len, listed_cap;
    /* step every over a set store, of a program that propagates, from a
     * state of fixed terms (section 7, tcalc_delta.c): whether the run is
     * kept in one store, and the store; an admitted match then adds the atoms
     * it makes to `next` */
    bool delta;
    DeltaStore delta_store;
    DeltaRun delta_run;
    /* while a rule's plan runs: whether its steps decide its checks (the
     * protocol then asks none), its open choices and the decisions taken in
     * the collections they read */
    bool plan_checked;
    PlanChoice *choice; size_t choice_cap;
    TcCollectionSearch align;
    /* whether every choice of a plan ends a visit, and the matches of the
     * state such visits go on with */
    bool single_probe;
    MemberScan scan;
    /* some atom of fixed terms is no operation, or has something left to
     * compute: then a pattern is compared with every atom */
    bool every_atom;
    bool reserves_names, collection_views, private_names;
    /* Pre-normalized rule templates and halt atoms when normalization laws are active. */
    TcTerm *norm_term; size_t norm_terms;
    uint64_t *norm_check; size_t norm_checks;
    TcTerm *norm_halt; size_t norm_halts;
    TcSpelling *norm_products; size_t norm_products_len;
    TcNormSnapshot norm_saved;
    bool norm_pushed;
    /* work counted, for growth gates (tcalc_core.h): atoms a pattern was
     * unified with while matching, matches decided, and the rule patterns a
     * matching started from */
    uint64_t met, decided, tried;
    HeadPaths heads;
    const uint64_t *rule_masks; size_t mask_words;
    bool independent, pending, outstanding;
    uint32_t first_witness;   /* state number, in exhaustive recording only */
} Explorer;

static inline TcTerm explorer_make(const Explorer *x, const TcStoredRule *r, uint32_t k) {
    size_t idx = (size_t)r->terms + r->takes + r->reads + 2 * (size_t)r->tells + k;
    return idx < x->norm_terms ? x->norm_term[idx] : x->program.term[idx];
}

static inline TcSpelling explorer_make_products(const Explorer *x, uint32_t rule, const TcStoredRule *r) {
    return x->norm_products && rule < x->norm_products_len ? x->norm_products[rule] : r->products;
}

static inline TcCheck explorer_check(const Explorer *x, const TcStoredRule *r, uint32_t i) {
    size_t off = 4 * ((size_t)r->checks + i);
    if (off < x->norm_checks) {
        const uint64_t *w = x->norm_check + off;
        return (TcCheck){(TcCheckKind)w[0], (TcTerm)w[1], (TcTerm)w[2], w[3]};
    }
    const uint64_t *w = x->program.check + off;
    return (TcCheck){(TcCheckKind)w[0], (TcTerm)w[1], (TcTerm)w[2], w[3]};
}

static inline TcTerm explorer_halt(const Explorer *x, size_t i) {
    return x->norm_halt ? x->norm_halt[i] : x->program.halt[i];
}

/* External imports may introduce a binder at any time. A closed
 * algebraic program has only substitutions of its actual inputs. */
static bool scoped_explorer(const Explorer *x) {
    return x->program.judgments || x->how.conditions ||
           (!x->program.binding_free && x->terms->has_binding);
}

/* Whether a pattern fits a fixed term, as far as the constructors and the
 * values of its locals say it. Terms with nothing left to compute are equal
 * only if they are one term. What depends on more than that is ASKED of the
 * solver. A pattern that does not fit can leave values of its locals. */
typedef enum { FITS_NOT, FITS, FITS_ASKED } Fit;

/* A local applied to all variables of the abstractions around it, in their
 * order, stands for the whole abstraction. The local, or 0. */
static TcTerm abstracted_local(const TcTerms *terms, TcTerm pattern, uint32_t *binders) {
    *binders = 0;
    while (tc_binder_tag(terms, pattern) == TC_BINDER_LAMBDA && tc_length(terms, pattern) == 2) {
        pattern = tc_item(terms, pattern, 1);
        ++*binders;
    }
    uint32_t length = tc_length(terms, pattern);
    if (!*binders || tc_binder_tag(terms, pattern) != TC_BINDER_APPLY || length != *binders + 2 ||
        tc_kind(terms, tc_item(terms, pattern, 1)) != TC_LOCAL) return 0;
    for (uint32_t i = 2; i < length; ++i) {
        TcTerm variable = tc_item(terms, pattern, i);
        if (tc_binder_tag(terms, variable) != TC_BINDER_INDEX ||
            tc_value(terms, tc_item(terms, variable, 1)) != (int64_t)(length - 1 - i)) return 0;
    }
    return tc_item(terms, pattern, 1);
}

static Fit fit_local(TcTerms *terms, Solver *s, TcTerm local, uint32_t base, TcTerm term) {
    if (open_term(terms, term)) return FITS_ASKED;
    TcTerm known = walk(terms, s, local, base);
    if (known == local) return assign(s, true, base + (uint32_t)tc_value(terms, local), term) ? FITS : FITS_NOT;
    if (known == term) return FITS;
    return tc_fixed_form(terms, known) && tc_fixed_form(terms, term) ? FITS_NOT : FITS_ASKED;
}

static Fit fit(TcTerms *terms, Solver *s, TcTerm pattern, uint32_t base, TcTerm term) {
    if (pattern == term) return FITS;
    TcNode p = term_node(terms, pattern), t = term_node(terms, term);
    if (p.kind == TC_LOCAL) return fit_local(terms, s, pattern, base, term);
    if (p.ground)
        return tc_fixed_form(terms, pattern) && tc_fixed_form(terms, term) ? FITS_NOT : FITS_ASKED;
    if (p.kind != TC_EXPRESSION || !p.length) return FITS_ASKED;
    if (tc_binder_tag(terms, pattern) != TC_SYNTAX) {
        uint32_t binders;
        TcTerm local = abstracted_local(terms, pattern, &binders), body = term;
        while (local && binders && tc_binder_tag(terms, body) == TC_BINDER_LAMBDA && tc_length(terms, body) == 2) {
            body = tc_item(terms, body, 1);
            --binders;
        }
        return local && !binders && tc_fixed_form(terms, term) ?
            fit_local(terms, s, local, base, term) : FITS_ASKED;
    }
    if (t.kind != TC_EXPRESSION) return FITS_NOT;
    if (tc_binder_tag(terms, term) != TC_SYNTAX) return FITS_ASKED;
    if (t.length != p.length) return FITS_NOT;
    Fit all = FITS;
    for (uint32_t i = 0; i < p.length; ++i) {
        Fit item = fit(terms, s, term_item(terms, p.start + i), base, term_item(terms, t.start + i));
        if (item == FITS_NOT) return FITS_NOT;
        if (item == FITS_ASKED) all = FITS_ASKED;
    }
    return all;
}

/* At the first input, clauses own the local slots and the state owns
 * its unknowns. A local applied to all surrounding variables, in order,
 * captures an entire subterm by abstraction. The subject's unknowns
 * stay shared. Repeated occurrences must give identical captures.
 * Other equations still go to the full scoped solver. */
static bool fit_frame(TcTerms *terms, Solver *s, TcTerm pattern, uint32_t base, TcTerm subject, uint32_t depth, uint32_t fuel) {
    if (!fuel) return false;
    if (pattern == subject) return true;
    TcTerm variable = 0;
    TcBinderTag t = tc_binder_tag(terms, pattern);
    if (tc_kind(terms, pattern) == TC_LOCAL) {
        if (!tc_indices_within(terms, subject, 0)) return false;
        variable = pattern;
    } else if (t == TC_BINDER_APPLY && depth && tc_length(terms, pattern) == 2 + depth) {
        variable = tc_item(terms, pattern, 1);
        if (tc_kind(terms, variable) != TC_LOCAL) return false;
        for (uint32_t j = 0; j < depth; j++) {
            TcTerm argument = tc_item(terms, pattern, j + 2);
            if (tc_binder_tag(terms, argument) != TC_BINDER_INDEX || tc_length(terms, argument) != 2 ||
                tc_value(terms, tc_item(terms, argument, 1)) != (int64_t)(depth-j-1)) return false;
        }
        for (uint32_t j = 0; j < depth; j++) {
            subject = tc_binding_form(terms, TC_BINDER_LAMBDA, &subject, 1);
            if (!subject) return false;
        }
    }
    if (variable) {
        uint32_t slot = base + tc_index(terms, variable);
        if (local_at(s, slot)) return local_at(s, slot) == subject;
        unsigned flags = term_node(terms, subject).binder_flags;
        if ((flags & TC_INFO_HAS_BUILDER) || ((flags & TC_INFO_HAS_LOCAL_NAME) && !tc_rigid_names(terms))) return false;
        /* A shorter abstraction can solve the next port when this
         * full-arity capture cannot. Leave that slot to the ordinary
         * solver so its original unknown survives a joint retry. */
        if (tc_scoped_shorter_form(terms, subject)) return false;
        if (!tc_ground(terms, subject)) s->unfixed = true;
        return assign(s, true, slot, subject);
    }
    if (t != tc_binder_tag(terms, subject)) return false;
    uint32_t n = tc_length(terms, pattern);
    if (!n || n != tc_length(terms, subject)) return false;
    if (t == TC_BINDER_LAMBDA && n == 2)
        return fit_frame(terms, s, tc_item(terms, pattern, 1), base,
                         tc_item(terms, subject, 1), depth+1, fuel-1);
    if (t != TC_SYNTAX || tc_is_number(terms, pattern) || tc_is_number(terms, subject)) return false;
    for (uint32_t j = 0; j < n; j++) {
        if (!fit_frame(terms, s, tc_item(terms, pattern, j), base, tc_item(terms, subject, j), depth, fuel-1))
            return false;
    }
    return true;
}

static bool unify_at(Explorer *x, TcTerm a, uint32_t abase, TcTerm b, uint32_t bbase, bool from_store) {
    /* A returned premise or an imported occurrence can introduce
     * the first abstraction in this match. */
    if (x->program.binding_free && (tc_has_binding(x->terms, a) || tc_has_binding(x->terms, b)))
        x->program.binding_free = false;
    bool scoped = scoped_explorer(x);
    Solver *s = &x->solver;
    TcTerms *terms = x->terms;
    s->unifications++;
    /* A closed subject may still be a lambda. Compare rigid constructors
     * under matching binders before opening a scoped unification problem. */
    if (scoped && !s->short_values && tc_rigid_clash(terms, &x->program, a, b)) return false;
    if (tc_flexible_patterns(terms) && a != b) {
        if (s->trail_len) {
            if (!tc_ground(terms, a)) a = resolve(terms, s, a, abase);
            if (!tc_ground(terms, b)) b = resolve(terms, s, b, bbase);
        }
        if (!a || !b || !tc_align_patterns(terms, &a, &b)) { s->failed = true; return false; }
    }
    if (from_store && scoped && x->how.shortcuts == TC_SHORTCUTS_TAKEN &&
        !s->trail_len && !s->asked_len && !s->incomplete && !s->failed &&
        !x->program.collections && !terms->norm_count && !terms->digits &&
        !terms->failed && tc_native_pattern_enabled()) {
        Mark initial = mark(s);
        if (fit_frame(terms, s, a, abase, b, 0, 64) && !s->failed && !terms->failed &&
            remember_equation(s, a, abase, b, bbase)) return true;
        undo(s, initial);
        if (s->failed || terms->failed) return false;
    }
    if (scoped && !s->incomplete && !s->failed && !terms->failed && tc_ground(terms, b)) {
        Mark start = mark(s);
        Fit known = fit(terms, s, a, abase, b);
        if (!s->failed && !terms->failed && known == FITS &&
            remember_equation(s, a, abase, b, bbase)) return true;
        if (known == FITS || terms->failed) s->failed = true;
        undo(s, start);
        if (s->failed) return false;
        /* Another value of an equation before can still fit. */
        if (known != FITS_ASKED && !(known == FITS_NOT && s->short_values)) return false;
    }
    if (scoped) return !s->incomplete && unify_scoped(terms, s, &x->budget, a, abase, b, bbase);
    if (native_kernel(terms)) return tc_kernel_unify(terms, s, a, abase, b, bbase);
    if (cetta_kernel_note_c) cetta_kernel_note_c();
    return unify_c(terms, s, a, abase, b, bbase);
}

static bool unify(Explorer *x, TcTerm a, uint32_t abase, TcTerm b, uint32_t bbase) {
    return unify_at(x, a, abase, b, bbase, false);
}

/* Whether an unknown of the term is part of the value that an unknown of the state got. */
static bool in_state_value(TcTerms *terms, const Solver *s, TcTerm term) {
    for (uint32_t k = s->closed; k < s->unknowns; ++k) {
        TcTerm unknown = unknown_at(s, k) ? 0 : tc_unknown(terms, k);
        if (!unknown || !occurs(terms, s, unknown, 0, term, 0)) continue;
        for (size_t i = 0; i < s->trail_len; ++i) {
            uint32_t entry = s->trail[i];
            if (!(entry & 1) && entry >> 1 < s->closed && occurs(terms, s, unknown, 0, unknown_at(s, entry >> 1), 0))
                return true;
        }
    }
    return false;
}

static bool scoped_check(Explorer *x, TcScopedRequest request, TcTerm a, uint32_t abase, TcTerm b, uint32_t bbase) {
    TcTerms *terms = x->terms;
    Solver *s = &x->solver;
    Mark start = mark(s);
    TcTerm left = equation_side(terms, s, a, abase), right = equation_side(terms, s, b, bbase);
    TcScopedVerdict answer = !left || !right ? TC_SCOPED_UNDECIDED :
        scoped_request(terms, s, &x->budget, request, left, right, NULL, NULL);
    if (answer == TC_SCOPED_REFUSED) {
        /* A value of the state is closed, and the text of a closed term is that term. A check that holds
         * there fails at open values only, which may be no solution. */
        TcTerm l = tc_scoped_text(terms, left, UINT32_MAX), r = tc_scoped_text(terms, right, UINT32_MAX);
        if (l && r && ((l != left && in_state_value(terms, s, left)) || (r != right && in_state_value(terms, s, right))) &&
            scoped_request(terms, s, &x->budget, request, l, r, NULL, NULL) == TC_SCOPED_ADMITTED)
            s->incomplete = true;
    }
    undo(s, start);
    return answer == TC_SCOPED_ADMITTED;
}

static inline Occurrence pick_at(const Explorer *x, uint32_t k) { return x->pick[k]; }
static inline TcMember member_at(const Explorer *x, size_t m) { return x->member[m]; }
static inline Occurrence selection_at(const Explorer *x, size_t k) { return x->selection[k]; }
static inline void pick_put(Explorer *x, uint32_t k, Occurrence o) { x->pick[k] = o; }
static inline TcTerm loose_at(const View *v, size_t i) { return v->loose[i]; }
static inline TcTerm shape_at(const View *v, size_t i) { return v->shape[i]; }

/* Room for a selection of `count` patterns. */
static bool ensure_pick(Explorer *x, size_t count) {
    if (count <= x->pick_cap) return true;
    Occurrence *grown = realloc(x->pick, count * sizeof *grown);
    if (!grown) return false;
    x->pick = grown;
    x->pick_cap = count;
    return true;
}

static bool next_push(Explorer *x, TcTerm atom) {
    if (tc_push_u32(realloc, &x->next, &x->next_len, &x->next_cap, atom)) return true;
    x->solver.failed = true;
    return false;
}

/* Room for the state's unknowns, 0 .. count-1, unassigned. */
static bool reserve_unknowns(Solver *s, uint32_t count) {
    s->unknowns = s->closed = count;
    return reserve(&s->unknown, &s->unknown_cap, (size_t)count + 1);
}

/* One unit of work, if the budget has one left. */
static bool spend(Explorer *x) { return !x->solver.incomplete && run_spend(&x->budget); }

/* Room for `count` atoms with unknowns in a view. */
static bool view_room(View *v, size_t count) {
    return reserve(&v->loose, &v->loose_cap, count) && reserve(&v->shape, &v->shape_cap, count) &&
        reserve(&v->copy, &v->copy_cap, count);
}

/* Counts the copies before each atom with unknowns, for the atoms as they stand
 * now. Equal atoms stand together, so a count is one more than the count of the
 * atom before. These are the numbers that counting back from each atom gives
 * (Lean: Polling.Fused.Ranks.indexed), for one comparison an atom. */
static void count_copies(View *v) {
    for (size_t i = 0; i < v->looses; i++)
        v->copy[i] = i && v->loose[i] == v->loose[i - 1] ? v->copy[i - 1] + 1 : 0;
}

/* The view of state q: its map, and its atoms with unknowns copied out. */
static bool view_state(Explorer *x, uint32_t q) {
    TcState s = state_at(&x->states, q);
    View *v = &x->view;
    if (!view_room(v, s.looses)) return false;
    for (uint32_t i = 0; i < s.looses; i++) {
        v->loose[i] = x->states.loose[(size_t)s.loose + i];
        v->shape[i] = x->states.shape[(size_t)s.loose + i];
    }
    v->looses = s.looses;
    count_copies(v);
    v->atoms = s.atoms;
    v->state = q;
    v->sum = s.sum;
    v->size = s.size;
    v->unknowns = s.unknowns;
    x->solver.issued = s.issued;
    x->ground = s.looses == 0;
    x->at = q;
    return true;
}

/* ---- The atoms a probe meets -------------------------------------------------
 * A plan's probe (tcalc_plan.c) meets the atoms of its relation whose keys at
 * its index's first L paths are the probed term's terms there, walked: an atom
 * of fixed terms holds a fixed term at such a place only when it is that
 * term, and an atom with no item there meets no term that has one.  A key that
 * is not fixed when the probe runs (a local bound to a term with unknowns)
 * ends the keys at the level before it.  Over a state's view a probe reads,
 * in turn:
 *   - the atoms with unknowns of its relation, and those with no symbol at
 *     their head (an unknown, or an expression headed by one, can meet a
 *     term of any head), less those holding another fixed term at a key's
 *     path;
 *   - the atoms of fixed terms: its run's (level 0), or its index's atoms under
 *     the key node of its keys.
 * A probe of no fixed relation reads, at level 0, the relation its term walks
 * to when it runs; a term walking to a variable meets every atom.  Over the
 * one store of a run by delta a probe reads the store's own lists
 * (tcalc_delta.c); a store of no state (VIEW_BARE: the atoms present partway
 * through a round) keeps no index, and its probes read their runs.  Each
 * copy of an atom is an occurrence, its copies met one after another. */

/* Loads the next atom of fixed terms in c->g, 0 when none is left. False:
 * it opened one more range, which can be empty. */
static bool cand_ground(const Explorer *x, Candidates *c) {
    uint64_t key = 0;
    uint32_t value = 0;
    if (c->open && trie_next(&x->trie, &c->ground, &key, &value)) {
        c->g = (TcTerm)key;
        c->g_copies = value;
        c->g_copy = 0;
        return true;
    }
    c->open = false;
    c->g = 0;
    if (!c->every || c->order_at >= x->places.orders) return true;
    uint32_t run = x->places.order[c->order_at++];
    trie_seek(&x->trie, &c->ground, x->view.atoms, map_key(run, 1), map_key(run, UINT32_MAX));
    c->open = true;
    return false;
}

/* Whether the atom with unknowns at position i is passed: it holds another
 * fixed term at a key's path. */
static bool cand_passed(const Explorer *x, const Candidates *c, uint32_t i) {
    for (uint32_t l = 0; l < c->keys; l++) {
        TcTerm at = 0;
        if (path_key(x->terms, loose_at(&x->view, i), c->path[l], &at) && term_node(x->terms, at).ground &&
            at != c->key[l])
            return true;
    }
    return false;
}

/* The canonical order of two atoms of the view (by head and length, shape,
 * term): whether a (shape sa) comes before b (shape sb). */
static bool before_by_shape(const TcTerms *t, TcTerm a, TcTerm sa, TcTerm b, TcTerm sb) {
    int c = head_length_order(t, a, b);
    if (c) return c < 0;
    return sa != sb ? sa < sb : a < b;
}

/* The copies of the atom at position i that come before it. */
static inline uint32_t loose_copy(const View *v, uint32_t i) { return v->copy[i]; }

/* The shape of an atom of the view: itself when it is fixed. */
static TcTerm view_shape(const Explorer *x, TcTerm atom) {
    if (term_node(x->terms, atom).ground) return atom;
    for (size_t i = 0; i < x->view.looses; i++)
        if (loose_at(&x->view, i) == atom) return shape_at(&x->view, i);
    return atom;
}

/* The canonical order of two occurrences of the view (section 3): -1, 0 or 1. */
static int occurrence_order(const Explorer *x, Occurrence a, Occurrence b, TcTerm shape_a, TcTerm shape_b) {
    if (a == b) return 0;
    TcTerm ra = occurrence_atom(a), rb = occurrence_atom(b);
    if (ra == rb) return (a >> 32) < (b >> 32) ? -1 : 1;
    return before_by_shape(x->terms, ra, shape_a, rb, shape_b) ? -1 : 1;
}

/* Whether the occurrence (its atom's shape `shape`) comes before the cursor's
 * bound. */
static bool cand_before(const Explorer *x, const Candidates *c, Occurrence o, TcTerm shape) {
    return c->bound != NO_OCCURRENCE && occurrence_order(x, o, c->bound, shape, c->bound_shape) < 0;
}

/* False skips one occurrence or opens one range. A true return
 * supplies the next occurrence or the end of the posting. */
static bool cand_visit(const Explorer *x, Candidates *c, Occurrence *result) {
    for (int part = 0; part < 2; part++)
        if (c->lo[part] < c->hi[part]) {
            uint32_t i = c->lo[part]++;
            Occurrence o = occurrence(loose_at(&x->view, i), loose_copy(&x->view, i));
            if (cand_passed(x, c, i) || cand_before(x, c, o, shape_at(&x->view, i))) return false;
            *result = o;
            return true;
        }
    if ((!c->g || c->g_copy >= c->g_copies) && !cand_ground(x, c)) return false;
    if (!c->g) { *result = NO_OCCURRENCE; return true; }
    Occurrence o = occurrence(c->g, c->g_copy++);
    if (cand_before(x, c, o, c->g)) return false;
    *result = o;
    return true;
}

/* The next occurrence of the cursor; NO_OCCURRENCE when none is left. */
static Occurrence cand_next(const Explorer *x, Candidates *c) {
    Occurrence o = NO_OCCURRENCE;
    while (!cand_visit(x, c, &o)) {}
    return o;
}

/* The shape of the cursor's bound. */
static void cand_bound_shape(const Explorer *x, Candidates *c) {
    if (c->bound != NO_OCCURRENCE) c->bound_shape = view_shape(x, occurrence_atom(c->bound));
}

/* The atoms of the relation (head, length): its atoms with unknowns, those with
 * no symbol at their head, and its run's atoms of fixed terms.  Its run, or
 * UINT32_MAX when it has none. */
static uint32_t cand_relation(const Explorer *x, Candidates *c, uint32_t head, uint32_t length) {
    uint32_t looses = (uint32_t)x->view.looses;
    for (uint32_t i = 0; i < looses; i++) {   /* the atoms with unknowns met, by head and length */
        uint32_t h = 0, l = 0;
        place_of_atom(x->terms, loose_at(&x->view, i), &h, &l);
        if (head && h == 0) c->hi[0] = i + 1;
        if (h == head && l == length) {
            if (c->lo[1] == c->hi[1]) c->lo[1] = i;
            c->hi[1] = i + 1;
        }
    }
    uint32_t run = place_find(&x->places, head, length);
    if (run == UINT32_MAX) return run;
    c->open = true;
    trie_seek(&x->trie, &c->ground, x->view.atoms, map_key(run, 1), map_key(run, UINT32_MAX));
    return run;
}

/* The atoms `term` (at base) can meet at level 0: those of the relation it
 * walks to, or every atom when it walks to a variable or to an expression
 * headed by no symbol. */
static void cand_open(const Explorer *x, TcTerm term, uint32_t base, Occurrence bound, Candidates *c) {
    const TcTerms *t = x->terms;
    *c = (Candidates){.bound = bound};
    cand_bound_shape(x, c);
    if (x->every_atom || tc_flexible_patterns(x->terms) || scoped_explorer(x) ||
        tc_collection_has_form(t, &x->program, term)) {
        c->every = true;
        c->hi[1] = (uint32_t)x->view.looses;
        return;
    }
    TcNode pn = term_node(t, walk(t, &x->solver, term, base));
    uint32_t head = 0, length = 0;
    bool every = pn.kind == TC_LOCAL || pn.kind == TC_UNKNOWN;
    if (pn.kind == TC_EXPRESSION && pn.length > 0) {
        TcTerm first = walk(t, &x->solver, term_item(t, pn.start), base);
        if (term_node(t, first).kind != TC_SYMBOL) every = true;
        head = first;
        length = pn.length;
    }
    if (every) {
        c->every = true;
        c->hi[1] = (uint32_t)x->view.looses;
        return;
    }
    (void)cand_relation(x, c, head, length);
}

/* Whether no later pattern of a match can give the variables of those met another value. */
static bool values_fixed(const Explorer *x) { return !x->solver.short_values && !x->solver.unfixed; }

/* A quotation in a product has no bearing on the keys of an input.
 * Open the scan only for a pattern in which a head can disappear. */
static bool pattern_changes_shape(const TcTerms *t, TcTerm term) {
    if (term_node(t, term).binder_flags & TC_INFO_HAS_APPLICATION) return true;
    if (tc_ground(t, term)) return false;
    uint32_t n = tc_length(t, term);
    if (t->clause_patterns && n > 1 && tc_clause_sequence(t, tc_item(t, term, 0)) &&
        tc_clause_rest(t, tc_item(t, term, n-1))) return true;
    if (n == 2) {
        TcTerm h = tc_item(t, term, 0);
        if (h == t->quote_head || h == t->drop_head) return true;
    }
    for (uint32_t i = 0; i < n; ++i)
        if (pattern_changes_shape(t, tc_item(t, term, i))) return true;
    return false;
}

/* The key directory holds a single atom per (column, fixed value) at
 * this view. Only the current state keeps a directory. Reject the
 * entire index on an open head, a repeated key, an open key or multiple
 * copies. A proposed column alone can never hide an alternative. */
static bool ensure_slots(Explorer *x) {
    if (x->slot_current && x->slot_view == x->view.state && x->slot_atoms == x->view.atoms)
        return x->slot_valid;
    trie_release(&x->trie, x->slot_map);
    x->slot_map = 0;
    x->slot_view = x->view.state;
    x->slot_atoms = x->view.atoms;
    x->slot_current = true;
    x->slot_valid = false;
    TrieCursor cursor;
    const TcTerms *terms = x->terms;
    trie_seek(&x->trie, &cursor, x->view.atoms, 0, UINT64_MAX);
    uint64_t pair = 0;
    uint32_t copies = 0;
    while (trie_next(&x->trie, &cursor, &pair, &copies)) {
        TcTerm atom = (TcTerm)pair;
        if (!atom) continue;  /* per-run cardinality entry */
        uint32_t width = tc_length(terms, atom);
        if (!width) continue;
        TcTerm head = tc_item(terms, atom, 0);
        if (tc_kind(terms, head) != TC_SYMBOL && tc_kind(terms, head) != TC_STRING) return false;
        for (uint32_t i = 0; i < terms->slot_columns; ++i) {
            TcSlotKey slot = terms->slot_keys[i];
            if (slot.head != head || slot.width != width) continue;
            if (!slot.field || slot.field >= width || copies != 1) return false;
            TcTerm key = tc_item(terms, atom, slot.field);
            if (!tc_ground(terms, key) || tc_has_binding(terms, key)) return false;
            uint64_t address = map_key(i+1u, key);
            if (trie_get(&x->trie, x->slot_map, address)) return false;
            (void)trie_add(&x->trie, &x->slot_map, address, atom);
            if (x->trie.failed) return false;
        }
    }
    x->slot_valid = true;
    return true;
}

/* Both a direct lookup and a remembered failed probe depend on the
 * current grammar, equality, selection policy and immutable store view. */
static bool closed_path_probes(const Explorer *x) {
    return x->how.step == TC_STEP_ONE && x->how.observe == TC_OBSERVE_RUN &&
        x->how.schedule == RUN_SCHEDULE_CANONICAL && x->how.backend == TC_BACKEND_C &&
        x->how.internal == TC_INTERNAL_PRESENTATION && !x->how.view && !x->how.flat &&
        !x->how.conditions && !x->how.presentations && !x->how.regions &&
        !x->program.judgments && !x->program.declarations && !x->program.contextual &&
        !x->program.ports && !x->program.relations && !x->program.halts &&
        !x->program.collections && !x->program.equations && !x->program.cancellation.outer &&
        !x->has_store && !x->delta && !x->dynamic && !x->terms->digits &&
        !x->reserves_names && !x->collection_views && !x->terms->norm_count &&
        x->how.shortcuts == TC_SHORTCUTS_TAKEN &&
        !x->view.looses && x->view.state < VIEW_ONE;
}

static uint64_t slot_address(const Explorer *x, TcTerm pattern) {
    const TcTerms *t = x->terms;
    if (!t->slot_keys || !t->slot_columns || !closed_path_probes(x) ||
        x->solver.short_values || x->solver.unfixed || x->solver.open_values)
        return 0;
    uint32_t width = tc_length(t, pattern);
    if (width < 2) return 0;
    TcTerm head = tc_item(t, pattern, 0);
    if (tc_kind(t, head) != TC_SYMBOL && tc_kind(t, head) != TC_STRING) return 0;
    for (uint32_t i = 0; i < t->slot_columns; ++i) {
        TcSlotKey slot = t->slot_keys[i];
        if (slot.head != head || slot.width != width || !slot.field || slot.field >= width) continue;
        TcTerm key = walk(t, &x->solver, tc_item(t, pattern, slot.field), 0);
        if (!tc_ground(t, key) || tc_has_binding(t, key)) continue;
        return map_key(i+1u, key);
    }
    return 0;
}

/* A positive port or a resolved store test can use a fixed key. The
 * ordinary solver still checks the payload of every selected atom.
 * The fresh slot in an opened count must never supply a fixed key. */
static bool slot_probe(Explorer *x, TcTerm pattern, Occurrence bound, Candidates *c) {
    *c = (Candidates){.bound=bound};
    uint64_t address = slot_address(x, pattern);
    if (!address || !ensure_slots(x)) return false;
    c->g = trie_get(&x->trie, x->slot_map, address);
    c->g_copies = c->g ? 1u : 0u;
    cand_bound_shape(x, c);
    if (x->terms->slot_probes < UINT64_MAX) x->terms->slot_probes++;
    return true;
}

/* The atoms probe `probe` meets over the view, its terms walked at base.
 * False when memory ran out. */
static bool cand_probe(Explorer *x, uint32_t probe, uint32_t base, Occurrence bound, Candidates *c) {
    const ProgramView *v = &x->program;
    uint32_t head = probe_head(v, probe), length = probe_length(v, probe);
    *c = (Candidates){.bound = bound};
    if (head == PLAN_OPEN || x->every_atom ||
        (tc_flexible_patterns(x->terms) && (x->view.looses || pattern_changes_shape(x->terms, probe_term(v, probe))))) {
        cand_open(x, probe_term(v, probe), base, bound, c);
        return true;
    }
    cand_bound_shape(x, c);
    uint32_t run = cand_relation(x, c, head, length), index = probe_index(v, probe);
    for (uint32_t l = 0; l < probe_level(v, probe); l++) {
        TcTerm key = walk(x->terms, &x->solver, probe_key(v, probe, l), base);
        if (!term_node(x->terms, key).ground || !values_fixed(x)) break;   /* the keys end at a term not fixed */
        c->path[l] = index_path_at(v, index, l);
        c->key[l] = key;
        c->keys++;
    }
    if (run == UINT32_MAX || !c->keys || x->view.state == VIEW_BARE ||
        (x->dynamic && x->how.shortcuts == TC_SHORTCUTS_NONE)) return true;   /* the run's atoms */
    IndexShape shape = index_shape(v, index);
    uint32_t map = 0, level = shape_kept(&shape, c->keys);   /* a level the index keeps */
    if (!level) return true;   /* the run's atoms */
    TcTerm split_key = 0;
    uint32_t split = index_split(v, index, &split_key), cut = 0;
    if (x->dynamic) {
        /* A growing program can assign an old index number to a different
         * path. Intern the projection itself and keep every first key,
         * including keys a later transform will be the first to ask for. */
        uint32_t projection[3 + INDEX_PATHS] = {head, length, shape.levels};
        for (uint32_t i = 0; i < shape.paths; ++i) projection[3 + i] = shape_path(&shape, i);
        uint32_t id = key_tuple(&x->places, projection, shape.paths + 3, true);
        if (!id) return false;
        index = id - 1;
        split = shape.domains = 0;
    }
    if (!place_index(&x->places, index, head, length, split, split_key, &cut) ||
        !state_index(&x->states, &x->trie, &x->places, x->terms, x->view.state, index, &shape, &map))
        return false;
    uint32_t node = keys_node(&x->places, index_root(&x->places, index), &shape, c->key, level);
    c->open = node != 0;   /* none: no atom of fixed terms has these keys */
    if (node) trie_seek(&x->trie, &c->ground, map, map_key(node, 1), map_key(node, UINT32_MAX));
    return true;
}

/* The atoms a probe meets over the one store of a run by delta, at positions
 * lo .. hi-1 (tcalc_delta.c). */
static bool delta_probe(Explorer *x, uint32_t probe, uint32_t base, uint32_t lo, uint32_t hi, DeltaCursor *c);
static uint32_t delta_next(const Explorer *x, DeltaCursor *c);
static inline TcTerm delta_atom(const DeltaStore *s, size_t i) { return s->atom[i]; }

/* Whether a check holds at every solution of what the solver now holds, over
 * the atoms present (the entry state of the step).  At the most general
 * solution: an atom equal to the pattern there matches it at every solution;
 * an atom that only unifies with it matches at some solutions and not at
 * others, which no absence, count or predicate query allows. */
struct TcDecideScope { Explorer *x; };

TcTerm tc_decide_unknown(TcDecideScope *scope) {
    return fresh_unknown(scope->x->terms, &scope->x->solver);
}

/* A unit of the host's work (tc_decide): false, and the decision interrupted,
 * when the host cancels. */
static bool store_spend(Explorer *x) {
    const TcStoreOps *ops = &x->store;
    if (!ops->spend || ops->spend(ops->store, 1)) return true;
    x->store_status = TC_STORE_INTERRUPTED;
    return false;
}

/* check_holds over the host's store: the occurrences a cursor yields for the
 * pattern, each imported.  A failure of the store is recorded and fails the
 * check, so the protocol declines and tc_decide reports the failure. */
typedef struct {
    TcCheck check;
    uint32_t base;
    TcTerm pattern;
    TcTerm selection; /* body of a pattern that can select collection members */
    bool bound; /* the outer abstraction binds a witness per occurrence */
    uint64_t equal;
    size_t first; /* collected terms on the solver's build stack */
} Region;

static bool region_visit(Explorer *x, Region *region, TcTerm atom, uint64_t copies);

static bool store_check_holds(Explorer *x, Region *region) {
    if (!x->store.open || !x->store.next || !x->store.close || !x->store.import) {
        x->store_status = TC_STORE_INVALIDATED;
        return false;
    }
    /* A store indexes the body of a projection. The binder itself
     * never occurs at the head of the rows it selects. */
    TcTerm probe = region->pattern;
    if (region->selection) {
        probe = tc_unknown(x->terms, x->solver.unknowns);
        if (!probe) { x->solver.failed = true; return false; }
    } else if (region->bound) {
        TcTerm key = tc_unknown(x->terms, x->solver.unknowns);
        probe = key ? tc_open_abstraction(x->terms, probe, key) : 0;
        if (!probe) { x->solver.failed = true; return false; }
    }
    void *cursor = NULL;
    TcStoreStatus s = x->store.open(x->store.store, x->terms, probe, &cursor);
    if (s != TC_STORE_READY) {
        x->store_status = s == TC_STORE_END ? TC_STORE_INVALIDATED : s;
        return false;
    }
    TcDecideScope scope = {x};
    bool holds = true;
    for (;;) {
        TcOccurrence at = 0;
        if ((s = scope.x->store.next(cursor, &at)) == TC_STORE_END) break;
        TcTerm imported = 0;
        if (s != TC_STORE_READY || !store_spend(scope.x) ||
            (s = scope.x->store.import(scope.x->store.store, &scope, scope.x->terms, at, &imported)) != TC_STORE_READY) {
            if (s != TC_STORE_READY) scope.x->store_status = s;
            holds = false;
            break;
        }
        uint64_t copies = scope.x->store.copies ? scope.x->store.copies(scope.x->store.store, at) : 1;
        if (!region_visit(scope.x, region, imported, copies)) { holds = false; break; }
    }
    scope.x->store.close(cursor);
    return holds;
}

/* ---- Guards --------------------------------------------------------------
 * A guard reads no atom: it is decided on the match's values alone, at the
 * most general solution, which is the decision at every solution.  /= holds
 * when the two sides do not unify (two ground terms: when they are two
 * terms).  < and <= hold when both sides are integers in that order; a side
 * that is no integer (an unknown, which some solution makes a symbol, or any
 * other term) fails them. Each side is an integer or a rule-written sum. */
typedef struct { TcTerm first, second; } GuardInteger;

static TcTerm scoped_product(Explorer *x, TcTerm term);

/* The integer a term walks (or normalizes) to: false when it is no integer. */
static bool guard_integer_term(Explorer *x, TcTerm term, uint32_t base, TcTerm *value) {
    if (x->terms->norm_count || tc_flexible_patterns(x->terms) || tc_has_binding(x->terms, term)) {
        TcTerm t = resolve(x->terms, &x->solver, term, base);
        if (!t || x->solver.failed || x->terms->failed) return false;
        t = scoped_product(x, t);
        if (!t || x->solver.failed || x->terms->failed) return false;
        *value = t;
    } else {
        *value = walk(x->terms, &x->solver, term, base);
    }
    TcKind kind = tc_kind(x->terms, *value);
    return kind == TC_INTEGER || kind == TC_BIG_INTEGER;
}

static bool guard_integer(Explorer *x, TcTerm operand, uint32_t base, GuardInteger *out) {
    if (!written_sum(x->terms, operand)) {
        if (x->terms->norm_count) {
            TcTerm t = resolve(x->terms, &x->solver, operand, base);
            if (!t || x->solver.failed || x->terms->failed) return false;
            t = scoped_product(x, t);
            if (!t || x->solver.failed || x->terms->failed) return false;
            if (written_sum(x->terms, t)) {
                TcNode n = term_node(x->terms, t);
                out->first = term_item(x->terms, n.start + 1);
                out->second = term_item(x->terms, n.start + 2);
                TcKind k1 = tc_kind(x->terms, out->first), k2 = tc_kind(x->terms, out->second);
                return (k1 == TC_INTEGER || k1 == TC_BIG_INTEGER) &&
                       (k2 == TC_INTEGER || k2 == TC_BIG_INTEGER);
            }
            out->first = t;
            out->second = 0;
            TcKind k = tc_kind(x->terms, t);
            return k == TC_INTEGER || k == TC_BIG_INTEGER;
        }
        out->second = 0;
        return guard_integer_term(x, operand, base, &out->first);
    }
    TcNode n = term_node(x->terms, operand);
    return guard_integer_term(x, term_item(x->terms, n.start + 1), base, &out->first) &&
           guard_integer_term(x, term_item(x->terms, n.start + 2), base, &out->second);
}

/* Compare completed collections by their carrier laws, including a bag
 * returned by a projection. Never sort a pattern with unresolved fields. */
static TcTerm comparison_value(Explorer *x, TcTerm term, uint32_t base) {
    TcTerm value = resolve(x->terms, &x->solver, term, base);
    if (!value || x->solver.failed || x->terms->failed) return 0;
    value = scoped_product(x, value);
    if (!value || x->solver.failed || x->terms->failed) return 0;
    if (!tc_ground(x->terms, value) || !tc_length(x->terms, value) ||
        !tc_builtin_collection_kind(x->terms, tc_item(x->terms, value, 0))) return value;
    uint64_t before = x->budget.limit - x->budget.spent, left = before;
    TcSpelling labels = 0;
    TcTerm normal = 0;
    TcDecision status = tc_normalize_presented(x->terms, value, false, &x->program, &normal, &labels, &left);
    x->budget.spent += before - left;
    if (status == TC_DECIDED_NO_MEMORY) x->solver.failed = true;
    if (status == TC_DECIDED_INTERRUPTED) x->solver.incomplete = true;
    return status == TC_DECIDED_ADMITTED ? normal : 0;
}

static bool comparison_holds(Explorer *x, TcCheck c, uint32_t base) {
    bool equal = c.kind == TC_CHECK_EQUAL;
    TcTerm a = walk(x->terms, &x->solver, c.left, base);
    TcTerm b = walk(x->terms, &x->solver, c.right, base);
    bool ground = tc_ground(x->terms, a) && tc_ground(x->terms, b);
    if (x->terms->norm_count || (ground && tc_length(x->terms, a) && tc_length(x->terms, b) &&
        tc_builtin_collection_kind(x->terms, tc_item(x->terms, a, 0)))) {
        TcTerm left = comparison_value(x, c.left, base);
        TcTerm right = left ? comparison_value(x, c.right, base) : 0;
        return right && (equal == (left == right));
    }
    if (scoped_explorer(x))
        return scoped_check(x, equal ? TC_SCOPED_EQUAL : TC_SCOPED_DIFFERENT, c.left, base, c.right, base);
    if (ground) return equal == (a == b);
    if (equal) {
        TcTerm left = resolve(x->terms, &x->solver, c.left, base);
        TcTerm right = left ? resolve(x->terms, &x->solver, c.right, base) : 0;
        return right && !x->solver.failed && !x->terms->failed && left == right;
    }
    Mark m = mark(&x->solver);
    bool meets = unify(x, c.left, base, c.right, base);
    undo(&x->solver, m);
    return !meets && !x->solver.failed;
}

static bool order_holds(Explorer *x, TcCheck c, uint32_t base) {
    GuardInteger a = {0, 0}, b = {0, 0};
    if (!guard_integer(x, c.left, base, &a) || !guard_integer(x, c.right, base, &b)) return false;
    int order = integer_order(x->terms, a.first, a.second, b.first, b.second);
    return c.kind == TC_CHECK_LESS ? order < 0 : order <= 0;
}

/* A projected value can refer to an unknown of the caller, but none
 * introduced in the trial. A bound index must retain its binder. */
static bool region_value(const TcTerms *terms, TcTerm term, uint32_t limit) {
    if (tc_ground(terms, term)) return true;
    if (tc_kind(terms, term) == TC_UNKNOWN) return tc_index(terms, term) < limit;
    if (tc_kind(terms, term) != TC_EXPRESSION) return false;
    for (uint32_t i = 0; i < tc_length(terms, term); ++i)
        if (!region_value(terms, tc_item(terms, term, i), limit)) return false;
    return true;
}

/* Instantiate the projection binder independently at each occurrence.
 * Discard every assignment made during the trial, then ask for equality
 * with the witness at the original cut. This second check rejects a hit
 * that would have to constrain an unknown of the space. */
static bool region_project(Explorer *x, Region *region, TcTerm atom, uint64_t copies) {
    Mark before = mark(&x->solver);
    TcTerm hole = fresh_unknown(x->terms, &x->solver);
    TcTerm opened = hole ? tc_open_abstraction(x->terms, region->pattern, hole) : 0;
    if (!opened) { undo(&x->solver, before); x->solver.failed = true; return false; }
    bool hit = unify(x, opened, 0, atom, 0);
    TcTerm value = hit ? resolve(x->terms, &x->solver, hole, 0) : 0;
    /* The unifier may orient a variable alias in either direction. */
    if (hit && value == hole) {
        for (size_t i = before.trail; i < x->solver.trail_len; ++i) {
            uint32_t entry = x->solver.trail[i];
            if (!(entry & 1) && (entry >> 1) < before.unknowns && unknown_at(&x->solver, entry >> 1) == hole) {
                value = tc_unknown(x->terms, entry >> 1);
                break;
            }
        }
    }
    undo(&x->solver, before);
    if (x->solver.failed || x->solver.incomplete || x->terms->failed) return false;
    if (!hit) return true;
    if (!value || !region_value(x->terms, value, before.unknowns) || !tc_indices_within(x->terms, value, 0))
        return region->check.kind == TC_CHECK_ANY;
    TcTerm instance = tc_open_abstraction(x->terms, region->pattern, value);
    if (!instance) { x->solver.failed = true; return false; }
    if (!scoped_check(x, TC_SCOPED_EQUAL, instance, 0, atom, 0))
        return region->check.kind == TC_CHECK_ANY && !x->solver.failed && !x->solver.incomplete && !x->terms->failed;
    if (region->check.kind != TC_CHECK_PROJECT) {
        if (copies > UINT64_MAX - region->equal) { x->solver.failed = true; return false; }
        region->equal += copies;
        return true;
    }
    if (copies > UINT32_MAX - (x->solver.build_len - region->first)) { x->solver.failed = true; return false; }
    for (uint32_t k = 0; k < copies; ++k)
        if (!build_push(&x->solver, value)) return false;
    return true;
}

/* For any, one certain witness suffices even beside an uncertain one.
 * An exact set or count cannot include or exclude an uncertain member. */
static bool region_match(Explorer *x, Region *region, TcTerm at, uint64_t copies) {
    TcCheck c = region->check;
    if (!copies) return true;
    if (c.kind == TC_CHECK_ANY && region->equal) return true;
    if (region->bound) return region_project(x, region, at, copies);
    bool scoped = scoped_explorer(x);
    TcTerm atom = scoped ? at : resolve(x->terms, &x->solver, at, 0);
    if (!atom || x->terms->failed || x->solver.failed) return false;
    if (c.kind != TC_CHECK_ABSENT &&
        (scoped ? scoped_check(x, TC_SCOPED_EQUAL, c.left, region->base, at, 0) : atom == region->pattern)) {
        if (copies > UINT64_MAX - region->equal) { x->solver.failed = true; return false; }
        region->equal += copies;
        return true;
    }
    if (x->solver.incomplete || x->solver.failed || x->terms->failed) return false;
    if (c.kind == TC_CHECK_ANY) return true;
    if (scoped) return scoped_check(x, TC_SCOPED_DIFFERENT, c.left, region->base, at, 0);
    Mark m = mark(&x->solver);
    bool meets = unify(x, c.left, region->base, atom, 0);
    undo(&x->solver, m);
    return !meets && !x->solver.failed && !x->terms->failed;
}

static TcDecision member_view(Explorer *x, TcCollectionSearch *search, bool single, TcTerm pattern, TcTerm subject,
                              TcTerm *view);

/* A region uses the same member choices as take and read. An ordinary
 * predicate counts an occurrence once. A projection includes each of its
 * local solutions, retaining the multiplicity of the occurrence. */
static bool region_visit(Explorer *x, Region *region, TcTerm at, uint64_t copies) {
    if (!region->selection) return region_match(x, region, at, copies);
    if (!copies || (region->check.kind == TC_CHECK_ANY && region->equal)) return true;
    TcCollectionSearch search = {0};
    TcTerm view = 0;
    bool ok = true;
    uint64_t before = region->equal;
    while (member_view(x, &search, false, region->selection, at, &view) == TC_DECIDED_ADMITTED) {
        if (!region_match(x, region, view, copies)) { ok = false; break; }
        if (region->equal != before && (!region->bound || region->check.kind == TC_CHECK_ANY)) break;
    }
    tc_collection_search_free(&search);
    return ok && !x->solver.failed && !x->solver.incomplete && !x->terms->failed;
}

/* A count can select a row by a field fixed outside its binder.
 * The placeholder is an unknown, never a candidate key. The ordinary
 * region matcher remains responsible for the other fields. */
static bool region_slot_probe(Explorer *x, Region *region, Candidates *atoms) {
    if (!x->terms->slot_keys || region->selection || region->check.kind == TC_CHECK_PROJECT ||
        !tc_ground(x->terms, region->pattern))
        return false;
    if (!region->bound)
        return slot_probe(x, region->pattern, NO_OCCURRENCE, atoms);
    Mark before = mark(&x->solver);
    TcTerm slot = fresh_unknown(x->terms, &x->solver);
    TcTerm open = slot ? tc_open_abstraction(x->terms, region->pattern, slot) : 0;
    bool found = open && slot_probe(x, open, NO_OCCURRENCE, atoms);
    undo(&x->solver, before);
    return found;
}

static bool region_scan(Explorer *x, Region *region, uint32_t rule, uint32_t index) {
    /* A host supplies its own cursor. Only the internal stores own plans. */
    if (x->has_store) return store_check_holds(x, region);
    uint32_t probe = plan_check_probe(&x->program, rule, index);
    if (x->view.state == VIEW_ONE) {
        DeltaCursor atoms;
        if (!delta_probe(x, probe, region->base, 0, (uint32_t)x->delta_store.atoms, &atoms)) {
            x->solver.failed = true;
            return false;
        }
        for (uint32_t at; (at = delta_next(x, &atoms)) != UINT32_MAX;)
            if (!region_visit(x, region, delta_atom(&x->delta_store, at), 1)) return false;
    } else {
        Candidates atoms = {0};
        if (!region_slot_probe(x, region, &atoms) &&
            !cand_probe(x, probe, region->base, NO_OCCURRENCE, &atoms)) {
            x->solver.failed = true;
            return false;
        }
        for (Occurrence o; (o = cand_next(x, &atoms)) != NO_OCCURRENCE;)
            if (!region_visit(x, region, occurrence_atom(o), 1)) return false;
    }
    return true;
}

static bool region_holds(Explorer *x, TcCheck c, uint32_t base, uint32_t rule, uint32_t index) {
    Region region = {.check = c, .base = base, .first = x->solver.build_len};
    region.bound = c.kind == TC_CHECK_PROJECT || ((c.kind == TC_CHECK_ANY || c.kind == TC_CHECK_COUNT) &&
                                                  tc_binder_tag(x->terms, c.left) == TC_BINDER_LAMBDA);
    region.pattern = region.bound ? equation_side(x->terms, &x->solver, c.left, base) :
                                    resolve(x->terms, &x->solver, c.left, base);
    if (!region.pattern) return false;
    /* A captured value is one operand. Only collection positions in
     * the written pattern introduce choices, as for take and read. */
    TcDecision carrier = tc_collection_pattern(x->terms, &x->program, c.left);
    if (carrier == TC_DECIDED_ADMITTED) {
        region.selection = region.pattern;
        if (region.bound) {
            TcTerm key = tc_unknown(x->terms, x->solver.unknowns);
            region.selection = key ? tc_open_abstraction(x->terms, region.pattern, key) : 0;
            if (!region.selection) { x->solver.failed = true; return false; }
        }
    } else if (carrier != TC_DECIDED_DECLINED) { x->solver.failed = true; return false; }
    /* A bare tuple could turn collected data into an active receiver. */
    if (c.kind == TC_CHECK_PROJECT && !build_push(&x->solver, tc_symbol(x->terms, "bag", 3))) return false;
    bool ok = region.pattern && !x->solver.failed && !x->terms->failed && region_scan(x, &region, rule, index);
    if (ok && c.kind == TC_CHECK_COUNT)
        ok = tc_region_result((TcRegionDemand){c.count, true}, region.equal, true) == TC_REGION_ANSWERED;
    if (ok && c.kind == TC_CHECK_ANY) ok = region.equal != 0;
    if (ok && c.kind == TC_CHECK_PROJECT) {
        /* A bag has no traversal order. Use the same canonical term order
         * as the other collection operations, retaining each copy. */
        uint32_t count = (uint32_t)(x->solver.build_len - region.first - 1);
        if (count > 1 && !tc_sort_terms(x->terms, x->solver.build + region.first + 1, count)) {
            x->solver.failed = true;
            ok = false;
        } else {
            TcTerm result = build_make(x->terms, &x->solver, region.first);
            uint32_t slot = base + tc_index(x->terms, c.right);
            TcTerm earlier = local_at(&x->solver, slot);
            ok = result && (earlier ? earlier == result : assign(&x->solver, true, slot, result));
        }
    }
    x->solver.build_len = region.first;
    return ok;
}

/* A step carries an issuance ledger alongside its space. Its only source
 * of new identities is a reservation in a fresh local. The name is a
 * rigid leaf, so no pattern can extract a serial or build a name from one.
 * The slot may already have its reservation during a permutation of a round. */
static bool reserve_name(Explorer *x, TcTerm output, uint32_t base) {
    uint32_t slot = base + tc_index(x->terms, output);
    TcTerm earlier = local_at(&x->solver, slot);
    if (earlier) return tc_kind(x->terms, earlier) == TC_ISSUED;
    if (x->has_store && !(x->image && x->image->branching) && x->solver.issued < x->terms->issued)
        x->solver.issued = x->terms->issued;
    if (x->solver.issued > INT64_MAX) { x->solver.incomplete = true; return false; }
    TcTerm name = tc_issue_name(x->terms, &x->solver.issued);
    return name && assign(&x->solver, true, slot, name);
}

/* An input or a returned parameter must have been supplied at its
 * declared sort. No search for an inhabitant takes place here. */
static bool formed_value(Explorer *x, TcTerm value, TcTerm sort) {
    if (!tc_ground(x->terms, value) || !tc_ground(x->terms, sort)) return false;
    uint64_t remaining = x->budget.limit - x->budget.spent;
    TcDecision status = tc_formed_at(x->terms, &x->program, value, sort, &remaining);
    x->budget.spent = x->budget.limit - remaining;
    if (status == TC_DECIDED_INTERRUPTED) x->solver.incomplete = true;
    if (status == TC_DECIDED_NO_MEMORY) x->solver.failed = true;
    return status == TC_DECIDED_ADMITTED;
}

/* Check i of rule r (at base): a guard or an equation on the match's values,
 * or the atoms of the store matched that its pattern meets, read by the probe
 * its rule's plans give it (tcalc_plan.c). */
static bool check_holds(Explorer *x, const TcStoredRule *r, uint32_t i, uint32_t base) {
    TcCheck c = explorer_check(x, r, i);
    if (c.kind == TC_CHECK_FORMED) {
        TcTerm value = resolve(x->terms, &x->solver, c.left, base);
        TcTerm sort = resolve(x->terms, &x->solver, c.right, base);
        return formed_value(x, value, sort);
    }
    if (c.kind == TC_CHECK_ISSUE) return reserve_name(x, c.left, base);
    if (check_compares(c.kind)) return order_holds(x, c, base);
    if (c.kind == TC_CHECK_EQUAL || c.kind == TC_CHECK_DIFFERENT) return comparison_holds(x, c, base);
    return region_holds(x, c, base, r->same, i);
}

static bool checks_hold(Explorer *x, const TcStoredRule *r, uint32_t base) {
    for (uint32_t i = 0; i < r->check_count; i++)
        if (!check_holds(x, r, i, base)) return false;
    return true;
}

/* Each equality can look into either operand. Put the operands in one
 * ordered product so nested choices and choices from different tells
 * share the ordinary collection cursor. A variable that receives the
 * whole value still denotes the original, unpermuted occurrence. */
static bool tell_product(Explorer *x, const TcStoredRule *r, TcTerm *pattern, TcTerm *subject) {
    *pattern = *subject = 0;
    if (r->tells > (UINT32_MAX - 1) / 2) return false;
    uint32_t size = 1 + 2 * r->tells;
    TcTerm *p = calloc(size, sizeof *p);
    TcTerm *v = calloc(size, sizeof *v);
    if (!p || !v) { free(p); free(v); return false; }
    TcTerm plain = tc_integer(x->terms, 0);
    bool ok = plain != 0;
    p[0] = v[0] = plain;
    Mark start = mark(&x->solver);
    /* A whole value can be supplied by another equation, in either
     * order. Propagate only forced bindings for deciding what to
     * select. Replay the defining equations themselves at admission. */
    for (uint32_t pass = 0; ok && r->tells > 1 && pass < r->tells; ++pass) {
        size_t before = x->solver.trail_len;
        for (uint32_t i = 1; ok && i < size; i += 2) {
            if (p[i]) continue;
            for (uint32_t side = 0; side < 2; ++side) {
                TcTerm variable = walk(x->terms, &x->solver, tell_at(&x->program, r, i - 1 + side), 0);
                TcKind kind = tc_kind(x->terms, variable);
                if (kind != TC_LOCAL && kind != TC_UNKNOWN) continue;
                TcTerm value = resolve(x->terms, &x->solver, tell_at(&x->program, r, i - side), 0);
                if (!value) { ok = false; break; }
                if (!tc_ground(x->terms, value)) continue;
                ok = assign(&x->solver, kind == TC_LOCAL, tc_index(x->terms, variable), value);
                p[i] = p[i+1] = plain;
                break;
            }
        }
        if (x->solver.trail_len == before) break;
    }
    for (uint32_t i = 1; ok && i < size; i += 2) {
        v[i] = tell_at(&x->program, r, i - 1);
        v[i+1] = tell_at(&x->program, r, i);
        if (p[i]) continue;
        p[i] = p[i+1] = plain;
        for (uint32_t side = 0; side < 2; ++side) {
            uint32_t src = i + side, dst = i + 1 - side;
            TcDecision has = tc_collection_pattern(x->terms, &x->program, v[dst]);
            if (has == TC_DECIDED_DECLINED) continue;
            if (has != TC_DECIDED_ADMITTED) { ok = false; break; }
            TcTerm here = resolve(x->terms, &x->solver, v[src], 0);
            if (!here) { ok = false; break; }
            if (!tc_length(x->terms, here)) continue;
            /* Prefer the side already given by the occurrence. */
            if (!side && !tc_ground(x->terms, here) && tc_ground(x->terms, v[dst])) continue;
            p[src] = v[dst];
            v[src] = here;
            break;
        }
    }
    undo(&x->solver, start);
    *pattern = ok ? tc_expression(x->terms, p, size) : 0;
    *subject = ok ? tc_expression(x->terms, v, size) : 0;
    free(p);
    free(v);
    return *pattern && *subject;
}

static bool tells_hold(Explorer *x, const TcStoredRule *r, uint32_t base, TcTerm view) {
    for (uint32_t i = 0; i < r->tells; i++) {
        TcTerm a = view ? tc_item(x->terms, view, 2*i+1) : tell_at(&x->program, r, 2*i);
        TcTerm b = view ? tc_item(x->terms, view, 2*i+2) : tell_at(&x->program, r, 2*i+1);
        if (!unify(x, a, base, b, base)) return false;
    }
    return true;
}

static TcTerm scoped_product(Explorer *x, TcTerm term) {
    if (!term || !tc_has_binding(x->terms, term)) return term;
    bool ground = tc_ground(x->terms, term);
    if (ground || (x->how.shortcuts == TC_SHORTCUTS_TAKEN && !x->solver.open_values &&
                   !x->terms->digits && !x->terms->norm_count && !x->program.collections &&
                   tc_native_pattern_enabled())) {
        uint64_t before = x->budget.limit - x->budget.spent, remaining = before;
        TcTerm value = 0;
        TcDecision status = tc_frame_value(x->terms, term, &value, &remaining);
        x->budget.spent += before - remaining;
        if (status == TC_DECIDED_ADMITTED) return value;
        if (status != TC_DECIDED_DECLINED) {
            x->solver.failed = x->solver.failed || status == TC_DECIDED_NO_MEMORY;
            x->solver.incomplete = x->solver.incomplete || status == TC_DECIDED_INTERRUPTED;
            return 0;
        }
    }
    term = known_text(x->terms, &x->solver, term);
    if (!term) return 0;
    uint32_t total = x->solver.unknowns;
    NormalProduct previous = x->product;
    TcTerm normalized;
    uint64_t before = x->budget.spent;
    /* A hit pays the same logical cost. At a cut the ordinary request
     * decides the boundary. Occurrence names are read afresh below. */
    if (term == previous.input && total == previous.unknowns &&
        previous.work < x->budget.limit - before) {
        x->budget.spent += previous.work;
        normalized = previous.output;
        total = previous.total;
    } else {
        normalized = 0;
        if (scoped_request(x->terms, &x->solver, &x->budget, TC_SCOPED_MAKE,
                           term, 0, &normalized, &total) != TC_SCOPED_ADMITTED) return 0;
        x->product = (NormalProduct){term, normalized, x->solver.unknowns, total, x->budget.spent - before};
    }
    while (x->solver.unknowns < total)
        if (!fresh_unknown(x->terms, &x->solver)) return 0;
    return normalized;
}

/* A plain transform puts a new atom in the space. A contextual
 * replacement is still a template inside an open focus, possibly with
 * splices. Its sorts come from tc_check_contextual_templates and its
 * assembled result is checked in that focus by record_products. */
static TcTerm made_product(Explorer *x, TcTerm term, bool contextual) {
    if (!contextual && term && (term_node(x->terms, term).binder_flags & TC_INFO_HAS_APPLICATION) &&
        tc_ground(x->terms, term)) {
        uint64_t before = x->budget.limit - x->budget.spent, left = before;
        TcDecision status = tc_check_applications(x->terms, &x->program, &x->how, term, &left);
        x->budget.spent += before - left;
        if (status != TC_DECIDED_ADMITTED) {
            if (status == TC_DECIDED_INTERRUPTED) x->solver.incomplete = true;
            if (status == TC_DECIDED_NO_MEMORY) x->solver.failed = true;
            return 0;
        }
    }
    return scoped_product(x, term);
}

/* A raw body may be used inside a binder. Dangling indices in a made atom, or in
 * the value of an unknown of the state, which stands for a closed term, make a
 * firing inadmissible before it can consume an occurrence. */
static bool values_closed(Explorer *x, uint32_t base) {
    if (!x->solver.open_values) return true;
    Mark start = mark(&x->solver);
    walk_begin(x->terms);
    bool ok = true;
    for (size_t i = 0; ok && i < start.trail; ++i) {
        uint32_t entry = x->solver.trail[i];
        if (!(entry & 1) && entry >> 1 < x->view.unknowns)
            ok = scoped_product(x, close_from(x->terms, &x->solver, unknown_at(&x->solver, entry >> 1), base)) != 0;
    }
    undo(&x->solver, start);
    return ok;
}

static bool products_fit(Explorer *x, const TcStoredRule *r, uint32_t base) {
    if (!scoped_explorer(x)) return true;
    Mark start = mark(&x->solver);
    walk_begin(x->terms);
    bool ok = true;
    for (uint32_t i = 0; ok && i < r->makes; ++i)
        ok = made_product(x, close_from(x->terms, &x->solver, explorer_make(x, r, i), base), r->contextual) != 0;
    undo(&x->solver, start);
    return ok && values_closed(x, base);
}

/* Admission after the matching: tells and checks in the order the
 * interpretation asks (Core.lean asks after the tells). */
static bool admitted(Explorer *x, const TcStoredRule *r, uint32_t base, TcTerm view) {
    bool holds = x->how.ask == TC_ASK_AFTER_TELLS ? tells_hold(x, r, base, view) && checks_hold(x, r, base)
                                               : checks_hold(x, r, base) && tells_hold(x, r, base, view);
    return holds && products_fit(x, r, base);
}

/* An atom of the store under the values found: written out where an unknown of
 * it got one, as a made atom is, since an application may then be a redex. */
static TcTerm valued_atom(Explorer *x, TcTerm atom) {
    TcTerm now = resolve(x->terms, &x->solver, atom, 0);
    return now == atom ? now : made_product(x, now, false);
}

static TcSpelling view_spellings(const Explorer *x) {
    if (x->image) return x->image->input_names;
    return x->view.state < x->states.states ? state_at(&x->states, x->view.state).spellings : 0;
}

static TcSpelling product_names(Explorer *x, const TcStoredRule *r, const Occurrence *pick,
                                TcTerm pattern, TcSpelling layout, TcTerm closed, TcTerm made,
                                const TcTerm *views) {
    return tc_product_spelling(x->terms, x->program.term + r->terms, pick,
        pick ? r->takes + r->reads : 0, r->locals, view_spellings(x), pattern, layout, closed, made,
        x->image ? x->image->port_names : 0, views, r->surrounding);
}

/* A variable in head position can stand for a carrier. When there is no
 * carrier on either side, positional matching already gives the only view.
 * The probe is optional. If it runs out of room, use the general walk. */
static bool positional_view(const Explorer *x, TcTerm a, TcTerm b) {
    uint64_t room = x->budget.limit;
    return !x->program.collections && !x->program.cancellation.outer &&
           !tc_has_binding(x->terms, a) && !tc_has_binding(x->terms, b) &&
           tc_positional_patterns(x->terms, &x->program, a, b, &room) == TC_DECIDED_ADMITTED;
}

/* Substitution and normalization have already determined the result.
 * Follow the same selected occurrences for display purposes only. */
static bool append_product(Explorer *x, uint32_t rule_idx, const TcStoredRule *r, const Occurrence *pick,
                           uint32_t index, TcTerm closed, uint32_t start) {
    TcTerm made = made_product(x, closed, r->contextual);
    if (!made) return false;
    if (!x->next_len) x->next_labels = 0;
    TcSpelling style = 0;
    if (x->terms->spelling && tc_has_binding(x->terms, made)) {
        TcTerm pattern = explorer_make(x, r, index);
        TcSpelling products = explorer_make_products(x, rule_idx, r);
        TcSpelling layout = tc_spell_get(x->terms, products, index, 0, tc_spelling(x->terms, pattern));
        if (!r->selects || !pick)
            style = product_names(x, r, pick, pattern, layout, closed, made, NULL);
        else if (start == UINT32_MAX)
            style = product_names(x, r, pick, pattern, layout, closed, made, x->pick_view);
        else
            style = product_names(x, r, pick, pattern, layout, closed, made,
                                  x->selection_view + 2 * (size_t)start);
        if (x->terms->failed) return false;
    }
    if ((r->assembles && !positional_view(x, made, made)) || (!r->contextual && x->program.collections)) {
        uint64_t before = x->budget.limit - x->budget.spent, left = before;
        TcDecision status = tc_normalize_presented(x->terms, made, true, &x->program, &made, &style, &left);
        x->budget.spent += before - left;
        if (status == TC_DECIDED_NO_MEMORY) x->solver.failed = true;
        if (status == TC_DECIDED_INTERRUPTED) x->solver.incomplete = true;
        if (status != TC_DECIDED_ADMITTED) return false;
    }
    if (x->terms->norm_open_idx != UINT32_MAX) {
        TcNormEntry op = tc_norm_entry_at(x->terms, x->terms->norm_open_idx);
        if (op.aux && made == op.aux) return true;
        if (tc_kind(x->terms, made) == TC_EXPRESSION && tc_length(x->terms, made) >= 1 &&
            tc_item(x->terms, made, 0) == op.head) {
            uint32_t len = tc_length(x->terms, made);
            for (uint32_t j = 1; j < len; ++j) {
                TcTerm elem = tc_item(x->terms, made, j);
                if (x->terms->spelling && tc_has_binding(x->terms, elem)) {
                    TcSpelling esp = tc_spell_child(x->terms, style, j);
                    x->next_labels = tc_spell_cons(x->terms, x->next_labels, (uint32_t)x->next_len,
                                                   esp ? esp : tc_spelling(x->terms, elem));
                    if (x->terms->failed) return false;
                }
                if (!next_push(x, elem)) return false;
            }
            return true;
        }
    }
    if (x->terms->spelling && tc_has_binding(x->terms, made)) {
        x->next_labels = tc_spell_cons(x->terms, x->next_labels, (uint32_t)x->next_len, style);
        if (x->terms->failed) return false;
    }
    return next_push(x, made);
}

/* Appends the made atoms of a match (at base) to x->next, closed. */
static bool append_made(Explorer *x, uint32_t rule_idx, const TcStoredRule *r, uint32_t base, const Occurrence *pick,
                        uint32_t start) {
    if (!r->assembles && !scoped_explorer(x) && native_kernel(x->terms)) {
        TcTerm *roots=calloc(r->makes ? r->makes : 1,sizeof *roots);
        TcTerm *made=calloc(r->makes ? r->makes : 1,sizeof *made);
        if (!roots || !made) { free(roots);free(made);x->solver.failed=true;return false; }
        for (uint32_t i=0;i<r->makes;++i) roots[i]=make_at(&x->program,r,i);
        bool ok=tc_kernel_output(x->terms,&x->solver,roots,r->makes,base,true,made);
        for (uint32_t i=0;ok && i<r->makes;++i) ok=next_push(x,made[i]);
        free(roots);free(made);return ok;
    }
    /* One lexical frame and one completed substitution: sharing this memo
     * across made roots is valid. Other bag members start their own bundle. */
    if (cetta_kernel_note_c) cetta_kernel_note_c();
    walk_begin(x->terms);
    for (uint32_t i = 0; i < r->makes; i++) {
        TcTerm closed = close_from(x->terms, &x->solver, explorer_make(x, r, i), base);
        if (!append_product(x, rule_idx, r, pick, i, closed, start)) return false;
    }
    return true;
}

/* ---- Shortcuts compared -------------------------------------------------------
 * Whether the observation met now (a shortcut's answer, at `point`) is also
 * computed in full and compared: always with shortcuts checked; with them
 * sampled the first of the run and then every n-th, n the shortcut period;
 * never otherwise. */
static bool shortcut_compared(Explorer *x, TcShortcutPoint point) {
    if (x->how.shortcuts == TC_SHORTCUTS_CHECKED) return true;
    if (x->how.shortcuts != TC_SHORTCUTS_SAMPLED) return false;
    uint32_t n = x->how.shortcut_period ? x->how.shortcut_period : 1;
    return x->shortcut_met[point]++ % n == 0;
}

/* The verdict of a comparison at `point`: the shortcut's answer and the full
 * computation's (UINT32_MAX: it ran out of memory, and no comparison was
 * made).  Anything but agreement flags the outcomes. */
static void shortcut_verdict(Explorer *x, TcShortcutPoint point, uint32_t full, uint32_t shortcut) {
    if (full == UINT32_MAX) x->shortcut_uncovered[point]++;
    else if (full != shortcut) x->shortcut_disagreements[point]++;
    else { x->shortcut_agreed[point]++; return; }
    x->disagreed = true;
}

/* ---- The state a firing reaches ---------------------------------------------
 * The view's atoms without the occurrences gone, with the made atoms x->next,
 * all under the solver's present assignments (Core.lean: Firing.result: the
 * taken occurrences leave, the made atoms arrive with new identities, and the
 * information becomes the knowledge).  The atoms of fixed terms are the view's
 * map, changed along the paths of the atoms that left and arrived (path
 * copying: every other node is shared), its hash sum by their hashes; the atoms
 * with unknowns are resolved, those now fixed join the map, the rest are put
 * in canonical form.  With shortcuts checked (or sampled, at the states
 * sampled) the state is also computed in full, every atom listed, resolved and
 * put in canonical form and a map made of them, and the two compared. */

/* An atom of fixed terms leaves (copies UINT32_MAX) or arrives (1) at the state
 * under construction; in a set store an atom present arrives as no change.
 * False when memory ran out. */
static bool state_change(Explorer *x, TcState *s, TcTerm atom, uint32_t copies) {
    uint32_t run = run_of_atom(&x->places, x->terms, atom, true);
    if (run == UINT32_MAX) return false;
    if (copies == 1 && x->how.store == TC_STORE_SET && trie_get(&x->trie, s->atoms, map_key(run, atom)))
        return true;
    if (!map_change(&x->trie, &s->atoms, run, atom, copies, copies)) return false;
    s->sum += copies == 1 ? hash_atom(atom) : 0 - hash_atom(atom);
    s->size += copies;
    return tc_push_u32(realloc, &x->change, &x->changes, &x->change_cap, atom) &&
           tc_push_u32(realloc, &x->change, &x->changes, &x->change_cap, copies);
}

/* The changes, each atom once with its copies added (none of 0 kept),
 * sorted by atom.  False when memory ran out. */
static bool changes_merge_from(Explorer *x, size_t start) {
    size_t n = x->changes / 2;
    for (size_t i = start + 1; i < n; i++)   /* insertion sort: a firing changes a few atoms */
        for (size_t j = i; j > start && x->change[2 * (j - 1)] > x->change[2 * j]; j--)
            for (size_t w = 0; w < 2; w++) {
                uint32_t tmp = x->change[2 * j + w];
                x->change[2 * j + w] = x->change[2 * (j - 1) + w];
                x->change[2 * (j - 1) + w] = tmp;
            }
    size_t kept = start;
    for (size_t i = start; i < n; i++) {
        if (kept > start && x->change[2 * (kept - 1)] == x->change[2 * i]) {
            x->change[2 * (kept - 1) + 1] += x->change[2 * i + 1];
            if (!x->change[2 * (kept - 1) + 1]) kept--;
            continue;
        }
        x->change[2 * kept] = x->change[2 * i];
        x->change[2 * kept + 1] = x->change[2 * i + 1];
        kept++;
    }
    x->changes = 2 * kept;
    return true;
}

/* Whether the occurrence is among the n gone. */
static bool occurrence_gone(const Occurrence *gone, size_t n, Occurrence o) {
    for (size_t i = 0; i < n; i++) if (gone[i] == o) return true;
    return false;
}

/* An atom can be found by its operation and its parts if it is an operation
 * whose parts have nothing left to compute. */
static void note_atom(Explorer *x, TcTerm atom) {
    if (x->every_atom || !tc_has_binding(x->terms, atom)) return;
    TcTerm value = 0;
    uint64_t units = 1;
    x->every_atom = !tc_ground(x->terms, atom) || tc_binder_tag(x->terms, atom) != TC_SYNTAX ||
        tc_closed_value(x->terms, atom, &value, &units) != TC_DECIDED_ADMITTED || value != atom;
}

/* A resolved atom arrives: a fixed one at the map, one with unknowns among
 * x->loose_next.  False when memory ran out. */
static bool state_arrive(Explorer *x, TcState *s, TcTerm atom) {
    if (!atom) return false;
    if (x->dynamic && !x->inspecting && tc_length(x->terms, atom)) {
        TcTerm head = tc_item(x->terms, atom, 0);
        bool rewrite = (x->terms->rewrite_head || x->terms->rewrite_label) &&
            (head == x->terms->rewrite_head || head == x->terms->rewrite_label ||
             (x->terms->rewrite_label && x->program.equations) ||
             tc_binder_tag(x->terms, atom) == TC_BINDER_LAMBDA);
        if (((tc_ground(x->terms, atom) &&
              (rewrite || head == x->terms->await_head || head == x->terms->whenever_head)) ||
             (x->terms->scope_head && head == x->terms->scope_head)) &&
            !tc_reflection_note(&x->reflection, atom)) return false;
    }
    note_atom(x, atom);
    if (term_node(x->terms, atom).ground) return state_change(x, s, atom, 1);
    return tc_push_u32(realloc, &x->loose_next, &x->loose_nexts, &x->loose_next_cap, atom);
}

/* Enters the state of the map s.atoms (held) and the atoms with unknowns
 * x->loose_next (put in canonical form here), made from `parent` by the
 * changes x->change.  UINT32_MAX when memory ran out. */
static uint32_t state_close(Explorer *x, TcState s, uint32_t parent) {
    s.issued = x->solver.issued;
    uint32_t n = (uint32_t)x->loose_nexts;
    bool ground = true;
    if (!reserve(&x->shape_next, &x->shape_next_cap, n ? n : 1) ||
        (n && !canonical_form(x->terms, x->loose_next, &n, x->how.store, &ground, x->shape_next, &s.spellings))) {
        trie_release(&x->trie, s.atoms);
        return UINT32_MAX;
    }
    if (parent != UINT32_MAX) x->last_spelling = s.spellings;
    s.looses = n;
    s.size += n;
    s.unknowns = 0;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t m = max_unknown(x->terms, x->loose_next[i]);
        if (m > s.unknowns) s.unknowns = m;
    }
    s.parent = parent;
    s.name_key = 0;
    if (x->private_names && !s.looses) {
        TcTerm *atoms = malloc((s.size ? s.size : 1) * sizeof *atoms);
        if (atoms) {
            TrieCursor cursor;
            trie_seek(&x->trie, &cursor, s.atoms, 0, UINT64_MAX);
            uint32_t count = 0, copies = 0;
            uint64_t key = 0;
            while (trie_next(&x->trie, &cursor, &key, &copies)) {
                if (!(TcTerm)key) continue;  /* per-relation total */
                if (copies > s.size - count) break;
                for (uint32_t j = 0; j < copies; j++) atoms[count++] = (TcTerm)key;
            }
            if (count == s.size) s.name_key = tc_name_key(x->terms, atoms, count);
            free(atoms);
        }
        if (!s.name_key) { trie_release(&x->trie, s.atoms); return UINT32_MAX; }
    }
    if (parent == UINT32_MAX) x->changes = 0;
    else if (!changes_merge_from(x, 0)) { trie_release(&x->trie, s.atoms); return UINT32_MAX; }
    if (x->trie.failed) { trie_release(&x->trie, s.atoms); return UINT32_MAX; }
    return state_enter(&x->states, &x->trie, s, x->loose_next, x->shape_next, x->change,
                       (uint32_t)(x->changes / 2));
}

/* The state of atoms in canonical form (canonical_form), made from no other.
 * UINT32_MAX when memory ran out. */
static uint32_t state_of_atoms(Explorer *x, const TcTerm *atoms, uint32_t n, TcSpelling labels) {
    TcState s = {.parent = UINT32_MAX, .spellings = labels};
    x->changes = 0;
    x->loose_nexts = 0;
    for (uint32_t i = 0; i < n; i++)
        if (!state_arrive(x, &s, atoms[i])) { trie_release(&x->trie, s.atoms); return UINT32_MAX; }
    return state_close(x, s, UINT32_MAX);
}

/* Check the written operands before beta reduction can expose an
 * acting atom, an open carrier or a cancellation. Reduce before
 * indexing or identifying copies in a set. */
TcDecision tc_entry_value(TcTerms *terms, const ProgramView *program, const TcInterpretation *how,
                          TcTerm atom, TcTerm *value, uint64_t *remaining) {
    *value = atom;
    if (!(term_node(terms, atom).binder_flags & TC_INFO_HAS_APPLICATION) ||
        !tc_ground(terms, atom)) return TC_DECIDED_ADMITTED;
    TcDecision status = tc_check_applications(terms, program, how, atom, remaining);
    if (status != TC_DECIDED_ADMITTED) return status;
    status = tc_closed_value(terms, atom, value, remaining);
    if (status != TC_DECIDED_DECLINED) return status;
    *value = atom;
    return TC_DECIDED_ADMITTED;
}

static TcTerm entry_atom(Explorer *x, TcTerm atom) {
    uint64_t before = x->budget.limit - x->budget.spent, left = before;
    TcTerm value = 0;
    TcDecision status = tc_entry_value(x->terms, &x->program, &x->how, atom, &value, &left);
    x->budget.spent += before - left;
    if (status == TC_DECIDED_INTERRUPTED || status == TC_DECIDED_DECLINED) x->solver.incomplete = true;
    return status == TC_DECIDED_ADMITTED ? value : 0;
}

/* The occurrence numbers and names belong to the written inputs.
 * Reduction may identify two different inputs or remove an inner binder. */
static TcSpelling entry_spelling(TcTerms *terms, const TcTerm *given, size_t n,
                                  size_t i, TcSpelling incoming, TcTerm value) {
    TcTerm written = given[i];
    uint32_t copy = 0;
    if (incoming && tc_has_binding(terms, written))
        for (size_t j = i + 1; j < n; ++j) copy += given[j] == written;
    TcSpelling names = tc_spell_get(terms, incoming, written, copy, tc_spelling(terms, written));
    if (value == written || !names || !tc_has_binding(terms, value)) return names;
    return tc_display_instance(terms, NULL, written, names, value);
}

/* The state of `n` atoms in canonical form. UINT32_MAX leaves the solver's
 * incomplete bit set when the work allowance ended during normalization. */
static uint32_t explorer_state(Explorer *x, const TcTerm *given, size_t n, TcSpelling labels) {
    if (x->terms->norm_count) {
        size_t cap = n > 8 ? n : 8;
        TcTerm *buf = malloc(cap * sizeof *buf);
        if (!buf) return UINT32_MAX;
        OpenLists atoms = {.place = buf, .capacity = cap};
        TcSpelling incoming = labels;
        labels = 0;
        bool ok = true;
        for (size_t i = 0; ok && i < n; ++i) {
            if (!given) { ok = false; break; }
            TcTerm raw = entry_atom(x, given[i]);
            if (!raw) { ok = false; break; }
            TcSpelling sp = entry_spelling(x->terms, given, n, i, incoming, raw);
            if (x->program.collections) {
                uint64_t before = x->budget.limit - x->budget.spent, left = before;
                TcDecision status = tc_normalize_presented(x->terms, raw, false, &x->program, &raw, &sp, &left);
                x->budget.spent += before - left;
                if (status != TC_DECIDED_ADMITTED) {
                    if (status == TC_DECIDED_INTERRUPTED) x->solver.incomplete = true;
                    ok = false;
                    break;
                }
            }
            TcTerm norm = x->terms->spelling ? tc_normalize_term(x->terms, raw, &sp)
                                             : tc_normalize_term(x->terms, raw, NULL);
            if (!norm || x->terms->failed) { ok = false; break; }
            if (x->terms->norm_open_idx != UINT32_MAX) {
                TcNormEntry op = tc_norm_entry_at(x->terms, x->terms->norm_open_idx);
                if (op.aux && norm == op.aux) continue;
                if (tc_kind(x->terms, norm) == TC_EXPRESSION && tc_length(x->terms, norm) >= 1 &&
                    tc_item(x->terms, norm, 0) == op.head) {
                    uint32_t mlen = tc_length(x->terms, norm);
                    for (uint32_t j = 1; ok && j < mlen; ++j) {
                        TcTerm elem = tc_item(x->terms, norm, j);
                        if (!tc_push_u32(realloc, &atoms.place, &atoms.count, &atoms.capacity, elem)) { ok = false; break; }
                        if (x->terms->spelling && tc_has_binding(x->terms, elem)) {
                            TcSpelling esp = tc_spell_child(x->terms, sp, j);
                            labels = tc_spell_cons(x->terms, labels, elem, esp ? esp : tc_spelling(x->terms, elem));
                            if (x->terms->failed) { ok = false; break; }
                        }
                    }
                    continue;
                }
            }
            if (!tc_push_u32(realloc, &atoms.place, &atoms.count, &atoms.capacity, norm)) { ok = false; break; }
            if (x->terms->spelling && tc_has_binding(x->terms, norm)) {
                labels = tc_spell_cons(x->terms, labels, norm, sp);
                if (x->terms->failed) { ok = false; break; }
            }
        }
        uint32_t q = UINT32_MAX;
        if (ok && atoms.count <= UINT32_MAX) {
            uint32_t count = (uint32_t)atoms.count;
            bool ground;
            if (!count) {
                q = state_of_atoms(x, no_items, 0, labels);
            } else if (atoms.place && canonical_form(x->terms, atoms.place, &count, x->how.store, &ground, NULL, &labels)) {
                q = state_of_atoms(x, atoms.place, count, labels);
            }
        }
        free(atoms.place);
        return q;
    }
    TcTerm *atoms = malloc((n ? n : 1) * sizeof *atoms);
    uint32_t count = (uint32_t)n, q = UINT32_MAX;
    bool ground, changed_names = false;
    if (!atoms) return UINT32_MAX;
    if (n) {
        if (!given) { free(atoms); return UINT32_MAX; }
        memcpy(atoms, given, n * sizeof *atoms);
        if (!x->program.binding_free) {
            for (size_t i = 0; i < n; ++i) {
                atoms[i] = entry_atom(x, atoms[i]);
                if (!atoms[i]) { free(atoms); return UINT32_MAX; }
                if (atoms[i] != given[i] && x->terms->spelling && tc_has_binding(x->terms, atoms[i]))
                    changed_names = true;
            }
        }
    }
    bool presented = x->program.contextual || x->program.collections || x->program.cancellation.outer;
    if (given && (presented || changed_names)) {
        uint64_t before = x->budget.limit - x->budget.spent;
        uint64_t remaining = before;
        bool equational = x->program.equations && !x->program.cancellation.outer;
        TcSpelling incoming = labels;
        labels = 0;
        for (size_t i = 0; i < n; ++i) {
            TcSpelling style = entry_spelling(x->terms, given, n, i, incoming, atoms[i]);
            bool typed = x->program.contextual && x->program.constructors &&
                tc_ground(x->terms, atoms[i]) && tc_has_binding(x->terms, atoms[i]);
            TcDecision status = TC_DECIDED_ADMITTED;
            if (equational || typed)
                status = tc_equiv_representative(x->terms, &x->program, &x->how, atoms[i], &atoms[i], &style, &remaining);
            else if (presented)
                status = tc_normalize_presented(x->terms, atoms[i], false, &x->program, &atoms[i], &style, &remaining);
            if (status == TC_DECIDED_ADMITTED && tc_has_binding(x->terms, atoms[i]))
                labels = tc_spell_cons(x->terms, labels, atoms[i], style);
            if (status != TC_DECIDED_ADMITTED) {
                x->budget.spent += before - remaining;
                x->solver.incomplete = status == TC_DECIDED_INTERRUPTED || ((equational || typed) && status == TC_DECIDED_DECLINED);
                free(atoms);
                return UINT32_MAX;
            }
        }
        x->budget.spent += before - remaining;
    }
    if (canonical_form(x->terms, atoms, &count, x->how.store, &ground, NULL, &labels))
        q = state_of_atoms(x, atoms, count, labels);
    free(atoms);
    return q;
}

/* The successor computed in full (above).  UINT32_MAX when memory ran out. */
static uint32_t full_successor(Explorer *x, const Occurrence *gone, size_t ngone) {
    x->listed_len = 0;
    if (!store_atoms(&x->trie, &x->places, x->terms, x->view.atoms, x->view.loose, x->view.shape,
                     (uint32_t)x->view.looses, &x->listed, &x->listed_len, &x->listed_cap))
        return UINT32_MAX;
    size_t kept = 0;
    /* The values that are kept go where listed atoms stood, so the copies are
     * counted while the list is read, and never looked for in it again. */
    TcTerm last = 0;
    uint32_t copy = 0;
    for (size_t i = 0; i < x->listed_len; i++) {   /* listed atoms: copies adjacent */
        TcTerm listed = x->listed[i];
        copy = listed == last ? copy + 1 : 0;
        last = listed;
        if (occurrence_gone(gone, ngone, occurrence(listed, copy))) continue;
        TcTerm atom = valued_atom(x, listed);
        if (!atom) return UINT32_MAX;
        x->listed[kept++] = atom;
    }
    x->listed_len = kept;
    for (size_t i = 0; i < x->next_len; i++) {
        TcTerm atom = valued_atom(x, x->next[i]);
        if (!atom || !tc_push_u32(realloc, &x->listed, &x->listed_len, &x->listed_cap, atom)) return UINT32_MAX;
    }
    uint32_t n = (uint32_t)x->listed_len;
    bool ground;
    if (x->solver.failed || x->terms->failed ||
        !canonical_form(x->terms, x->listed, &n, x->how.store, &ground, NULL, NULL))
        return UINT32_MAX;
    return state_of_atoms(x, x->listed, n, 0);
}

static uint32_t successor_range(Explorer *x, const Occurrence *gone, size_t ngone,
                                size_t first, size_t end) {
    if (x->solver.failed || x->terms->failed) return UINT32_MAX;
    TcState s = {.atoms = x->view.atoms, .sum = x->view.sum,
                 .size = x->view.size - (uint32_t)x->view.looses};
    trie_retain(&x->trie, s.atoms);
    x->changes = 0;
    x->loose_nexts = 0;
    bool ok = true;
    for (size_t i = 0; ok && i < ngone; i++)
        if (term_node(x->terms, occurrence_atom(gone[i])).ground)
            ok = state_change(x, &s, occurrence_atom(gone[i]), UINT32_MAX);
    for (uint32_t i = 0; ok && i < x->view.looses; i++)
        if (!occurrence_gone(gone, ngone, occurrence(loose_at(&x->view, i), loose_copy(&x->view, i))))
            ok = state_arrive(x, &s, valued_atom(x, loose_at(&x->view, i)));
    s.spellings = tc_spell_remove(x->terms, view_spellings(x), gone, ngone);
    for (size_t i = first; ok && i < end; i++) {
        TcTerm atom = valued_atom(x, x->next[i]);
        uint32_t before = s.size;
        ok = state_arrive(x, &s, atom);
        if (ok && x->terms->spelling && tc_has_binding(x->terms, atom) &&
            (s.size != before || !term_node(x->terms, atom).ground)) {
            TcSpelling label = tc_spell_get(x->terms, x->next_labels, (uint32_t)i, 0, tc_spelling(x->terms, atom));
            s.spellings = tc_spell_cons(x->terms, s.spellings, atom, label);
        }
    }
    if (!ok || x->solver.failed || x->terms->failed) { trie_release(&x->trie, s.atoms); return UINT32_MAX; }
    x->last_spelling = s.spellings;
    uint32_t parent = x->view.state < VIEW_ONE ? x->view.state : UINT32_MAX;
    uint32_t q = state_close(x, s, parent);
    if (q == UINT32_MAX || !shortcut_compared(x, TC_SHORTCUT_STATE)) return q;
    uint32_t full = full_successor(x, gone, ngone);
    shortcut_verdict(x, TC_SHORTCUT_STATE, full, q);
    return full;
}

static uint32_t successor_state(Explorer *x, const Occurrence *gone, size_t ngone) {
    return successor_range(x, gone, ngone, 0, x->next_len);
}

/* Frame slots for one more match, its locals from `base` on, unassigned.
 * False (and the solver failed) when memory ran out: then the slots are not
 * there, and nothing may be unified at that base. */
static bool frame(Explorer *x, uint32_t base, const TcStoredRule *r) {
    if (!reserve(&x->solver.local, &x->solver.local_cap, (size_t)base + r->locals + 1)) {
        x->solver.failed = true;
        return false;
    }
    memset(x->solver.local + base, 0, r->locals * sizeof *x->solver.local);
    return true;
}

/* Records a match, its selection (x->pick) in pattern order, so that it can be
 * fitted into a bag again. */
static bool record_member(Explorer *x, uint32_t rule, uint32_t total, bool alone,
                          uint32_t successor, uint32_t firing) {
    TcMember e = {.rule = rule, .start = (uint32_t)x->selections, .successor = successor,
                  .firing = firing, .alone = alone, .tell_view = x->tell_view};
    if (x->selections > UINT32_MAX - total) return false;
    /* A joint step replays the chosen member views, but it still takes
     * the original occurrences. Different choices can share a subject. */
    if (x->program.rule[rule].selects && total) {
        if (!reserve(&x->selection_view, &x->selection_view_cap, 2 * (x->selections + total))) return false;
        for (size_t i = 0; i < 2 * (size_t)total; ++i) x->selection_view[2 * x->selections + i] = x->pick_view[i];
    }
    for (uint32_t i = 0; i < total; i++)
        if (!tc_push_u64(realloc, &x->selection, &x->selections, &x->selection_cap, x->pick[i]))
            return false;
    if (!tc_push_u32(realloc, &x->member_spelling, &x->member_spellings, &x->member_spelling_cap, x->last_spelling))
        return false;
    if (!tc_push_member(realloc, &x->member, &x->members, &x->member_cap, e)) {
        x->member_spellings--;
        return false;
    }
    return true;
}

/* Two matches of one rule that select the same atom terms, though not the same
 * occurrences, are two members of the step, with one admission and one
 * successor: a state is a bag of terms.  The members met at a state are kept by
 * rule and atom terms, so that a successor is computed once.  The table is a
 * shortcut: a member it cannot hold is computed again, to the same end. */
static uint64_t selection_hash(uint32_t rule, const Occurrence *pick, uint32_t total) {
    uint64_t h = (rule + 1) * UINT64_C(0x9E3779B97F4A7C15);
    if (pick) {
        for (uint32_t i = 0; i < total; i++)
            h = (h ^ occurrence_atom(pick[i])) * UINT64_C(0x100000001B3);
    }
    return h ^ (h >> 29);
}

/* Whether a member with rule and the atom terms of x->pick was met at this
 * state; then *met is that member and *index (when non-null) its position. */
static bool known_selection_at(const Explorer *x, uint32_t rule, uint32_t total,
                               TcMember *met, size_t *index) {
    for (size_t i = x->known_cap ? selection_hash(rule, x->pick, total) & (x->known_cap - 1) : 0;
         x->known_cap && x->known[i]; i = (i + 1) & (x->known_cap - 1)) {
        size_t pos = x->known[i] - 1;
        const TcMember *e = &x->member[pos];
        const Occurrence *other = x->selection ? x->selection + e->start : NULL;
        bool same = e->rule == rule;
        if (!other && total) return false;
        for (uint32_t j = 0; other && same && j < total; j++)
            same = occurrence_atom(other[j]) == occurrence_atom(x->pick[j]);
        if (same) { *met = *e; if (index) *index = pos; return true; }
    }
    return false;
}

static bool known_selection(const Explorer *x, uint32_t rule, uint32_t total, TcMember *met) {
    return known_selection_at(x, rule, total, met, NULL);
}

static void remember_selection(Explorer *x, uint32_t m, uint32_t total) {
    if (x->program.rule[x->member[m].rule].selects || x->member[m].tell_view) return;
    if ((x->known_used + 1) * 2 > x->known_cap) {   /* grow, and put back what is known */
        size_t cap = x->known_cap ? x->known_cap * 2 : 64;
        uint32_t *grown = calloc(cap, sizeof *grown);
        if (!grown) return;
        for (size_t i = 0; i < x->known_cap; i++) {
            if (!x->known[i]) continue;
            const TcMember *e = &x->member[x->known[i] - 1];
            uint32_t n = x->program.rule[e->rule].takes + x->program.rule[e->rule].reads;
            size_t j = selection_hash(e->rule, x->selection ? x->selection + e->start : NULL, n) & (cap - 1);
            while (grown[j]) j = (j + 1) & (cap - 1);
            grown[j] = x->known[i];
        }
        free(x->known);
        x->known = grown;
        x->known_cap = cap;
    }
    const TcMember *e = &x->member[m];
    size_t j = selection_hash(e->rule, x->selection ? x->selection + e->start : NULL, total) & (x->known_cap - 1);
    while (x->known[j]) j = (j + 1) & (x->known_cap - 1);
    x->known[j] = m + 1;
    x->known_used++;
}

/* Forgets the members of the last state. */
static void forget_members(Explorer *x) {
    x->members = 0;
    x->member_spellings = 0;
    x->selections = 0;
    if (x->known_used) memset(x->known, 0, x->known_cap * sizeof *x->known);
    x->known_used = 0;
}

/* Up to symmetry, a match is its rule and the bags of (pattern, occurrence)
 * pairs it takes and reads: which of two identical patterns took which
 * occurrence is not part of it.  So the selections met are those whose
 * occurrences rise along each run of identical patterns (strictly for takes,
 * which are distinct occurrences), one per match.  Returns the latest position
 * before k in the same part (take or read) with the same pattern, or
 * UINT32_MAX. */
static uint32_t identical_before(const Explorer *x, const TcStoredRule *r, uint32_t k) {
    uint32_t first = k < r->takes ? 0 : r->takes;
    TcTerm pattern = pattern_at(&x->program, r, k);
    for (uint32_t j = k; j-- > first;)
        if (pattern_at(&x->program, r, j) == pattern) return j;
    return UINT32_MAX;
}

/* Whether the discipline's bags may hold matches not admitted on their own:
 * bag, synchronous and maximal ask their members' checks only at the joint
 * information (Bag.Admits, Bag.AdmitsSnapshot). */
static bool loose_members(TcStep step) {
    return step == TC_STEP_BAG || step == TC_STEP_SYNCHRONOUS || step == TC_STEP_MAXIMAL;
}

/* ---- Independent firings explored once (step one) -------------------------
 * Two firings are independent at a state p of fixed terms (no unknowns) when
 * their rules are positive (their checks are equations) and their selections
 * fit together: every take an occurrence of its own, every read an occurrence
 * no take takes.  The tree's commutation theorems
 * (RuleSyntax/JointFirings/Independent.lean) say what follows: the bag of the
 * two is admitted exactly when each is (admitsOwn_iff_members), and it is a
 * run in either order, ending at the same atoms (any_order).  So the two
 * orders of an independent pair end at one state.
 *
 * The exploration uses this under step one.  Expanding state x, first reached
 * from p by a, a match u admitted at x that is independent of a at p, whose
 * rule and atom terms were met at p (reaching p.u) and where a's were met at
 * p.u in turn, reaches what a reached there: the firing is looked up, not made
 * again.  (Only the pairs met at the state x was first reached from are so
 * looked up; those at its other parents are computed.)  The state looked up
 * must have no unknowns either, so that
 * its canonical form is the one a computation would give.  Every step is still
 * found with the state it reaches, so outcomes, counts and cycles are as
 * before.  The table is a shortcut: when it cannot grow, firings are computed. */
static uint64_t fired_hash(uint32_t state, uint32_t rule, const TcTerm *terms, uint32_t n) {
    uint64_t h = (state + UINT64_C(1)) * UINT64_C(0x9E3779B97F4A7C15) ^ (rule + UINT64_C(1));
    for (uint32_t i = 0; i < n; i++) h = (h ^ terms[i]) * UINT64_C(0x100000001B3);
    return h ^ (h >> 29);
}

/* The number of atom terms firing k selects: its terms run to the next one's. */
static uint32_t fired_terms(const Fired *f, size_t k) {
    size_t end = 4 * (k + 1) < f->firings ? f->firing[4 * (k + 1) + 2] : f->terms;
    return (uint32_t)(end - f->firing[4 * k + 2]);
}

/* The firing met at `state` by `rule` selecting these atom terms, or UINT32_MAX. */
static uint32_t fired_find(const Fired *f, uint32_t state, uint32_t rule, const TcTerm *terms,
                           uint32_t n) {
    if (!f->slots) return UINT32_MAX;
    for (size_t i = fired_hash(state, rule, terms, n) & (f->slots - 1); f->slot[i];
         i = (i + 1) & (f->slots - 1)) {
        const uint32_t *e = f->firing + 4 * (size_t)(f->slot[i] - 1);
        if (e[0] == state && e[1] == rule &&
            (n == 0 || memcmp(f->term + e[2], terms, n * sizeof *terms) == 0))
            return f->slot[i] - 1;
    }
    return UINT32_MAX;
}

static bool fired_grow(Fired *f) {
    size_t slots = f->slots ? f->slots * 2 : 1024;
    uint32_t *slot = calloc(slots, sizeof *slot);
    if (!slot) return false;
    for (size_t k = 0; k < f->firings / 4; k++) {
        const uint32_t *e = f->firing + 4 * k;
        size_t i = fired_hash(e[0], e[1], f->term + e[2], fired_terms(f, k)) & (slots - 1);
        while (slot[i]) i = (i + 1) & (slots - 1);
        slot[i] = (uint32_t)k + 1;
    }
    free(f->slot);
    f->slot = slot;
    f->slots = slots;
    return true;
}

/* Adds a firing met; its index, or UINT32_MAX when memory ran out. */
static uint32_t fired_add(Fired *f, uint32_t state, uint32_t rule, const TcTerm *terms,
                          uint32_t n, uint32_t successor) {
    size_t count = f->firings / 4;
    if ((count + 1) * 2 > f->slots && !fired_grow(f)) return UINT32_MAX;
    uint32_t words[4] = {state, rule, (uint32_t)f->terms, successor};
    for (uint32_t i = 0; i < n; i++)
        if (!tc_push_u32(realloc, &f->term, &f->terms, &f->term_cap, terms[i])) return UINT32_MAX;
    for (int i = 0; i < 4; i++)
        if (!tc_push_u32(realloc, &f->firing, &f->firings, &f->firing_cap, words[i]))
            return UINT32_MAX;
    size_t i = fired_hash(state, rule, terms, n) & (f->slots - 1);
    while (f->slot[i]) i = (i + 1) & (f->slots - 1);
    f->slot[i] = (uint32_t)count + 1;
    return (uint32_t)count;
}

/* Marks `firing` as the one that first reached `state`; false on memory. */
static bool fired_first(Fired *f, uint32_t state, uint32_t firing) {
    if (state >= f->firsts) {
        size_t firsts = f->firsts ? f->firsts : 64;
        while (firsts <= state) firsts *= 2;
        uint32_t *g = realloc(f->first, firsts * sizeof *g);
        if (!g) return false;
        memset(g + f->firsts, 0, (firsts - f->firsts) * sizeof *g);
        f->first = g;
        f->firsts = firsts;
    }
    f->first[state] = firing + 1;
    return true;
}

static void fired_free(Fired *f) { free(f->firing); free(f->term); free(f->slot); free(f->first); }

/* The atom terms the match decided selects (x->pick), in pattern order, in
 * x->key. */
static bool selection_key(Explorer *x, uint32_t total) {
    if (total > x->key_cap) {
        TcTerm *grown = realloc(x->key, total * sizeof *grown);
        if (!grown) return false;
        x->key = grown;
        x->key_cap = total;
    }
    for (uint32_t i = 0; i < total; i++) x->key[i] = occurrence_atom(x->pick[i]);
    return true;
}

/* A positive rule (Scope.Positive): its checks are equations and guards,
 * each decided on the match's own values; it has no absence, count or
 * predicate query, which read the rest of the state. */
static bool positive_rule(const ProgramView *v, uint32_t rule) {
    TcStoredRule r = rule_at(v, rule);
    if (r.selects || r.assembles || r.tell_choices) return false;
    for (uint32_t i = 0; i < r.check_count; i++)
        if (!check_binary(check_at(v, &r, i).kind)) return false;
    return true;
}

/* How many atoms of state q, a state of fixed terms, are the term. */
static uint32_t state_count(const Explorer *x, uint32_t q, TcTerm term) {
    uint32_t head = 0, length = 0;
    place_of_atom(x->terms, term, &head, &length);
    uint32_t run = place_find(&x->places, head, length);
    return run == UINT32_MAX ? 0 : trie_get(&x->trie, state_at(&x->states, q).atoms, map_key(run, term));
}

/* Whether two selections of atom terms (each a rule's takes, then its reads)
 * fit together in state q: every take an occurrence of its own, every read an
 * occurrence no take takes.  Their joint selection is then enabled as one
 * commit. */
static bool selections_fit(const Explorer *x, uint32_t q, const TcTerm *a, uint32_t a_takes,
                           uint32_t a_total, const TcTerm *b, uint32_t b_takes, uint32_t b_total) {
    for (uint32_t i = 0; i < a_total + b_total; i++) {
        TcTerm t = i < a_total ? a[i] : b[i - a_total];
        bool earlier = false, read = false;
        uint32_t takes = 0;
        for (uint32_t j = 0; j < a_total + b_total; j++) {
            TcTerm s = j < a_total ? a[j] : b[j - a_total];
            if (s != t) continue;
            if (j < i) earlier = true;
            if (j < a_takes || (j >= a_total && j - a_total < b_takes)) takes++;
            else read = true;
        }
        if (!earlier && takes + (read ? 1u : 0u) > state_count(x, q, t))
            return false;
    }
    return true;
}

/* The state the match decided (rule x->fire_rule, selection x->pick) reaches
 * when it is the second order of an independent pair met before; UINT32_MAX
 * when it is not.  Independent: at a state p of fixed terms, two firings of
 * positive rules whose selections fit together.  Independent.lean's
 * admitsOwn_iff_members admits their bag, and any_order runs it in both
 * orders to one state, so the state a reached from p.u is u's here. */
static uint32_t derived_successor(Explorer *x, uint32_t total) {
    const Fired *f = &x->fired;
    if (!x->derive || !x->ground || x->at >= f->firsts || !f->first[x->at]) return UINT32_MAX;
    size_t a = f->first[x->at] - 1;                       /* p --a--> the state expanded */
    uint32_t p = f->firing[4 * a], a_rule = f->firing[4 * a + 1];
    const TcTerm *a_terms = f->term + f->firing[4 * a + 2];
    if (state_at(&x->states, p).looses || !positive_rule(&x->program, x->fire_rule) ||
        !positive_rule(&x->program, a_rule) || !selection_key(x, total))
        return UINT32_MAX;
    uint32_t u = fired_find(f, p, x->fire_rule, x->key, total);   /* p --u--> p.u */
    if (u == UINT32_MAX) return UINT32_MAX;
    uint32_t far = fired_find(f, f->firing[4 * (size_t)u + 3], a_rule, a_terms,
                              fired_terms(f, a));                  /* p.u --a--> */
    if (far == UINT32_MAX) return UINT32_MAX;
    uint32_t target = f->firing[4 * (size_t)far + 3];
    if (state_at(&x->states, target).looses ||
        !selections_fit(x, p, x->key, x->fire.takes, total, a_terms,
                        rule_at(&x->program, a_rule).takes, fired_terms(f, a)))
        return UINT32_MAX;
#ifdef CETTA_MUTATION_TCALC_DERIVED_SUCCESSOR
    /* The negative control of the comparison (test-tcalc-shortcuts-comparison):
     * the first successor looked up is another state. */
    static bool perturbed;
    if (!perturbed) {
        perturbed = true;
        return target ? target - 1 : 1;
    }
#endif
    return target;
}

/* Keeps the match decided, admitted at the state expanded and reaching
 * `successor`, among the firings met: its index, or UINT32_MAX when firings
 * are not kept. */
static uint32_t remember_firing(Explorer *x, uint32_t total, uint32_t successor) {
    if (!x->derive) return UINT32_MAX;
    uint32_t k = selection_key(x, total)
               ? fired_add(&x->fired, x->at, x->fire_rule, x->key, total, successor) : UINT32_MAX;
    if (k == UINT32_MAX) x->derive = false;   /* without room, every firing is computed */
    return k;
}

/* ---- One match decided ---------------------------------------------------
 * A match is a rule (x->fire) and a selection of occurrences for its patterns
 * (x->pick), unified in the solver.  The order of its decision is the protocol
 * tc_fire, declared in Fire.module and checked by Cesta: the tells and the
 * checks in the order of the ask axis, the trail undone on every path, a match
 * recorded as admitted only after both.  The hooks below are its steps. */

/* Whether a step reads a member's own successor: step one steps to it and
 * unique to its one member's; every other step reads bags of members, whose
 * results it computes, so a member's own successor is never asked for. */
static bool own_successors_read(TcStep step) { return step == TC_STEP_ONE || step == TC_STEP_UNIQUE; }

/* Whether the admission of a member makes the atoms of its rule, and so finds out whether they fit. */
static bool makes_own_atoms(const Explorer *x) {
    return !x->has_store && (x->delta || own_successors_read(x->how.step));
}

static bool tc_fire_after_tells(Explorer *x) { return x->how.ask == TC_ASK_AFTER_TELLS; }
static bool tc_fire_mark(Explorer *x) { x->fire_mark = mark(&x->solver); return true; }
static void tc_fire_undo(Explorer *x) { undo(&x->solver, x->fire_mark); }
/* The trail's transfer, which tc_fire never uses: every path undoes the trail,
 * since a successor is computed and none of the solver's bindings is kept. */
__attribute__((unused)) static void tc_fire_keep(Explorer *x) { (void)x; }
static bool tc_fire_tells(Explorer *x) {
    TcStoredRule r = x->fire;
    return tells_hold(x, &r, 0, x->tell_view) &&
        (loose_members(x->how.step) || (makes_own_atoms(x) ? values_closed(x, 0) : products_fit(x, &r, 0)));
}
/* The checks of the match: none left when the steps of its plan decided
 * them (tcalc_plan.c: placed checks, decided once their values are fixed). */
static bool tc_fire_checks(Explorer *x) {
    TcStoredRule r = x->fire;
    return (x->plan_checked && values_fixed(x)) || checks_hold(x, &r, 0);
}
static bool tc_fire_checks_first(Explorer *x) { return tc_fire_checks(x); }
static bool tc_fire_loose(Explorer *x) { return loose_members(x->how.step); }

static TcCommitStatus instantiate_sort(Explorer *x, TcTerm scheme, TcTerm *type) {
    *type = resolve(x->terms, &x->solver, scheme, 0);
    if (*type && !tc_ground(x->terms, *type)) return TC_COMMIT_INTERRUPTED;
    *type = scoped_product(x, *type);
    if (x->solver.failed || x->terms->failed) return TC_COMMIT_NO_MEMORY;
    if (x->solver.incomplete || (*type && !tc_ground(x->terms, *type))) return TC_COMMIT_INTERRUPTED;
    return *type ? TC_COMMIT_DONE : TC_COMMIT_REFUSED;
}

/* tc_decide's admit: the host commits the occurrences taken and the atoms
 * made.  The buffer the made atoms are returned in is reserved first, so that
 * nothing can fail after the host's effects. */
static bool store_admit_selected(Explorer *x, uint32_t rule_idx, const TcStoredRule *r,
                                 const TcOccurrence *selected) {
    if (x->solver.failed || x->terms->failed) return false;
    if (!x->store.commit) { x->store_status = TC_STORE_INVALIDATED; return false; }
    x->next_len = 0;
    if (!append_made(x, rule_idx, r, 0, x->pick, UINT32_MAX) ||
        !reserve(&x->terms->decided, &x->terms->decided_cap, x->next_len ? x->next_len : 1))
        return false;
    if (x->image) {
        x->image->output_names = x->next_len ? x->next_labels : 0;
        x->image->output_issued = x->solver.issued;
    }
    if (x->image && x->image->instantiate) {
        TcEndpointSorts sorts = {0};
        TcCommitStatus status = instantiate_sort(x, r->sort, &sorts.source);
        if (status == TC_COMMIT_DONE) {
            if (r->sort == r->target_sort) sorts.target = sorts.source;
            else status = instantiate_sort(x, r->target_sort, &sorts.target);
        }
        if (status != TC_COMMIT_DONE) { x->commit = status; return true; }
        x->image->sorts = sorts;
    }
    const TcStoreOps *ops = &x->store;
    TcOccurrence empty_taken = 0;
    TcTerm empty_made = 0;
    if (r->takes) {
        if (!selected) return false;
        if (x->next_len) {
            if (!x->next) return false;
            x->commit = ops->commit(ops->store, x->terms, selected, r->takes,
                                    x->next, x->next_len);
        } else
            x->commit = ops->commit(ops->store, x->terms, selected, r->takes,
                                    &empty_made, 0);
    } else if (x->next_len) {
        if (!x->next) return false;
        x->commit = ops->commit(ops->store, x->terms, &empty_taken, 0,
                                x->next, x->next_len);
    } else {
        x->commit = ops->commit(ops->store, x->terms, &empty_taken, 0,
                                &empty_made, 0);
    }
    /* A host can fail after publishing. Only an effect-free refusal or
     * allocation failure may release the reserved names for reuse. */
    if (!(x->image && x->image->branching) && x->commit != TC_COMMIT_REFUSED && x->commit != TC_COMMIT_NO_MEMORY &&
        x->terms->issued < x->solver.issued) x->terms->issued = x->solver.issued;
    if (x->commit == TC_COMMIT_DONE) {
        if (x->next_len) memcpy(x->terms->decided, x->next, x->next_len * sizeof *x->next);
        x->terms->decided_len = x->next_len;
    }
    return true;
}

static bool store_admit(Explorer *x, const TcStoredRule *r) {
    const TcOccurrence *selected = x->selected;
    return store_admit_selected(x, x->fire_rule, r, selected);
}

static const Occurrence no_occurrences[1];

/* ---- Ground step-one delta selection (observe=run / observe=final) --------
 * Compares candidate firings (S - T_1 + M_1) vs (S - T_2 + M_2) on a shared
 * ground base state S using only the sorted disjoint reduced deltas (T, M)
 * and the top (max_takes + 1) atom occurrences of S in term_order. */

static bool delta_sort_terms(const TcTerms *t, TcTerm *a, uint32_t n) {
    if (n <= 1) return true;
    if (n == 2) {
        if (term_order(t, a[0], a[1]) > 0) {
            TcTerm tmp = a[0];
            a[0] = a[1];
            a[1] = tmp;
        }
        return true;
    }
    if (n <= 16) {
        for (uint32_t i = 1; i < n; i++) {
            TcTerm v = a[i];
            uint32_t j = i;
            while (j > 0 && term_order(t, a[j - 1], v) > 0) {
                a[j] = a[j - 1];
                j--;
            }
            a[j] = v;
        }
        return true;
    }
    return tc_sort_terms(t, a, n);
}

static bool delta_compute_top(Explorer *x) {
    DeltaRun *d = &x->delta_run;
    if (d->top_ready) return true;
    uint64_t need = (uint64_t)d->max_takes + 1u;
    size_t cap = (size_t)need + 1u;
    if (!reserve(&d->top_atom, &d->top_atom_cap, cap) ||
        !reserve(&d->top_cnt, &d->top_cnt_cap, cap) ||
        !d->top_atom || !d->top_cnt)
        return false;
    d->top_len = 0;
    uint64_t total = 0;
    const TcTerms *terms = x->terms;
    const Places *p = &x->places;
    uint32_t atoms = x->view.atoms;
    for (size_t o = 0; o < p->orders; o++) {
        uint32_t run = p->order[o];
        TrieCursor c;
        trie_seek(&x->trie, &c, atoms, map_key(run, 1), map_key(run, UINT32_MAX));
        uint64_t key = 0;
        uint32_t copies = 0;
        while (trie_next(&x->trie, &c, &key, &copies)) {
            TcTerm g = (TcTerm)key;
            if (total >= need && d->top_len > 0 &&
                term_order(terms, g, d->top_atom[d->top_len - 1]) <= 0)
                continue;
            size_t pos = d->top_len;
            while (pos > 0 && term_order(terms, g, d->top_atom[pos - 1]) > 0) {
                d->top_atom[pos] = d->top_atom[pos - 1];
                d->top_cnt[pos] = d->top_cnt[pos - 1];
                pos--;
            }
            d->top_atom[pos] = g;
            d->top_cnt[pos] = copies;
            d->top_len++;
            total += copies;
            while (d->top_len > 0 && total - d->top_cnt[d->top_len - 1] >= need) {
                total -= d->top_cnt[d->top_len - 1];
                d->top_len--;
            }
        }
    }
    d->top_ready = true;
    return true;
}

/* Whether S - T holds any atom strictly greater than x_star in term_order. */
static bool delta_has_base_gt(const TcTerms *terms, const TcTerm *top_atom, const uint32_t *top_cnt,
                              size_t top_len, const TcTerm *t, uint32_t nt, TcTerm x_star) {
    for (size_t i = 0; i < top_len; i++) {
        TcTerm a = top_atom[i];
        if (term_order(terms, a, x_star) <= 0) return false;
        uint32_t taken = 0;
        for (uint32_t j = 0; j < nt; j++)
            if (t[j] == a) taken++;
        if (top_cnt[i] > taken) return true;
    }
    return false;
}

/* Pure delta phase of lexicographic comparison of (S - T_1 + M_1) vs
 * (S - T_2 + M_2): returns -1, 0, or 1 when decided from (T, M) alone, or
 * -3 (pos > neg: test S - T_2 > *out_x) / 3 (pos < neg: test S - T_1 > *out_x). */
static int delta_lex_diff(const TcTerms *terms,
                          const TcTerm *t1, uint32_t nt1, const TcTerm *m1, uint32_t nm1,
                          const TcTerm *t2, uint32_t nt2, const TcTerm *m2, uint32_t nm2,
                          TcTerm *out_x) {
    uint32_t im1 = 0, it2 = 0, im2 = 0, it1 = 0;
    while (im1 < nm1 || it2 < nt2 || im2 < nm2 || it1 < nt1) {
        TcTerm cur = 0;
        if (im1 < nm1) cur = m1[im1];
        if (it2 < nt2 && (!cur || term_order(terms, t2[it2], cur) < 0)) cur = t2[it2];
        if (im2 < nm2 && (!cur || term_order(terms, m2[im2], cur) < 0)) cur = m2[im2];
        if (it1 < nt1 && (!cur || term_order(terms, t1[it1], cur) < 0)) cur = t1[it1];
        uint32_t pos = 0, neg = 0;
        while (im1 < nm1 && m1[im1] == cur) { im1++; pos++; }
        while (it2 < nt2 && t2[it2] == cur) { it2++; pos++; }
        while (im2 < nm2 && m2[im2] == cur) { im2++; neg++; }
        while (it1 < nt1 && t1[it1] == cur) { it1++; neg++; }
        if (pos != neg) {
            *out_x = cur;
            if (pos > neg) {
                if (nm2 > 0 && term_order(terms, m2[nm2 - 1], cur) > 0) return -1;
                return -3;
            }
            if (nm1 > 0 && term_order(terms, m1[nm1 - 1], cur) > 0) return 1;
            return 3;
        }
    }
    *out_x = 0;
    return 0;
}

static int delta_pick_order(const TcTerms *terms, uint32_t rule_a, const Occurrence *pick_a, uint32_t len_a,
                            uint32_t rule_b, const Occurrence *pick_b, uint32_t len_b) {
    if (rule_a != rule_b) return rule_a < rule_b ? -1 : 1;
    uint32_t n = len_a < len_b ? len_a : len_b;
    for (uint32_t k = 0; k < n; k++) {
        Occurrence oa = pick_a[k], ob = pick_b[k];
        if (oa == ob) continue;
        TcTerm ra = occurrence_atom(oa), rb = occurrence_atom(ob);
        int c = ra != rb ? term_order(terms, ra, rb) : (oa >> 32) < (ob >> 32) ? -1 : 1;
        if (c) return c;
    }
    return len_a < len_b ? -1 : len_a > len_b ? 1 : 0;
}

static bool delta_set_best(Explorer *x, uint32_t nt_eff, uint32_t nm_eff,
                           uint32_t nt_raw, uint32_t nm_raw, uint32_t pick_len) {
    DeltaRun *d = &x->delta_run;
    if (!reserve(&d->best_t, &d->best_t_cap, nt_eff ? nt_eff : 1) ||
        !reserve(&d->best_m, &d->best_m_cap, nm_eff ? nm_eff : 1) ||
        !reserve(&d->best_raw_m, &d->best_raw_m_cap, nm_raw ? nm_raw : 1))
        return false;
    size_t want_rt = nt_raw ? nt_raw : 1;
    if (want_rt > d->best_raw_t_cap) {
        size_t cap = d->best_raw_t_cap ? d->best_raw_t_cap : 8;
        while (cap < want_rt) {
            if (cap > SIZE_MAX / 2 / sizeof *d->best_raw_t) return false;
            cap *= 2;
        }
        Occurrence *grown = realloc(d->best_raw_t, cap * sizeof *grown);
        if (!grown) return false;
        d->best_raw_t = grown;
        d->best_raw_t_cap = cap;
    }
    size_t want_pk = x->terms->spelling && pick_len ? pick_len : 0;
    if (want_pk > d->best_pick_cap) {
        size_t cap = d->best_pick_cap ? d->best_pick_cap : 8;
        while (cap < want_pk) {
            if (cap > SIZE_MAX / 2 / sizeof *d->best_pick) return false;
            cap *= 2;
        }
        Occurrence *grown = realloc(d->best_pick, cap * sizeof *grown);
        if (!grown) return false;
        d->best_pick = grown;
        d->best_pick_cap = cap;
    }
    if (nt_eff && d->best_t && d->tmp_t) memcpy(d->best_t, d->tmp_t, nt_eff * sizeof *d->best_t);
    if (nm_eff && d->best_m && d->tmp_m) memcpy(d->best_m, d->tmp_m, nm_eff * sizeof *d->best_m);
    if (nt_raw && d->best_raw_t && x->pick) memcpy(d->best_raw_t, x->pick, nt_raw * sizeof *d->best_raw_t);
    if (nm_raw && d->best_raw_m && x->next) memcpy(d->best_raw_m, x->next, nm_raw * sizeof *d->best_raw_m);
    if (want_pk && d->best_pick && x->pick) memcpy(d->best_pick, x->pick, want_pk * sizeof *d->best_pick);
    d->best_t_len = nt_eff;
    d->best_m_len = nm_eff;
    d->best_raw_t_len = nt_raw;
    d->best_raw_m_len = nm_raw;
    d->best_labels = nm_raw ? x->next_labels : 0;
    d->best_rule = x->fire_rule;
    d->best_pick_len = want_pk;
    d->has_best = true;
    return true;
}

static uint64_t delta_key_hash(const TcTerm *t, uint32_t nt, const TcTerm *m, uint32_t nm) {
    uint64_t h = ((uint64_t)nt << 32 | nm) * UINT64_C(0x9E3779B97F4A7C15) ^ UINT64_C(0xCBF29CE484222325);
    for (uint32_t i = 0; i < nt; i++) h = (h ^ t[i]) * UINT64_C(0x100000001B3);
    h ^= UINT64_C(0x517CC1B727220A95);
    for (uint32_t i = 0; i < nm; i++) h = (h ^ m[i]) * UINT64_C(0x100000001B3);
    return h ^ (h >> 29);
}

static bool delta_pool_rehash(DeltaRun *d, size_t want) {
    size_t cap = d->slots ? d->slots : 64;
    while (cap < want) {
        if (cap > SIZE_MAX / 2 / sizeof *d->slot) return false;
        cap *= 2;
    }
    uint32_t *slot = calloc(cap, sizeof *slot);
    if (!slot) return false;
    size_t count = d->metas / 12, mask = cap - 1;
    for (size_t k = 0; k < count; k++) {
        if (!d->meta) { free(slot); return false; }
        const uint32_t *e = d->meta + 12 * k;
        const TcTerm *et = e[1] && d->pool_t ? d->pool_t + e[0] : no_items;
        const TcTerm *em = e[3] && d->pool_m ? d->pool_m + e[2] : no_items;
        size_t h = (size_t)delta_key_hash(et, e[1], em, e[3]) & mask;
        while (slot[h]) h = (h + 1) & mask;
        slot[h] = (uint32_t)k + 1u;
    }
    free(d->slot);
    d->slot = slot;
    d->slots = cap;
    return true;
}

static bool delta_pool_add(Explorer *x, uint32_t nt_eff, uint32_t nm_eff,
                           uint32_t nt_raw, uint32_t nm_raw, uint32_t pick_len) {
    DeltaRun *d = &x->delta_run;
    size_t count = d->metas / 12;
    const TcTerm *t = nt_eff && d->tmp_t ? d->tmp_t : no_items;
    const TcTerm *m = nm_eff && d->tmp_m ? d->tmp_m : no_items;
    uint64_t hash = delta_key_hash(t, nt_eff, m, nm_eff);
    if (d->slots && d->slot && d->meta) {
        size_t mask = d->slots - 1;
        for (size_t h = (size_t)hash & mask; d->slot[h]; h = (h + 1) & mask) {
            size_t idx = (size_t)(d->slot[h] - 1u);
            uint32_t e0 = d->meta[12 * idx + 0], e1 = d->meta[12 * idx + 1];
            uint32_t e2 = d->meta[12 * idx + 2], e3 = d->meta[12 * idx + 3];
            if (e1 == nt_eff && e3 == nm_eff &&
                (!nt_eff || (d->pool_t && memcmp(d->pool_t + e0, t, nt_eff * sizeof *t) == 0)) &&
                (!nm_eff || (d->pool_m && memcmp(d->pool_m + e2, m, nm_eff * sizeof *m) == 0))) {
                bool better = false;
                if (x->terms->spelling) {
                    uint32_t erule = d->meta[12 * idx + 9];
                    uint32_t epk_off = d->meta[12 * idx + 10], epk_len = d->meta[12 * idx + 11];
                    const Occurrence *pa = pick_len && x->pick ? x->pick : no_occurrences;
                    const Occurrence *pb = epk_len && d->pool_pk ? d->pool_pk + epk_off : no_occurrences;
                    better = delta_pick_order(x->terms, x->fire_rule, pa, pick_len, erule, pb, epk_len) < 0;
                }
                if (better) {
                    if ((nt_raw && !x->pick) || (nm_raw && !x->next) || (pick_len && !x->pick)) return false;
                    uint32_t off_rt = (uint32_t)d->pool_rts, off_rm = (uint32_t)d->pool_rms;
                    uint32_t off_pk = (uint32_t)d->pool_pks;
                    for (uint32_t i = 0; i < nt_raw; i++)
                        if (!tc_push_u64(realloc, &d->pool_rt, &d->pool_rts, &d->pool_rt_cap, x->pick[i])) return false;
                    for (uint32_t i = 0; i < nm_raw; i++)
                        if (!tc_push_u32(realloc, &d->pool_rm, &d->pool_rms, &d->pool_rm_cap, x->next[i])) return false;
                    for (uint32_t i = 0; i < pick_len; i++)
                        if (!tc_push_u64(realloc, &d->pool_pk, &d->pool_pks, &d->pool_pk_cap, x->pick[i])) return false;
                    d->meta[12 * idx + 4] = off_rt;
                    d->meta[12 * idx + 5] = nt_raw;
                    d->meta[12 * idx + 6] = off_rm;
                    d->meta[12 * idx + 7] = nm_raw;
                    d->meta[12 * idx + 8] = nm_raw ? x->next_labels : 0;
                    d->meta[12 * idx + 9] = x->fire_rule;
                    d->meta[12 * idx + 10] = off_pk;
                    d->meta[12 * idx + 11] = pick_len;
                }
                return true;
            }
        }
    }
    if (2 * (count + 1) > d->slots && !delta_pool_rehash(d, 2 * (count + 1))) return false;
    if (!d->slot) return false;
    uint32_t keep_pk = x->terms->spelling ? pick_len : 0;
    if ((nt_raw && !x->pick) || (nm_raw && !x->next) || (keep_pk && !x->pick)) return false;
    uint32_t off_t = (uint32_t)d->pool_ts, off_m = (uint32_t)d->pool_ms;
    uint32_t off_rt = (uint32_t)d->pool_rts, off_rm = (uint32_t)d->pool_rms;
    uint32_t off_pk = (uint32_t)d->pool_pks;
    for (uint32_t i = 0; i < nt_eff; i++)
        if (!tc_push_u32(realloc, &d->pool_t, &d->pool_ts, &d->pool_t_cap, t[i])) return false;
    for (uint32_t i = 0; i < nm_eff; i++)
        if (!tc_push_u32(realloc, &d->pool_m, &d->pool_ms, &d->pool_m_cap, m[i])) return false;
    for (uint32_t i = 0; i < nt_raw; i++)
        if (!tc_push_u64(realloc, &d->pool_rt, &d->pool_rts, &d->pool_rt_cap, x->pick[i])) return false;
    for (uint32_t i = 0; i < nm_raw; i++)
        if (!tc_push_u32(realloc, &d->pool_rm, &d->pool_rms, &d->pool_rm_cap, x->next[i])) return false;
    for (uint32_t i = 0; i < keep_pk; i++)
        if (!tc_push_u64(realloc, &d->pool_pk, &d->pool_pks, &d->pool_pk_cap, x->pick[i])) return false;
    uint32_t rec[12] = {off_t, nt_eff, off_m, nm_eff, off_rt, nt_raw, off_rm, nm_raw,
                        nm_raw ? x->next_labels : 0, x->fire_rule, off_pk, keep_pk};
    for (int i = 0; i < 12; i++)
        if (!tc_push_u32(realloc, &d->meta, &d->metas, &d->meta_cap, rec[i])) return false;
    size_t mask = d->slots - 1, h = (size_t)hash & mask;
    while (d->slot[h]) h = (h + 1) & mask;
    d->slot[h] = (uint32_t)count + 1u;
    return true;
}

static bool delta_run_offer(Explorer *x, uint32_t ntaken, uint32_t total) {
    if (x->delta_run.fallback) return true;
    uint32_t nmade = (uint32_t)x->next_len;
    if (((ntaken || total) && !x->pick) || (nmade && !x->next)) { x->solver.failed = true; return false; }
    for (uint32_t i = 0; i < nmade; i++) {
        if (!term_node(x->terms, x->next[i]).ground) {
            x->delta_run.fallback = true;
            return true;
        }
    }
    if (!reserve(&x->delta_run.tmp_t, &x->delta_run.tmp_t_cap, ntaken ? ntaken : 1) ||
        !reserve(&x->delta_run.tmp_m, &x->delta_run.tmp_m_cap, nmade ? nmade : 1) ||
        !x->delta_run.tmp_t || !x->delta_run.tmp_m) {
        x->solver.failed = true;
        return false;
    }
    for (uint32_t i = 0; i < ntaken; i++) x->delta_run.tmp_t[i] = occurrence_atom(x->pick[i]);
    for (uint32_t i = 0; i < nmade; i++) x->delta_run.tmp_m[i] = x->next[i];
    if (!delta_sort_terms(x->terms, x->delta_run.tmp_t, ntaken) ||
        !delta_sort_terms(x->terms, x->delta_run.tmp_m, nmade)) {
        x->solver.failed = true;
        return false;
    }
    uint32_t nt_eff = 0, nm_eff = 0;
    if (x->how.store == TC_STORE_MULTISET) {
        uint32_t i = 0, j = 0;
        while (i < ntaken && j < nmade) {
            int c = term_order(x->terms, x->delta_run.tmp_t[i], x->delta_run.tmp_m[j]);
            if (c < 0) x->delta_run.tmp_t[nt_eff++] = x->delta_run.tmp_t[i++];
            else if (c > 0) x->delta_run.tmp_m[nm_eff++] = x->delta_run.tmp_m[j++];
            else { i++; j++; }
        }
        while (i < ntaken) x->delta_run.tmp_t[nt_eff++] = x->delta_run.tmp_t[i++];
        while (j < nmade) x->delta_run.tmp_m[nm_eff++] = x->delta_run.tmp_m[j++];
    } else {
        uint32_t ut = 0, um = 0;
        for (uint32_t i = 0; i < ntaken; i++)
            if (ut == 0 || x->delta_run.tmp_t[i] != x->delta_run.tmp_t[ut - 1])
                x->delta_run.tmp_t[ut++] = x->delta_run.tmp_t[i];
        for (uint32_t j = 0; j < nmade; j++)
            if (um == 0 || x->delta_run.tmp_m[j] != x->delta_run.tmp_m[um - 1])
                x->delta_run.tmp_m[um++] = x->delta_run.tmp_m[j];
        uint32_t i = 0, j = 0;
        while (i < ut && j < um) {
            int c = term_order(x->terms, x->delta_run.tmp_t[i], x->delta_run.tmp_m[j]);
            if (c < 0) x->delta_run.tmp_t[nt_eff++] = x->delta_run.tmp_t[i++];
            else if (c > 0) {
                TcTerm atom = x->delta_run.tmp_m[j];
                if (state_count(x, x->at, atom) == 0) x->delta_run.tmp_m[nm_eff++] = atom;
                j++;
            } else { i++; j++; }
        }
        while (i < ut) x->delta_run.tmp_t[nt_eff++] = x->delta_run.tmp_t[i++];
        while (j < um) {
            TcTerm atom = x->delta_run.tmp_m[j];
            if (state_count(x, x->at, atom) == 0) x->delta_run.tmp_m[nm_eff++] = atom;
            j++;
        }
        if (nt_eff == 0 && nm_eff == 0) return true;
    }
    if (x->delta_run.rotating) {
        if (!delta_pool_add(x, nt_eff, nm_eff, ntaken, nmade, total)) {
            x->solver.failed = true;
            return false;
        }
        return true;
    }
    if (!x->delta_run.has_best) {
        if (!delta_set_best(x, nt_eff, nm_eff, ntaken, nmade, total)) {
            x->solver.failed = true;
            return false;
        }
        return true;
    }
    TcTerm x_star = 0;
    int cmp = 0;
    {
        const TcTerm *ct = nt_eff ? x->delta_run.tmp_t : no_items;
        const TcTerm *cm = nm_eff ? x->delta_run.tmp_m : no_items;
        const TcTerm *bt = x->delta_run.best_t_len && x->delta_run.best_t ? x->delta_run.best_t : no_items;
        const TcTerm *bm = x->delta_run.best_m_len && x->delta_run.best_m ? x->delta_run.best_m : no_items;
        cmp = delta_lex_diff(x->terms, ct, nt_eff, cm, nm_eff,
                             bt, (uint32_t)x->delta_run.best_t_len, bm, (uint32_t)x->delta_run.best_m_len, &x_star);
    }
    if (cmp == -3 || cmp == 3) {
        if (!delta_compute_top(x)) { x->solver.failed = true; return false; }
        const TcTerm *top_a = x->delta_run.top_len && x->delta_run.top_atom ? x->delta_run.top_atom : no_items;
        const uint32_t *top_c = x->delta_run.top_len && x->delta_run.top_cnt ? x->delta_run.top_cnt : no_items;
        if (cmp == -3) {
            const TcTerm *bt = x->delta_run.best_t_len && x->delta_run.best_t ? x->delta_run.best_t : no_items;
            cmp = delta_has_base_gt(x->terms, top_a, top_c, x->delta_run.top_len,
                                    bt, (uint32_t)x->delta_run.best_t_len, x_star) ? -1 : 1;
        } else {
            const TcTerm *ct = nt_eff && x->delta_run.tmp_t ? x->delta_run.tmp_t : no_items;
            cmp = delta_has_base_gt(x->terms, top_a, top_c, x->delta_run.top_len,
                                    ct, nt_eff, x_star) ? 1 : -1;
        }
    }
    bool replace = cmp < 0;
    if (!replace && cmp == 0 && x->terms->spelling) {
        const Occurrence *pa = total && x->pick ? x->pick : no_occurrences;
        const Occurrence *pb = x->delta_run.best_pick_len && x->delta_run.best_pick
                             ? x->delta_run.best_pick : no_occurrences;
        replace = delta_pick_order(x->terms, x->fire_rule, pa, total,
                                   x->delta_run.best_rule, pb, (uint32_t)x->delta_run.best_pick_len) < 0;
    }
    if (replace && !delta_set_best(x, nt_eff, nm_eff, ntaken, nmade, total)) {
        x->solver.failed = true;
        return false;
    }
    return true;
}

/* Admitted on its own: a member, with its successor when the step reads it,
 * looked up (the second order of an independent pair met before) or computed.
 * With shortcuts checked (or sampled, at the successors sampled) one looked up
 * is computed as well, and the two compared. */
static bool tc_fire_admit(Explorer *x) {
    if (x->independent && x->solver.incomplete) return true;
    TcStoredRule r = x->fire;
    if (x->has_store) return store_admit(x, &r);
    uint32_t total = r.takes + r.reads;
    if (x->scheduling) {
        /* Until the states are materialized, successor is the index of
         * the first member with this exact rule and tuple of terms. */
        if (x->members >= UINT32_MAX || !append_made(x, x->fire_rule, &r, 0, x->pick, UINT32_MAX) ||
            !record_member(x, x->fire_rule, total, true, (uint32_t)x->members, UINT32_MAX))
            return false;
        remember_selection(x, (uint32_t)x->members - 1, total);
        return true;
    }
    if (x->joint) {
        if (x->next_len > UINT32_MAX - r.makes) {
            x->joint = false;
        } else {
            uint32_t first = (uint32_t)x->next_len;
            if (!append_made(x, x->fire_rule, &r, 0, x->pick, UINT32_MAX) ||
                !record_member(x, x->fire_rule, total, true, first, UINT32_MAX)) return false;
            remember_selection(x, (uint32_t)x->members - 1, total);
            return true;
        }
    }
    if (x->delta_run.active) {
        size_t before = x->next_len = 0;
        if (!append_made(x, x->fire_rule, &r, 0, x->pick, UINT32_MAX)) {
            x->next_len = before;
            return !x->solver.failed && !x->terms->failed;
        }
        return delta_run_offer(x, r.takes, total);
    }
    if (!makes_own_atoms(x)) {   /* no successor (0), as for a loose member */
        x->last_spelling = 0;
        if (!record_member(x, x->fire_rule, total, true, 0, UINT32_MAX)) return false;
        remember_selection(x, (uint32_t)x->members - 1, total);
        return true;
    }
    x->last_spelling = 0;
    uint32_t succ = x->delta ? UINT32_MAX : derived_successor(x, total);
    bool compared = succ != UINT32_MAX && shortcut_compared(x, TC_SHORTCUT_SUCCESSOR);
    if (succ == UINT32_MAX || compared) {
        size_t before = x->next_len = x->delta ? x->next_len : 0;
        if (!append_made(x, x->fire_rule, &r, 0, x->pick, UINT32_MAX)) {   /* an atom with a loose index, or no allowance: no firing */
            x->next_len = before;
            return !x->solver.failed && !x->terms->failed;
        }
        if (x->delta) return true;   /* one store: its atoms made */
        uint32_t own = successor_state(x, x->pick, r.takes);
        if (compared) shortcut_verdict(x, TC_SHORTCUT_SUCCESSOR, own, succ);
        succ = own;
    }
    if (succ == UINT32_MAX) return false;
    if (x->independent && x->solver.incomplete) return true;
    uint32_t firing = remember_firing(x, total, succ);
    if (!record_member(x, x->fire_rule, total, true, succ, firing)) return false;
    remember_selection(x, (uint32_t)x->members - 1, total);
    return true;
}

/* Solvable but not admitted on its own: a member only the steps bag, synchronous
 * and maximal admit. */
static bool tc_fire_admit_loose(Explorer *x) {
    uint32_t total = x->fire.takes + x->fire.reads;
    x->last_spelling = 0;
    if (!record_member(x, x->fire_rule, total, false, 0, UINT32_MAX)) return false;
    remember_selection(x, (uint32_t)x->members - 1, total);
    return true;
}

#include "tcalc_fire.generated.h"

static TcDecision store_decision(TcStoreStatus s);
static TcDecision commit_decision(TcCommitStatus c);

/* With step one, each selection is independent. A unification problem
 * with no determined answer says nothing about a sibling. Remember the
 * unresolved choice, even after its bindings have been rolled back.
 * A state containing such a choice cannot be terminal. Neither a shared
 * budget stop nor a joint firing can be split this way. */
static void postpone_match(Explorer *x) {
    if (x->independent && x->solver.incomplete && x->solver.unresolved &&
        !x->terms->failed && !x->solver.failed && x->budget.spent < x->budget.limit) {
        x->solver.incomplete = x->solver.unresolved = false;
        x->pending = x->outstanding = true;
    }
}

/* Walk the same equation choices for the internal store and a host
 * cursor. A single-result caller keeps the successful substitution.
 * Enumerating callers roll it back after each offered result. */
static TcDecision tell_trials(Explorer *x, uint32_t rule, const TcStoredRule *r,
                              const TcOccurrence *selected, uint64_t *count) {
    TcTerm pattern = 0, subject = 0;
    if (r->tell_choices && !tell_product(x, r, &pattern, &subject)) {
        x->solver.failed = true;
        return TC_DECIDED_NO_MEMORY;
    }
    TcCollectionSearch search = {0};
    TcDecision result = TC_DECIDED_DECLINED;
    do {
        TcTerm view = 0;
        if (pattern) {
            result = member_view(x, &search, false, pattern, subject, &view);
            if (result != TC_DECIDED_ADMITTED) break;
            result = TC_DECIDED_DECLINED;
        }
        if (!x->has_store) {
            x->tell_view = view;
            if (tc_fire(x) == tc_fire_engine_failure) result = TC_DECIDED_NO_MEMORY;
            x->tell_view = 0;
            if (result != TC_DECIDED_NO_MEMORY) postpone_match(x);
        } else {
            Mark before = mark(&x->solver);
            if (admitted(x, r, 0, view)) {
                if (!count) { result = TC_DECIDED_ADMITTED; break; }
                if (!store_admit_selected(x, rule, r, selected))
                    result = x->solver.incomplete ? TC_DECIDED_INTERRUPTED : TC_DECIDED_NO_MEMORY;
                else if (x->commit == TC_COMMIT_DONE) (*count)++;
                else if (x->commit != TC_COMMIT_REFUSED) result = commit_decision(x->commit);
            }
            undo(&x->solver, before);
        }
        if (x->store_status != TC_STORE_READY && x->has_store) result = store_decision(x->store_status);
        else if (x->solver.incomplete) result = TC_DECIDED_INTERRUPTED;
        else if (x->solver.failed || x->terms->failed) result = TC_DECIDED_NO_MEMORY;
    } while (pattern && result == TC_DECIDED_DECLINED);
    tc_collection_search_free(&search);
    return result;
}

/* The match of rule `rule` and the selection x->pick, its patterns unified
 * with its atoms: decided, or the decision of the same atom terms met before
 * reused. */
static bool decide_selection(Explorer *x, uint32_t rule) {
    if (x->delta_run.active && x->delta_run.fallback) return true;
    TcStoredRule r = rule_at(&x->program, rule);
    uint32_t total = r.takes + r.reads;
    TcMember same = {0};
    size_t pos = 0;
    x->decided++;
    if (!r.selects && !r.tell_choices && known_selection_at(x, rule, total, &same, &pos)) {
        x->last_spelling = x->member_spelling && pos < x->member_spellings ? x->member_spelling[pos] : 0;
        if (x->scheduling)
            return tc_push_u32(realloc, &x->revive, &x->revivals, &x->revive_cap, same.successor);
        return record_member(x, rule, total, same.alone, same.successor, same.firing);
    }
    x->fire = r;
    x->fire_rule = rule;
    if (r.tell_choices) return tell_trials(x, rule, &r, NULL, NULL) == TC_DECIDED_DECLINED;
    return tc_fire(x) != tc_fire_engine_failure && !x->solver.failed;
}

/* ---- Running a plan ---------------------------------------------------------
 * A rule's matches are met by running one of its plans (tcalc_plan.c): each
 * probe's atoms in turn, each unified with its pattern, each check decided at
 * its step, the match decided at the end.  This is the one way a rule is run:
 * over a state's view (the matches the discipline can use, each recorded as a
 * member), and over the one store of a run by delta (each match admitted adds
 * the atoms it makes; tcalc_delta.c), where the plan entering by pattern d
 * meets d's atoms from delta_lo on, the atoms before delta_lo for the patterns
 * written before d, and every atom for those written after it (the
 * semi-naive split).
 *
 * Over a view the matches are those the discipline can use: each one admitted
 * on its own, and for bag, synchronous and maximal also each one whose own
 * information (its matching and its tells) is solvable.  Its takes are
 * distinct occurrences and a read is never a taken occurrence
 * (Core.lean: Firing.Shapes and Enabled), whatever order the plan meets them
 * in.  Under step one a step is one match and a state is a bag of terms, so
 * two selections that differ only in which copy of an atom term they choose
 * reach the same state: at each probe one copy of each atom term is tried (an
 * atom's copies are met one after another).  The other steps count every copy,
 * since their members are occurrences. */
static bool delta_decide(Explorer *x, uint32_t rule);

/* Whether the plan's probes before op k met pattern j. */
static bool plan_met(const ProgramView *v, uint32_t plan, uint32_t k, uint32_t j) {
    for (uint32_t i = 0; i < k; i++)
        if (plan_op(v, plan, i, 0) == PLAN_PROBE && plan_op(v, plan, i, 1) == j) return true;
    return false;
}

/* Whether occurrence o may not be met by pattern `pattern` at op k: a take
 * meets an occurrence no pattern met before it holds, a read one no take met
 * before it holds. */
static bool plan_clash(const Explorer *x, const PlanRun *run, const TcStoredRule *r, uint32_t k, uint32_t pattern,
                       Occurrence o) {
    bool take = pattern < r->takes;
    for (uint32_t i = 0; i < k; i++) {
        if (plan_op(&x->program, run->plan, i, 0) != PLAN_PROBE) continue;
        uint32_t j = plan_op(&x->program, run->plan, i, 1);
        if ((take || j < r->takes) && pick_at(x, j) == o) return true;
    }
    return false;
}

/* A required input is evidence supplied by the store. Read the selected
 * occurrence itself, never a substitution that this firing just guessed.
 * Output positions remain available to the scoped unifier. */
static bool compatible_call(Explorer *x, TcTerm contract, uint32_t port, TcTerm atom) {
    if (!contract) return true;
    TcTerm path = tc_item(x->terms, contract, 1);
    if (tc_value(x->terms, tc_item(x->terms, path, 0)) != port) return true;
    uint32_t binders = 0;
    for (uint32_t j = 1; j < tc_length(x->terms, path); ++j) {
        uint32_t index = (uint32_t)tc_value(x->terms, tc_item(x->terms, path, j));
        if (index >= tc_length(x->terms, atom)) return false;
        if (index == 1 && tc_binder_tag(x->terms, atom) == TC_BINDER_LAMBDA) ++binders;
        atom = tc_item(x->terms, atom, index);
    }
    uint64_t remaining = x->budget.limit - x->budget.spent;
    TcTerm inputs = tc_item(x->terms, contract, 2);
    TcTerm outputs = tc_item(x->terms, contract, 3);
    TcDecision status = tc_call_compatible(x->terms, &x->program, atom, inputs, outputs, binders, &remaining);
    x->budget.spent = x->budget.limit - remaining;
    if (status == TC_DECIDED_INTERRUPTED) x->solver.incomplete = true;
    if (status == TC_DECIDED_NO_MEMORY) x->solver.failed = true;
    return status == TC_DECIDED_ADMITTED;
}

/* A scoped application can change its outer shape, but a literal
 * constructor cannot. In a plain port, the first argument of that
 * constructor is also positional. Never descend into carrier members,
 * where a permutation may put a different value in that position. */
bool tc_heads_disagree(const TcTerms *t, TcTerm left, TcTerm right, bool positional) {
    while (left != right) {
        TcNode a = term_node(t, left), b = term_node(t, right);
        if (a.kind != TC_EXPRESSION || b.kind != TC_EXPRESSION || !a.length || !b.length) return false;
        TcTerm l = tc_item(t, left, 0), r = tc_item(t, right, 0);
        if (term_node(t, l).kind != TC_SYMBOL || term_node(t, r).kind != TC_SYMBOL) return false;
        if (l != r) return true;
        if (!positional || a.length < 2 || b.length < 2) return false;
        left = tc_item(t, left, 1);
        right = tc_item(t, right, 1);
        positional = false;
    }
    return false;
}

/* A choice that is open in a running plan. A probe offers the atoms it
 * meets. A pattern that selects from collections offers the views of the
 * atom it met. An offer that is taken binds, and what it bound is undone
 * before the next one. Only indices are kept, so a choice survives the
 * growth of the term table, the trie and the trail. */
struct PlanChoice {
    Candidates atoms;         /* a probe's cursor, while another probe is open within it */
    DeltaCursor window;
    Mark before;
    uint32_t outer;           /* the probe around this one, as PlanRun.probe */
    uint32_t step, port;      /* the plan's step, and its pattern */
    TcTerm tried;             /* step one: the atom term offered last */
    TcSpelling names;         /* the display names of the atom whose views these are */
    size_t base, views;       /* its part of the decisions taken in collections (x->align) */
    bool by_delta, by_view;   /* it offers atoms of the one store, or views */
    bool again, taken;        /* a view was asked for before; an offer is taken */
};

/* Enumerate the collection views also used for a contextual redex.
 * The ordinary scoped unifier decides each view and owns its bindings.
 * A single attempt that declines can leave other choices in the search. */
static TcDecision member_view(Explorer *x, TcCollectionSearch *search, bool single, TcTerm pattern, TcTerm subject,
                              TcTerm *view) {
    if (!search->advance && positional_view(x, pattern, subject)) {
        *view = subject;
        search->advance = true;
        return TC_DECIDED_ADMITTED;
    }
    uint64_t before = x->budget.limit - x->budget.spent, left = before;
    TcDecision status = single
        ? tc_collection_try(x->terms, search, pattern, subject, &x->program, NULL, 0, view, &left)
        : tc_collection_next(x->terms, search, pattern, subject, &x->program, NULL, 0, view, &left);
    x->budget.spent += before - left;
    if (status == TC_DECIDED_NO_MEMORY) x->solver.failed = true;
    if (status == TC_DECIDED_INTERRUPTED || search->needs_formation) {
        x->solver.incomplete = true;
        return TC_DECIDED_INTERRUPTED;
    }
    return status;
}

/* Back to the innermost open choice. With none left the plan is over. */
static inline void plan_return(PlanRun *run) { run->live = run->back = run->open != 0; }

/* Opens a choice at the plan's step. Its decisions in collections follow
 * those of the choices before it. */
static bool open_choice(Explorer *x, PlanRun *run, uint32_t port) {
    if (!x->choice || run->open >= x->choice_cap) { x->solver.failed = true; return false; }
    size_t base = 0;
    if (run->open) {
        const PlanChoice *outer = &x->choice[run->open - 1];
        base = outer->base + outer->views;
    }
    PlanChoice *c = &x->choice[run->open++];
    c->step = run->at;
    c->port = port;
    c->tried = 0;
    c->names = 0;
    c->base = base;
    c->views = 0;
    c->by_delta = c->by_view = c->again = c->taken = false;
    run->back = true;
    return true;
}

/* Opens the choice among the atoms the probe at the plan's step meets. */
static bool open_probe(Explorer *x, PlanRun *run, const TcStoredRule *r) {
    uint32_t k = run->at, port = plan_op(&x->program, run->plan, k, 1);
    uint32_t probe = plan_op(&x->program, run->plan, k, 2);
    if (!open_choice(x, run, port)) return false;
    uint32_t outer = run->probe;
    if (outer && x->choice[outer - 1].by_delta) x->choice[outer - 1].window = run->window;
    else if (outer) x->choice[outer - 1].atoms = run->atoms;
    x->choice[run->open - 1].outer = outer;
    run->probe = run->open;
    if (run->seed && !k) {
        /* The entry plan starts at this port. A representative copy is
         * enough for step one. The remaining probes still enforce all
         * multiplicities, aliases, and shared bindings. */
        run->atoms = (Candidates){.g = run->seed, .g_copies = 1, .bound = NO_OCCURRENCE};
        return port == run->entry;
    }
    if (x->delta) {   /* the one store's atoms in the window */
        uint32_t lo = 0, hi = run->size;
        if (run->entry != UINT32_MAX) {   /* the semi-naive split */
            if (port == run->entry) lo = run->delta_lo;
            else if (port < run->entry) hi = run->delta_lo;
        }
        DeltaCursor window = {0};
        if (lo < hi && !delta_probe(x, probe, 0, lo, hi, &window)) { x->solver.failed = true; return false; }
        run->window = window;
        x->choice[run->open - 1].by_delta = true;
        return true;
    }
    Occurrence bound = NO_OCCURRENCE;
    if (x->how.matches == TC_MATCHES_SYMMETRIC) {
        uint32_t twin = identical_before(x, r, port);   /* from the twin's occurrence on (a take: past it) */
        if (twin != UINT32_MAX && plan_met(&x->program, run->plan, k, twin))
            bound = pick_at(x, twin) + (port < r->takes ? (uint64_t)1 << 32 : 0);
    }
    TcTerm pattern = pattern_at(&x->program, r, port);
    Candidates atoms = {.bound = bound};
    if (r->self == port + 1 && x->how.shortcuts != TC_SHORTCUTS_NONE) {
        /* The self-clause has a known term, including all its binders.
         * Its copies are precisely the range stored under that term. */
        uint32_t place = run_of_atom(&x->places, x->terms, pattern, false);
        if (place != UINT32_MAX) {
            atoms.g = pattern;
            atoms.g_copies = trie_get(&x->trie, x->view.atoms, map_key(place, pattern));
            cand_bound_shape(x, &atoms);
        }
    } else if ((!x->terms->slot_keys || !slot_probe(x, pattern, bound, &atoms)) &&
               !cand_probe(x, probe, 0, bound, &atoms)) {
        x->solver.failed = true;
        return false;
    }
    run->atoms = atoms;
    return true;
}

/* The next atom of the innermost choice becomes the pattern's, or it is
 * passed over. With none left the choice is closed. */
static bool offer_atom(Explorer *x, PlanRun *run, const TcStoredRule *r) {
    uint32_t top = run->open - 1, step = x->choice[top].step, port = x->choice[top].port;
    bool by_delta = x->choice[top].by_delta;
    Occurrence o = NO_OCCURRENCE;
    if (by_delta) {
        uint32_t at = delta_next(x, &run->window);
        if (at != UINT32_MAX) o = occurrence(delta_atom(&x->delta_store, at), 0);
    } else if (!cand_visit(x, &run->atoms, &o)) return true;
    if (o == NO_OCCURRENCE) {
        uint32_t outer = x->choice[top].outer;
        run->probe = outer;
        if (outer && x->choice[outer - 1].by_delta) run->window = x->choice[outer - 1].window;
        else if (outer) run->atoms = x->choice[outer - 1].atoms;
        run->open = top;
        plan_return(run);
        return true;
    }
    if (!by_delta) {
        TcTerm atom = occurrence_atom(o);
        /* A loose occurrence must never be filled by the very firing
         * that needs it to be a closed transform at entry. */
        if (r->self == port + 1 && atom != pattern_at(&x->program, r, port)) return true;
        if (plan_clash(x, run, r, step, port, o)) return true;
        if (x->how.step == TC_STEP_ONE) {
            if (atom == x->choice[top].tried) return true;   /* another copy of the term just tried */
            x->choice[top].tried = atom;
        }
    }
    x->choice[top].before = mark(&x->solver);
    x->choice[top].taken = true;
    x->met++;
    pick_put(x, port, o);
    run->at = step + 1;
    run->back = false;
    return true;
}

/* One view of the atom the pattern met is compared with it. When the choice
 * of members gives no view, other choices can be left. */
static bool offer_view(Explorer *x, PlanRun *run, const TcStoredRule *r) {
    PlanChoice *c = &x->choice[run->open - 1];
    TcTerm pattern = pattern_at(&x->program, r, c->port), atom = occurrence_atom(pick_at(x, c->port)), view = 0;
    TcDecision status = TC_DECIDED_DECLINED;
    if (!c->again || (c->views && !x->solver.incomplete)) {
        x->align.base = c->base;
        x->align.length = c->views;
        x->align.advance = c->again;
        x->align.needs_formation = false;
        x->align.source_names = c->names;
        x->align.view_names = 0;
        status = member_view(x, &x->align, true, pattern, atom, &view);
        c->views = x->align.length;
        c->again = true;
        if (status == TC_DECIDED_DECLINED && c->views) return true;
    }
    if (status != TC_DECIDED_ADMITTED) {
        --run->open;
        plan_return(run);
        return !x->solver.failed && !x->terms->failed;
    }
    c->before = mark(&x->solver);
    c->taken = true;
    x->pick_view[2 * (size_t)c->port] = view;
    x->pick_view[2 * (size_t)c->port + 1] = x->align.view_names;
    run->at = c->step + 1;
    run->back = !unify(x, pattern, 0, view, 0);
    return !x->solver.failed && !x->terms->failed;
}

/* Compares the pattern of the plan's step with the atom it met. A pattern
 * that selects from collections opens the choice among the atom's views. */
static bool plan_unify(Explorer *x, PlanRun *run, const TcStoredRule *r) {
    uint32_t port = plan_op(&x->program, run->plan, run->at, 1);
    Occurrence met = pick_at(x, port);
    TcTerm pattern = pattern_at(&x->program, r, port), subject = occurrence_atom(met);
    if (!compatible_call(x, r->argument_sorts, port, subject)) {
        plan_return(run);
        return !x->solver.failed;
    }
    if (r->selects) {
        TcSpelling names = tc_spelling(x->terms, subject);
        if (r->self != port + 1) {
            names = x->terms->spelling && tc_has_binding(x->terms, subject)
                ? tc_spell_get(x->terms, view_spellings(x), subject, (uint32_t)(met >> 32), names) : 0;
            if (!open_choice(x, run, port)) return false;
            PlanChoice *c = &x->choice[run->open - 1];
            c->names = names;
            c->by_view = true;
            return true;
        }
        x->pick_view[2 * (size_t)port] = subject;
        x->pick_view[2 * (size_t)port + 1] = names;
    }
    if (unify_at(x, pattern, 0, subject, 0, !r->selects)) ++run->at;
    else plan_return(run);
    return !x->solver.failed;
}

/* One step of a running plan: a probe or a view offers its next choice and
 * the step after it is taken with it, a check is decided, or the match is,
 * where the tells, takes and makes begin (the protocol tc_fire's). Where a
 * value is not fixed before the last pattern is met, the protocol asks the
 * checks. A search that is run to its end and one that is interrupted take
 * these same steps. */
static inline __attribute__((always_inline)) bool plan_step(Explorer *x, PlanRun *run, const TcStoredRule *r) {
    bool given_up = x->delta_run.active && x->delta_run.fallback;
    if (run->back) {
        uint32_t top = run->open - 1;
        if (x->choice[top].taken) {
            x->choice[top].taken = false;
            Mark before = x->choice[top].before;
            undo(&x->solver, before);
            postpone_match(x);
        }
        if (given_up) {   /* no choice is made any more */
            run->open = top;
            plan_return(run);
            return true;
        }
        if (x->choice[top].by_view) return offer_view(x, run, r);
        if (!offer_atom(x, run, r)) return false;
        if (run->back || !run->live) return true;
    }
    if (given_up) { plan_return(run); return true; }
    if (run->at < plan_ops(&x->program, run->plan)) {
        uint32_t op = plan_op(&x->program, run->plan, run->at, 0);
        if (op == PLAN_UNIFY) return plan_unify(x, run, r);
        if (op == PLAN_PROBE) return open_probe(x, run, r);
        if (op == PLAN_CHECK || op == PLAN_ABSENT) {
            uint32_t check = plan_op(&x->program, run->plan, run->at++, 1);
            if (!x->plan_checked || !values_fixed(x) || check_holds(x, r, check, 0)) return true;
            plan_return(run);
            return !x->solver.failed && !x->terms->failed;
        }
    }
    bool ok = x->delta ? delta_decide(x, run->rule) : decide_selection(x, run->rule);
    plan_return(run);
    return ok && !x->solver.failed;
}

/* Goes on with a running plan: to its end, or by one step when each step
 * ends a visit. */
static bool plan_go(Explorer *x, PlanRun *run, const TcStoredRule *r) {
    do {
        if (!plan_step(x, run, r)) return false;
    } while (run->live && !x->single_probe);
    return true;
}

/* Whether a plan's steps decide rule r's checks: the values each reads are
 * fixed at its step when the store matched holds fixed terms and the rule
 * tells nothing (tcalc_plan.c), and a match only the joint information of a
 * bag admits is a member though its own checks fail, so bag, synchronous and
 * maximal ask them at the end. */
static bool plan_checks(const Explorer *x, const TcStoredRule *r) {
    if (!x->ground || x->has_store || r->tells || loose_members(x->how.step)) return false;
    /* A binding feeds later clauses. Keep their source order. */
    for (uint32_t i = 0; i < r->check_count; ++i)
        if (tc_check_binds(explorer_check(x, r, i).kind)) return false;
    return true;
}

/* Begins rule `rule`'s plan entering by pattern `entry` (UINT32_MAX: its plan
 * of no entry), over the one store's window (delta_lo, size) when the run is
 * by delta. Each pattern opens at most two choices, its atom and a view. */
static bool plan_begin(Explorer *x, PlanRun *run, uint32_t rule, uint32_t entry, uint32_t delta_lo,
                       uint32_t size, TcTerm seed) {
    TcStoredRule r = rule_at(&x->program, rule);
    uint32_t total = r.takes + r.reads;
    size_t choices = (size_t)total * (r.selects ? 2 : 1);
    if (choices > x->choice_cap) {
        if (choices > SIZE_MAX / sizeof *x->choice) return false;
        PlanChoice *more = realloc(x->choice, choices * sizeof *more);
        if (!more) return false;
        x->choice = more;
        x->choice_cap = choices;
    }
    *run = (PlanRun){.rule = rule, .plan = plan_of(&x->program, rule, entry == UINT32_MAX ? total : entry),
                     .entry = entry, .delta_lo = delta_lo, .size = size, .seed = seed, .live = true};
    if (total) x->tried++;
    x->plan_checked = plan_checks(x, &r);
    return true;
}

/* Runs such a plan to its end. */
static bool plan_run(Explorer *x, uint32_t rule, uint32_t entry, uint32_t delta_lo,
                     uint32_t size, TcTerm seed) {
    PlanRun run = {0};
    if (!plan_begin(x, &run, rule, entry, delta_lo, size, seed)) return false;
    TcStoredRule r = rule_at(&x->program, rule);
    bool ok = true;
    while (ok && run.live) ok = plan_go(x, &run, &r);
    x->plan_checked = false;
    return ok;
}

/* The order of two members: by rule, then each pattern's atom in the
 * structural order of terms (term_order: never by term id, so that the steps
 * of a state come in one order whatever order its terms were made in, by
 * whichever store holds them), copies of one atom by their copy; -1, 0 or 1. */
static int member_order(const Explorer *x, TcMember a, TcMember b) {
    if (a.rule != b.rule) return a.rule < b.rule ? -1 : 1;
    TcStoredRule r = rule_at(&x->program, a.rule);
    for (uint32_t k = 0; k < r.takes + r.reads; k++) {
        Occurrence oa = selection_at(x, a.start + k), ob = selection_at(x, b.start + k);
        if (oa == ob) continue;
        TcTerm ra = occurrence_atom(oa), rb = occurrence_atom(ob);
        int c = ra != rb ? term_order(x->terms, ra, rb) : (oa >> 32) < (ob >> 32) ? -1 : 1;
        if (c) return c;
    }
    return 0;
}

/* The members in the order of their selections (member_order), so that a
 * state's matches, and so its steps, come in one order whatever order its
 * rules' plans meet them in.  False when memory ran out. */
static bool members_sort(Explorer *x) {
    size_t n = x->members;
    if (n < 2) return true;
    TcMember *sorted = malloc(n * sizeof *sorted), *tmp = malloc(n * sizeof *tmp);
    TcSpelling *sp_sorted = malloc(n * sizeof *sp_sorted), *sp_tmp = malloc(n * sizeof *sp_tmp);
    if (!sorted || !tmp || !sp_sorted || !sp_tmp) {
        free(sorted); free(tmp); free(sp_sorted); free(sp_tmp);
        return false;
    }
    bool has_sp = x->member_spelling && x->member_spellings == n;
    for (size_t i = 0; i < n; i++) {
        sorted[i] = member_at(x, i);
        sp_sorted[i] = has_sp ? x->member_spelling[i] : 0;
    }
    for (size_t width = 1; width < n; width *= 2) {   /* merge sort, stable */
        for (size_t lo = 0; lo < n; lo += 2 * width) {
            size_t mid = lo + width < n ? lo + width : n;
            size_t hi = lo + 2 * width < n ? lo + 2 * width : n;
            size_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) {
                if (member_order(x, sorted[i], sorted[j]) <= 0) {
                    tmp[k] = sorted[i]; sp_tmp[k] = sp_sorted[i]; i++; k++;
                } else {
                    tmp[k] = sorted[j]; sp_tmp[k] = sp_sorted[j]; j++; k++;
                }
            }
            while (i < mid) { tmp[k] = sorted[i]; sp_tmp[k] = sp_sorted[i]; i++; k++; }
            while (j < hi) { tmp[k] = sorted[j]; sp_tmp[k] = sp_sorted[j]; j++; k++; }
        }
        memcpy(sorted, tmp, n * sizeof *sorted);
        memcpy(sp_sorted, sp_tmp, n * sizeof *sp_sorted);
    }
    for (size_t i = 0; i < n; i++) {
        x->member[i] = sorted[i];
        if (has_sp) x->member_spelling[i] = sp_sorted[i];
    }
    free(sorted); free(tmp); free(sp_sorted); free(sp_tmp);
    return true;
}

/* ---- Flat firings decided by another procedure (backend x86-flat) --------
 * The adapter that lets the flat_fire decider decide a flat rule's firings is
 * tcalc_flat.c, which follows this file in the unit: flat_start packs each
 * rule's plan when an exploration starts (false when memory ran out or the
 * decider cannot take the program), and flat_collect stands in for the
 * matching below. */
static bool flat_start(Explorer *x);
static bool flat_collect(Explorer *x);
static void resident_prepare(TcProgram *p);
static bool resident_collect(Explorer *x,uint32_t rule,const FlatPlan *plan);

static bool delta_sort(uint32_t *a, size_t n);

/* When most previously seen receivers have left, the state is the smaller
 * index. A self probe needs an exact, closed occurrence even in a state
 * with loose atoms. Collect one rule number per distinct code and let the
 * usual probe handle copies. Restore installation order before matching. */
static bool live_actors(Explorer *x, size_t *count) {
    TrieCursor cursor;
    trie_seek(&x->trie, &cursor, x->view.atoms, 0, UINT64_MAX);
    uint64_t key = 0;
    uint32_t copies = 0;
    while (trie_next(&x->trie, &cursor, &key, &copies)) {
        if (!(TcTerm)key) continue;  /* per-relation total */
        uint32_t rule = tc_reflection_rule(&x->reflection, (TcTerm)key);
        if (rule != UINT32_MAX &&
            !tc_push_u32(realloc, &x->actors, count, &x->actor_cap, rule))
            return false;
    }
    return *count < 2 || delta_sort(x->actors, *count);
}

/* A path is a word of ports, the first port in the low digit.
 * Arguments are numbered from one. Digit 15 is a lambda body. */
static uint32_t projected_head(const TcTerms *terms, const ProgramView *program, TcTerm term, uint32_t path) {
    while (path) {
        uint32_t port = path & 15;
        if (port == 15) {
            if (tc_binder_tag(terms, term) != TC_BINDER_LAMBDA) return 0;
            port = 1;
        } else if (!tc_rigid_head(terms, program, term)) return 0;
        if (port >= tc_length(terms, term)) return 0;
        term = tc_item(terms, term, port);
        path >>= 4;
    }
    TcTerm tag = tc_rigid_head(terms, program, term);
    uint32_t arity = tc_length(terms, term);
    if (!tag) {
        /* A suffix can change the width of a clause sequence but
         * preserves its enclosing constructor. Only this head can
         * discriminate here. Do not project through the sequence. */
        if (!arity || tc_binder_tag(terms, term) != TC_SYNTAX) return 0;
        tag = tc_item(terms, term, 0);
        if (!tc_clause_sequence(terms, tag) || tag == terms->quote_head ||
            tag == terms->drop_head || tag == program->cancellation.outer) return 0;
        arity = 0;
    }
    uint32_t key = tag * UINT32_C(1048997) + arity;
    return 1 + (uint32_t)(hash_atom(key) & (TC_HEAD_BUCKETS - 1));
}

static void remember_path(HeadPaths *p, const TcTerms *terms, const ProgramView *program, TcTerm term, uint32_t path, unsigned depth) {
    if (p->paths == TC_HEAD_PATHS) return;
    if (tc_binder_tag(terms, term) == TC_BINDER_LAMBDA) {
        if (depth < 8 && tc_length(terms, term) == 2)
            remember_path(p, terms, program, tc_item(terms, term, 1), path | (15u << (4 * depth)), depth + 1);
        return;
    }
    if (!tc_rigid_head(terms, program, term)) return;
    uint32_t j = 0;
    while (j < p->paths && p->path[j] != path) j++;
    if (j == p->paths) p->path[p->paths++] = path;
    if (depth == 8) return;
    uint32_t n = tc_length(terms, term);
    for (uint32_t i = 1; i < n && i < 15; ++i)
        remember_path(p, terms, program, tc_item(terms, term, i), path | (i << (4 * depth)), depth + 1);
}

static TcTerm dispatch_pattern(const ProgramView *program, uint32_t rule) {
    TcStoredRule r = rule_at(program, rule);
    return r.selects || r.contextual || !r.takes ? 0 : pattern_at(program, &r, 0);
}

static bool index_heads(HeadPaths *p, const TcTerms *terms, const ProgramView *program, size_t size) {
    if (p->prepared) return p->size != 0 && p->size == size;
    p->prepared = true;
    if (size < 48 || size > 65536) return false;
    for (uint32_t i = 0; i < size && p->paths < TC_HEAD_PATHS; ++i) {
        TcTerm pattern = dispatch_pattern(program, i);
        if (pattern) remember_path(p, terms, program, pattern, 0, 0);
    }
    if (!p->paths) return false;
    p->words = (uint32_t)(size + 63) / 64;
    p->length = (2 + (TC_HEAD_BUCKETS + 1) * (size_t)p->paths) * p->words;
    free(p->bits);
    p->bits = calloc(p->length, sizeof *p->bits);
    if (!p->bits) { p->length = 0; return false; }
    p->size = (uint32_t)size;
    for (uint32_t i = 0; i < p->size; ++i) {
        TcTerm pattern = dispatch_pattern(program, i);
        if (!pattern) continue;
        uint64_t bit = UINT64_C(1) << (i & 63);
        for (uint32_t j = 0; j < p->paths; ++j) {
            uint32_t tag = projected_head(terms, program, pattern, p->path[j]);
            if (tag) {
                size_t start = (2 + (TC_HEAD_BUCKETS + 1) * j) * p->words + (i >> 6);
                p->bits[start] |= bit;
                p->bits[start + tag * p->words] |= bit;
            }
        }
    }
    return true;
}

/* Row zero accumulates the union over subjects. Row one is the
 * intersection of the compatible buckets for a single subject. */
static void admit_heads(Explorer *x, TcTerm subject) {
    HeadPaths *p = &x->heads;
    memset(p->bits + p->words, 255, p->words * sizeof *p->bits);
    for (uint32_t j = 0; j < p->paths; ++j) {
        uint32_t tag = projected_head(x->terms, &x->program, subject, p->path[j]);
        if (!tag) continue;
        size_t start = (2 + (TC_HEAD_BUCKETS + 1) * j) * p->words;
        size_t keep = start + tag * p->words;
        for (uint32_t k = 0; k < p->words; ++k) {
            uint64_t reject = x->mask_words
                ? x->rule_masks[start+k] & ~x->rule_masks[keep+k]
                : p->bits[start+k] & ~p->bits[keep+k];
            p->bits[p->words+k] &= ~reject;
        }
    }
    for (uint32_t k = 0; k < p->words; ++k) p->bits[k] |= p->bits[p->words+k];
}

static bool sparse_subjects(Explorer *x) {
    if (x->how.step != TC_STEP_ONE || x->scheduling || x->view.size > 4 || !x->view.size ||
        x->has_store || x->program.collections || x->terms->norm_count || x->terms->digits ||
        x->how.shortcuts != TC_SHORTCUTS_TAKEN) return false;
    size_t size = x->reflection.copied ? x->reflection.fixed : x->program.rules;
    if (!index_heads(&x->heads, x->terms, &x->program, size)) return false;
    memset(x->heads.bits, 0, x->heads.words * sizeof *x->heads.bits);
    for (uint32_t i = 0; i < x->view.looses; ++i) admit_heads(x, x->view.loose[i]);
    if (x->view.atoms) {
        TrieCursor cursor;
        trie_seek(&x->trie, &cursor, x->view.atoms, 0, UINT64_MAX);
        uint64_t key = 0;
        uint32_t copies = 0;
        while (trie_next(&x->trie, &cursor, &key, &copies))
            if ((TcTerm)key) admit_heads(x, (TcTerm)key);  /* skip per-relation totals */
    }
    return true;
}

static uint32_t next_match_index(const HeadPaths *p, uint32_t i) {
    if (i >= p->size) return i;
    uint32_t w = i >> 6;
    uint64_t bits = p->bits[w] & (UINT64_MAX << (i & 63));
    while (!bits) {
        if (++w >= p->words) return p->size;
        bits = p->bits[w];
    }
    uint32_t row = w * 64;
    while ((bits & 1) == 0) { bits >>= 1; row++; }
    return row < p->size ? row : p->size;
}

/* A failed full probe stays valid until a firing changes a carrier
 * it reads. Only a fixed closed path can reuse that negative answer.
 * The ordinary positive agenda owns its own deltas. */
static uint32_t reconsider_span(const Explorer *x) {
    if (!x->terms->reconsider || x->terms->reconsider_rules != x->program.rules ||
        x->scheduling || !closed_path_probes(x))
        return 0;
    return tc_reconsider_span(x->terms->reconsider_rules);
}

/* All rules with any match are still candidates. Wake the readers
 * of the firing that led to the selected successor as well. If it has
 * no ordinary representative, recheck every rule. */
static void reconsider_after(Explorer *x, uint32_t next) {
    if (reconsider_span(x)) {
        for (size_t i = 0; i < x->members; ++i) {
            TcMember firing = member_at(x, i);
            if (firing.successor == next && firing.rule < x->terms->reconsider_rules) {
                x->reconsider |= x->terms->reconsider[firing.rule];
                return;
            }
        }
    }
    x->reconsider = UINT64_MAX;
}

/* Goes on with the matches of the state. The next transform that can have
 * one is begun, or the plan of the current one is continued: to its end, or
 * by one step when each step ends a visit. */
static bool member_visit(Explorer *x, MemberScan *s) {
    if (s->filtered && !s->plan.live && s->at < s->prefix) {
        s->at = next_match_index(&x->heads, (uint32_t)s->at);
        if (s->at >= s->end) return true;
    }
    uint32_t rule = s->at < s->prefix ? (uint32_t)s->at : x->actors[s->at - s->prefix];
    uint64_t block = s->span ? UINT64_C(1) << (rule / s->span) : 0;
    if (!s->plan.live && s->span && !(x->reconsider & block)) {
        /* The head filter can enter a block partway through. */
        uint32_t left = x->terms->reconsider_rules - rule;
        uint32_t skip = s->span - rule % s->span;
        if (skip > left) skip = left;
        x->terms->skipped_probes = skip > UINT64_MAX - x->terms->skipped_probes
            ? UINT64_MAX : x->terms->skipped_probes + skip;
        s->at += skip;
        return true;
    }
    TcStoredRule r = rule_at(&x->program, rule);
    if (!s->plan.live) {
        if (r.same != rule || r.contextual) { ++s->at; return true; }
        s->before = x->members;
        if (r.selects && !reserve(&x->pick_view, &x->pick_view_cap, 2 * ((size_t)r.takes + r.reads))) return false;
        /* the state's unknowns are 0 .. x->view.unknowns - 1 */
        if (!ensure_pick(x, (size_t)r.takes + r.reads + 1) ||
            !reserve_unknowns(&x->solver, x->view.unknowns) || !frame(x, 0, &r)) return false;
        /* A resident batch decides how far it goes in one call. Where each
         * step ends a visit, the ordinary plan is run instead. */
        if (!x->single_probe && !x->scheduling && !x->dynamic && x->how.step == TC_STEP_ONE &&
            x->how.shortcuts != TC_SHORTCUTS_NONE && x->ground && rule < x->program.prepared_count &&
            x->program.prepared[rule].guards != UINT32_MAX && cetta_kernel_batch) {
            if (!resident_collect(x, rule, &x->program.prepared[rule])) return false;
        } else if (!plan_begin(x, &s->plan, rule, UINT32_MAX, 0, 0, 0)) return false;
        else if (x->single_probe) return true;
    }
    if (s->plan.live && !plan_go(x, &s->plan, &r)) return false;
    if (s->plan.live) return true;
    x->plan_checked = false;
    postpone_match(x);
    if (s->before != x->members) s->keep |= block;
    ++s->at;
    return true;
}

/* The matches at the state (atoms) the discipline can use, each once. When
 * each step ends a visit, x->scan stays active until all of them are met. */
static bool collect_members(Explorer *x) {
    MemberScan scan = x->scan;
    if (!scan.active) {
        forget_members(x);
        if (x->how.backend == TC_BACKEND_X86_FLAT) return flat_collect(x) && members_sort(x);
        x->ground = x->view.looses == 0;
        size_t prefix = x->program.rules, live = 0;
        if (x->program.plan_rules && !x->reflection.needs_scan &&
            x->how.shortcuts != TC_SHORTCUTS_NONE &&
            x->view.size < prefix - x->reflection.fixed) {
            prefix = x->reflection.fixed;
            if (!live_actors(x, &live)) return false;
        }
        uint32_t span = x->terms->reconsider && !live ? reconsider_span(x) : 0;
        scan = (MemberScan){.active = true, .prefix = prefix, .end = prefix + live, .span = span,
                            .filtered = sparse_subjects(x)};
    }
    while (scan.at < scan.end) {
        if (!member_visit(x, &scan)) {
            x->scan.active = false;
            return false;
        }
        if (x->single_probe && scan.at < scan.end) {
            x->scan = scan;
            return true;
        }
    }
    x->scan.active = false;
    x->reconsider = scan.span ? scan.keep : UINT64_MAX;
    return x->scheduling || members_sort(x);
}

/* ======================================================================
 * 6. Disciplines: which bags of matches are steps
 *
 * A bag commits several matches at once, at one state.  Its members are fitted
 * together: their taken occurrences are distinct, their openings are jointly
 * fresh (each member has its own frame of locals), and the knowledge with
 * every member's matching and tells is solvable as one.  Absences, counts and
 * predicate queries always read the entry state.  Bags are never empty.  The
 * disciplines:
 *
 *   one          bags of one member                      (JointFirings/Singletons)
 *   bag          the joint selection enabled as one commit (no member reads or
 *                takes an occurrence another takes), the checks at every
 *                solution of the joint information       (Bags: Bag.Admits)
 *   synchronous  each member enabled on its own, so one may read an occurrence
 *                another takes; the checks as for bag    (Bags: Bag.AdmitsSnapshot)
 *   round        a bag whose members, fired one at a time, reach its
 *                result in every order
 *   every        all the matches of the region at once, jointly enabled, each
 *                admitted at its own information         (Every: Bag.AdmitsEvery)
 *   maximal      a bag that no admitted bag strictly contains
 *                                                         (Maximal: Bag.AdmitsMaximal)
 *   unique       every with one member: the one match of the region; a state
 *                with more has no step and is reported   (Unique: Bag.AdmitsUnique)
 *
 * The members of bag, synchronous and maximal steps need not be admitted on
 * their own: one member's tells may be what another's check asks.  Members are
 * distinct matches: a rule that only reads could otherwise join one bag any
 * number of times.
 * ====================================================================== */

/* A bag of members; the occurrences they take and read are the explorer's
 * (x->taken, x->read), since one bag is fitted at a time. */
typedef struct {
    uint32_t *member; size_t len, cap;   /* member indices, in order of addition */
    uint32_t *base;   size_t blen, bcap; /* each member's frame base             */
    uint32_t next_base;
    bool snapshot;   /* each member enabled on its own (synchronous), not the
                        joint selection as one commit                         */
    bool tells;      /* a member's tells are solved as it joins; otherwise the
                        bag's checks are asked first (before-tells)            */
} Bag;

/* One proposed order of a bag's members, with their frame bases. */
typedef struct {
    uint32_t *member; size_t len, cap;
    uint32_t *base; size_t blen, bcap;
    uint32_t next_base;
} RunOrder;

static const Occurrence *member_pick(const Explorer *x, const TcMember *e) {
    return x->selection ? x->selection + e->start : no_occurrences;
}

static inline uint32_t bag_member(const Bag *b, size_t k) { return b->member[k]; }
static inline uint32_t bag_base(const Bag *b, size_t k) { return b->base[k]; }

static bool bag_push(Bag *b, uint32_t m, uint32_t base) {
    return tc_push_u32(realloc, &b->member, &b->len, &b->cap, m) &&
           tc_push_u32(realloc, &b->base, &b->blen, &b->bcap, base);
}

/* Reopen the ordinary selected occurrences for a joint step. */
static bool fit_member(Explorer *x, TcMember member, uint32_t base) {
    TcStoredRule r = rule_at(&x->program, member.rule);
    for (uint32_t i = 0; i < r.takes + r.reads; ++i)
        if (!unify(x, pattern_at(&x->program, &r, i), base,
                   r.selects ? x->selection_view[2 * ((size_t)member.start + i)] :
                               occurrence_atom(selection_at(x, member.start + i)), 0)) return false;
    return true;
}

static bool selection_available(const Explorer *x, TcMember e, TcStoredRule r, bool snapshot) {
    for (uint32_t i = 0; i < r.takes; i++) {
        Occurrence o = selection_at(x, e.start + i);
        if (occurrences_count(&x->taken, o) || (!snapshot && occurrences_count(&x->read, o))) return false;
    }
    if (!snapshot)
        for (uint32_t i = r.takes; i < r.takes + r.reads; i++)
            if (occurrences_count(&x->taken, selection_at(x, e.start + i))) return false;
    return true;
}

static bool selection_record(Explorer *x, TcMember e, TcStoredRule r) {
    bool ok = true;
    for (uint32_t i = 0; ok && i < r.takes; i++) ok = occurrences_add(&x->taken, selection_at(x, e.start + i), 1);
    for (uint32_t i = r.takes; ok && i < r.takes + r.reads; i++)
        ok = occurrences_add(&x->read, selection_at(x, e.start + i), 1);
    return ok;
}

/* Fits member m into the bag: its occurrences (enabled as the discipline reads
 * it), its matching and, when the bag says so, its tells, solved with the
 * members already in. */
static bool bag_add(Explorer *x, Bag *b, uint32_t m) {
    TcMember e = member_at(x, m);
    TcStoredRule r = rule_at(&x->program, e.rule);
    if (!selection_available(x, e, r, b->snapshot)) return false;
    uint32_t base = b->next_base;
    if (!frame(x, base, &r)) return false;   /* memory ran out: the solver says so */
    if (!fit_member(x, e, base)) return false;
    if (b->tells && !tells_hold(x, &r, base, e.tell_view)) return false;
    /* Every has already decided the predicates for each member. Rebuild
     * the returned bindings in its new frame before making the products. */
    if (x->how.step == TC_STEP_EVERY)
        for (uint32_t i = 0; i < r.check_count; ++i)
            if (tc_check_binds(explorer_check(x, &r, i).kind) && !check_holds(x, &r, i, base)) return false;
    bool ok = selection_record(x, e, r);
    if (!ok || !bag_push(b, m, base)) {
        x->solver.failed = true;
        return false;
    }
    b->next_base = base + r.locals;
    return true;
}

static void bag_remove_last(Explorer *x, Bag *b) {
    uint32_t m = b->member[--b->len];
    b->next_base = b->base[--b->blen];
    const TcMember *e = &x->member[m];
    const TcStoredRule *r = &x->program.rule[e->rule];
    const Occurrence *pick = member_pick(x, e);
    for (uint32_t i = 0; i < r->takes; i++) (void)occurrences_add(&x->taken, pick[i], UINT32_MAX);
    for (uint32_t i = r->takes; i < r->takes + r->reads; i++) (void)occurrences_add(&x->read, pick[i], UINT32_MAX);
}

/* The checks of every member at every solution of the joint information. */
static bool bag_checks_hold(Explorer *x, const Bag *b) {
    for (size_t k = 0; k < b->len; k++) {
        TcStoredRule r = rule_at(&x->program, member_at(x, bag_member(b, k)).rule);
        if (!checks_hold(x, &r, bag_base(b, k))) return false;
    }
    return true;
}

/* The tells of every member, solved with the rest (for a bag that did not
 * solve them as its members joined). */
static bool bag_tells_hold(Explorer *x, const Bag *b) {
    for (size_t k = 0; k < b->len; k++) {
        TcMember member = member_at(x, bag_member(b, k));
        TcStoredRule r = rule_at(&x->program, member.rule);
        if (!tells_hold(x, &r, bag_base(b, k), member.tell_view)) return false;
    }
    return true;
}

static bool bag_products_fit(Explorer *x, const Bag *b) {
    for (size_t k = 0; k < b->len; ++k) {
        TcStoredRule r = rule_at(&x->program, member_at(x, bag_member(b, k)).rule);
        if (!products_fit(x, &r, bag_base(b, k))) return false;
    }
    return true;
}

/* The occurrences the members of the n members `member` take, in x->gone.
 * False when memory ran out. */
static bool members_taken(Explorer *x, const uint32_t *member, size_t n) {
    x->gones = 0;
    for (size_t k = 0; k < n; k++) {
        const TcMember *e = &x->member[member[k]];
        const Occurrence *pick = member_pick(x, e);
        for (uint32_t i = 0; i < x->program.rule[e->rule].takes; i++)
            if (!tc_push_u64(realloc, &x->gone, &x->gones, &x->gone_cap, pick[i])) return false;
    }
    return true;
}

/* The state the bag reaches: the entry atoms it leaves, with the atoms it made.
 * UINT32_MAX when memory ran out. */
static uint32_t bag_result(Explorer *x, const Bag *b) {
    x->next_len = 0;
    for (size_t k = 0; k < b->len; k++) {
        TcMember m = member_at(x, bag_member(b, k));
        TcStoredRule r = rule_at(&x->program, m.rule);
        if (!append_made(x, m.rule, &r, bag_base(b, k), member_pick(x, &m), m.start)) return UINT32_MAX;
    }
    if (!members_taken(x, b->member, b->len)) return UINT32_MAX;
    return successor_state(x, x->gone, x->gones);
}

/* Copies a view (its map stays its holder's). */
static bool view_copy(View *to, const View *from) {
    if (!view_room(to, from->looses)) return false;
    for (size_t i = 0; i < from->looses; i++) {
        to->loose[i] = from->loose[i];
        to->shape[i] = from->shape[i];
        to->copy[i] = from->copy[i];
    }
    to->looses = from->looses;
    to->atoms = from->atoms;
    to->state = from->state;
    to->sum = from->sum;
    to->size = from->size;
    to->unknowns = from->unknowns;
    return true;
}

/* The atoms present partway through a round become the view: the entry view's
 * atoms (kept in x->present) without the occurrences gone (x->gone), with the
 * atoms made so far (x->next), all resolved, its atoms with unknowns in the
 * order of head, length and term.  The view holds its map; false when memory
 * ran out. */
static bool present_view(Explorer *x) {
    View *v = &x->view;
    uint32_t atoms = x->present.atoms;
    v->atoms = 0;
    v->state = VIEW_BARE;
    v->looses = 0;
    trie_retain(&x->trie, atoms);
    bool ok = true;
    for (size_t i = 0; ok && i < x->gones; i++) {
        TcTerm atom = occurrence_atom(x->gone[i]);
        if (term_node(x->terms, atom).ground)
            ok = map_change(&x->trie, &atoms, run_of_atom(&x->places, x->terms, atom, true), atom, UINT32_MAX, UINT32_MAX);
    }
    size_t entry = x->present.looses;
    for (size_t i = 0; ok && i < entry + x->next_len; i++) {
        TcTerm atom = i < entry ? loose_at(&x->present, i) : x->next[i - entry];
        if (i < entry && occurrence_gone(x->gone, x->gones, occurrence(atom, loose_copy(&x->present, (uint32_t)i))))
            continue;
        atom = valued_atom(x, atom);
        if (!atom) { ok = false; break; }
        if (term_node(x->terms, atom).ground) {
            uint32_t run = run_of_atom(&x->places, x->terms, atom, true);
            ok = run != UINT32_MAX && map_change(&x->trie, &atoms, run, atom, 1, 1);
            continue;
        }
        ok = view_room(v, v->looses + 1);
        if (ok) { v->loose[v->looses] = atom; v->shape[v->looses] = atom; v->looses++; }
    }
    v->atoms = atoms;
    if (!ok) return false;
    for (size_t i = 1; i < v->looses; i++)   /* by head, length and term (no shapes: a check reads no order) */
        for (size_t j = i; j > 0 && ground_order(x->terms, v->loose[j], v->loose[j - 1]) < 0; j--) {
            TcTerm tmp = v->loose[j];
            v->loose[j] = v->loose[j - 1];
            v->loose[j - 1] = tmp;
            v->shape[j] = v->loose[j];
            v->shape[j - 1] = v->loose[j - 1];
        }
    count_copies(v);
    return true;
}

/* Fires the members of a bag one at a time in the given order, each admitted
 * on its own at the state the ones before it left; returns the state reached,
 * or UINT32_MAX - 1 when some member is not admitted, UINT32_MAX on memory. */
static uint32_t run_in_order(Explorer *x, const RunOrder *b, const uint32_t *order) {
    x->gones = 0;
    x->next_len = 0;
    /* Reserve for the same members as the original bag. Changing the
     * order of execution cannot change which name belongs to which slot. */
    if (x->reserves_names || x->dynamic)
        for (size_t j = 0; j < b->len; ++j) {
            TcStoredRule rule = rule_at(&x->program, member_at(x, b->member[j]).rule);
            for (uint32_t i = 0; i < rule.check_count; ++i) {
                TcCheck c = explorer_check(x, &rule, i);
                if (c.kind == TC_CHECK_ISSUE && !reserve_name(x, c.left, b->base[j])) return UINT32_MAX;
            }
        }
    for (size_t k = 0; k < b->len; k++) {
        TcMember e = member_at(x, b->member[order[k]]);
        TcStoredRule rule = rule_at(&x->program, e.rule);
        uint32_t base = b->base[order[k]];
        bool ok = true;
        for (uint32_t i = 0; ok && i < rule.takes + rule.reads; i++)
            ok = !occurrence_gone(x->gone, x->gones, selection_at(x, e.start + i));
        if (ok) ok = fit_member(x, e, base);
        const Occurrence *pick = member_pick(x, &e);
        if (ok) {   /* the checks read the atoms present now, the entry view kept aside */
            if (!view_copy(&x->present, &x->view)) return UINT32_MAX;
            bool built = present_view(x);
            ok = built && admitted(x, &rule, base, e.tell_view);
            uint32_t present = x->view.atoms;
            bool restored = view_copy(&x->view, &x->present);
            trie_release(&x->trie, present);
            if (!built || !restored) return UINT32_MAX;
        }
        if (!ok) return x->solver.failed ? UINT32_MAX : UINT32_MAX - 1;
        for (uint32_t i = 0; i < rule.takes; i++)
            if (!tc_push_u64(realloc, &x->gone, &x->gones, &x->gone_cap, pick[i])) return UINT32_MAX;
        for (uint32_t i = 0; i < rule.makes; i++) {
            TcTerm closed = close_term(x->terms, &x->solver, explorer_make(x, &rule, i), base);
            if (!append_product(x, e.rule, &rule, pick, i, closed, e.start)) return UINT32_MAX;
        }
    }
    return successor_state(x, x->gone, x->gones);
}

/* Whether every order of the bag's members runs to `target`. */
static int every_order_reaches(Explorer *x, const RunOrder *b, uint32_t target) {
    size_t n = b->len;
    uint32_t *order = malloc((n ? n : 1) * sizeof *order), *c = calloc(n ? n : 1, sizeof *c);
    if (!order || !c) { free(order); free(c); return -1; }
    for (size_t i = 0; i < n; i++) order[i] = (uint32_t)i;
    int verdict = 1;
    size_t i = 0;
    for (bool first = true;;) {   /* Heap's algorithm: every permutation once */
        if (first) first = false;
        else {
            while (i < n && c[i] >= i) c[i++] = 0;
            if (i >= n) break;
            uint32_t j = (i % 2) ? c[i] : 0, tmp = order[j];
            order[j] = order[i]; order[i] = tmp;
            c[i]++; i = 0;
        }
        if (!spend(x)) { verdict = -2; break; }
        Mark m = mark(&x->solver);
        uint32_t reached = run_in_order(x, b, order);
        undo(&x->solver, m);
        if (reached == UINT32_MAX) { verdict = -1; break; }
        if (reached != target) { verdict = 0; break; }
    }
    free(order); free(c);
    return verdict;
}

/* The successors of the state under the discipline, appended to `out`. */
typedef struct {
    uint32_t *state; size_t len, cap;
    TcSpelling *spelling; size_t sp_len, sp_cap;
    uint32_t *slot; size_t slots;   /* open-addressed hash: state + 1, 0 empty; lazy at len >= 16 */
    bool hashed;
    bool budget_out;
    size_t ambiguous;   /* unique: matches at a state with more than one */
} Successors;

static void successors_clear(Successors *o) {
    o->len = 0;
    o->sp_len = 0;
    if (o->hashed && o->slot && o->slots) memset(o->slot, 0, o->slots * sizeof *o->slot);
    o->hashed = false;
    o->budget_out = false;
    o->ambiguous = 0;
}

static void successors_free(Successors *o) {
    free(o->state);
    free(o->spelling);
    free(o->slot);
}

static bool successors_rehash(Successors *o, size_t want) {
    size_t cap = o->slots ? o->slots : 64;
    while (cap < want) {
        if (cap > SIZE_MAX / 2 / sizeof *o->slot) return false;
        cap *= 2;
    }
    uint32_t *slot = calloc(cap, sizeof *slot);
    if (!slot) return false;
    size_t mask = cap - 1;
    for (size_t i = 0; i < o->len; i++) {
        uint32_t st = o->state[i];
        size_t h = (size_t)hash_atom(st) & mask;
        while (slot[h]) h = (h + 1) & mask;
        slot[h] = st + 1u;
    }
    free(o->slot);
    o->slot = slot;
    o->slots = cap;
    o->hashed = true;
    return true;
}

static bool add_successor_spelled(Successors *o, uint32_t state, TcSpelling spelling) {
    if (o->hashed && o->slot && o->slots) {
        size_t mask = o->slots - 1;
        size_t h = (size_t)hash_atom(state) & mask;
        for (; o->slot[h]; h = (h + 1) & mask)
            if (o->slot[h] == state + 1u) return true;
        if (2 * (o->len + 1) > o->slots) {
            if (!successors_rehash(o, 2 * (o->len + 1))) return false;
            if (!o->slot || !o->slots) return false;
            mask = o->slots - 1;
            h = (size_t)hash_atom(state) & mask;
            while (o->slot[h]) h = (h + 1) & mask;
        }
        if (!tc_push_u32(realloc, &o->spelling, &o->sp_len, &o->sp_cap, spelling)) return false;
        if (!tc_push_u32(realloc, &o->state, &o->len, &o->cap, state)) { o->sp_len--; return false; }
        o->slot[h] = state + 1u;
        return true;
    }
    for (size_t i = 0; i < o->len; i++) if (o->state[i] == state) return true;
    if (!tc_push_u32(realloc, &o->spelling, &o->sp_len, &o->sp_cap, spelling)) return false;
    if (!tc_push_u32(realloc, &o->state, &o->len, &o->cap, state)) { o->sp_len--; return false; }
    if (o->len >= 16) {
        if (o->slot && o->slots >= 2 * o->len) {
            size_t mask = o->slots - 1;
            for (size_t i = 0; i < o->len; i++) {
                uint32_t st = o->state[i];
                size_t h = (size_t)hash_atom(st) & mask;
                while (o->slot[h]) h = (h + 1) & mask;
                o->slot[h] = st + 1u;
            }
            o->hashed = true;
        } else if (!successors_rehash(o, 2 * o->len)) return false;
    }
    return true;
}

/* Whether the rule is one the region names (a rule named twice, under two
 * names, is one rule). */
static inline uint32_t region_at(const TcInterpretation *how, uint32_t i) { return how->region[i]; }

static bool in_region(const Explorer *x, uint32_t rule) {
    if (!x->how.regions) return true;
    for (uint32_t i = 0; i < x->how.regions; i++)
        if (rule_at(&x->program, region_at(&x->how, i)).same == rule) return true;
    return false;
}

/* Enumerates the bags over members[from..] extending b, and handles each
 * admitted one according to the discipline.  Maximal and round decide after
 * the enumeration, so they keep the admitted bags they meet: as sorted member
 * lists, with each bag's result. */
typedef struct {
    Successors *out;
    uint32_t *bags; size_t bags_len, bags_cap;
    uint32_t *bag_start; size_t starts, starts_cap;
    uint32_t *bag_result; size_t results, results_cap;
    TcSpelling *bag_spelling; size_t spellings, spelling_cap;
} Enumeration;

/* A step of the discipline, to the enumeration's successors. */
static bool enumeration_step(Enumeration *en, uint32_t state, TcSpelling spelling) {
    return add_successor_spelled(en->out, state, spelling);
}

static bool keep_bag(Enumeration *en, const Bag *b, uint32_t result, TcSpelling spelling) {
    uint32_t *sorted = malloc(b->len * sizeof *sorted);
    if (!sorted) return false;
    memcpy(sorted, b->member, b->len * sizeof *sorted);
    for (size_t i = 1; i < b->len; i++)
        for (size_t j = i; j > 0 && sorted[j - 1] > sorted[j]; j--) {
            uint32_t t = sorted[j]; sorted[j] = sorted[j - 1]; sorted[j - 1] = t;
        }
    bool ok = tc_push_u32(realloc, &en->bag_start, &en->starts, &en->starts_cap,
                          (uint32_t)en->bags_len) &&
              tc_push_u32(realloc, &en->bag_result, &en->results, &en->results_cap, result) &&
              tc_push_u32(realloc, &en->bag_spelling, &en->spellings, &en->spelling_cap, spelling);
    for (size_t i = 0; ok && i < b->len; i++)
        ok = tc_push_u32(realloc, &en->bags, &en->bags_len, &en->bags_cap, sorted[i]);
    free(sorted);
    return ok;
}

/* Admission of a fitted bag: its checks at every solution of the joint
 * information, asked after the tells (already solved as the members joined) or
 * before them.  An admitted bag is a step, or kept for maximal and round. */
static bool handle_bag(Explorer *x, Bag *b, Enumeration *en) {
    TcStep step = x->how.step;
    Mark m = mark(&x->solver);
    bool admits = bag_checks_hold(x, b) && (b->tells || bag_tells_hold(x, b)) && bag_products_fit(x, b);
    x->last_spelling = 0;
    uint32_t result = admits ? bag_result(x, b) : 0;
    TcSpelling spelling = x->last_spelling;
    undo(&x->solver, m);
    if (!admits) return !x->solver.failed;
    if (result == UINT32_MAX) return false;
    if (step == TC_STEP_MAXIMAL || step == TC_STEP_ROUND) return keep_bag(en, b, result, spelling);
    return enumeration_step(en, result, spelling);
}

static bool enumerate_bags(Explorer *x, Bag *b, uint32_t from, Enumeration *en) {
    if (b->len > 0) {
        if (!spend(x)) { en->out->budget_out = true; return true; }
        if (!handle_bag(x, b, en)) return false;
    }
    for (uint32_t m = from; m < x->members && !en->out->budget_out; m++) {
        Mark mk = mark(&x->solver);
        if (bag_add(x, b, m)) {
            if (!enumerate_bags(x, b, m + 1, en)) return false;
            bag_remove_last(x, b);
        }
        undo(&x->solver, mk);
        if (x->solver.failed) return false;
    }
    return true;
}

/* The members of the kept bag k, sorted; *n their number. */
static const uint32_t *kept_bag(const Enumeration *en, size_t k, size_t *n) {
    size_t end = k + 1 < en->starts ? en->bag_start[k + 1] : en->bags_len;
    *n = end - en->bag_start[k];
    return en->bags + en->bag_start[k];
}

/* Whether the sorted member list a is contained in the sorted list b. */
static bool members_within(const uint32_t *a, size_t na, const uint32_t *b, size_t nb) {
    size_t j = 0;
    for (size_t i = 0; i < na; i++) {
        while (j < nb && b[j] < a[i]) j++;
        if (j == nb || b[j] != a[i]) return false;
    }
    return true;
}

/* every: the state the bag of all the region's matches reaches, each match's
 * checks met on its own (*result; UINT32_MAX - 1 when the region has no match
 * or its matches do not fit together).  False when memory ran out. */
static bool every_result(Explorer *x, Bag *b, uint32_t *result) {
    b->len = b->blen = 0;
    b->next_base = 0;
    occurrences_clear(&x->taken);
    occurrences_clear(&x->read);
    Mark m = mark(&x->solver);
    size_t in = 0, fitted = 0;
    for (uint32_t k = 0; k < x->members; k++)
        if (in_region(x, x->member[k].rule)) {
            in++;
            if (!bag_add(x, b, k)) break;
            fitted++;
        }
    *result = UINT32_MAX - 1;
    if (in > 0 && fitted == in) *result = bag_result(x, b);
    undo(&x->solver, m);
    return *result != UINT32_MAX && !x->solver.failed;
}

/* A fixed positive region can close its products while solving its
 * ports. A later selection need only compare the selected occurrences.
 * No sharing of local slots, scoped normalization or deferred condition
 * is authorized here. */
static bool closed_changes(const Explorer *x) {
    if (x->dynamic || x->reserves_names || x->collection_views || x->terms->norm_count ||
        x->how.store != TC_STORE_MULTISET || x->how.backend != TC_BACKEND_C ||
        x->how.shortcuts != TC_SHORTCUTS_TAKEN || x->how.view || x->how.conditions ||
        !x->program.binding_free || scoped_explorer(x) || x->program.contextual ||
        x->program.halts || x->how.regions || x->terms->digits ||
        x->how.presentations || x->program.rules > UINT32_MAX ||
        x->program.declarations || x->program.cancellation.outer || x->program.collections ||
        x->program.relations || !x->program.rules || native_kernel(x->terms)) return false;
    for (uint32_t j = 0; j < x->program.rules; ++j) {
        TcStoredRule r = rule_at(&x->program, j);
        if (r.contextual || r.argument_sorts || r.tells || r.check_count || r.assembles || r.selects || r.takes > INT32_MAX ||
            r.takes > UINT32_MAX - r.reads || r.makes > INT32_MAX) return false;
        /* A fresh variable in a product would make the next state open.
         * All product variables must come from the selected operands. */
        if (!tc_products_from_inputs(x->terms, &x->program, &r)) return false;
    }
    return true;
}

/* Every product of an admitted match in a closed positive region was
 * instantiated while its bindings were live. Reuse that span for any
 * selected subfamily, including matches of other copies of the same term.
 * The output buffer starts after the retained spans. */
static bool joint_result(Explorer *x, Successors *out, uint64_t chosen, bool all) {
    size_t before = x->next_len;
    x->gones = 0;
    for (size_t j = 0; j < x->members; ++j) {
        if (!all && !(chosen & (UINT64_C(1) << j))) continue;
        TcMember m = member_at(x, j);
        TcStoredRule r = rule_at(&x->program, m.rule);
        if (m.successor > before || r.makes > before - m.successor) return false;
        for (uint32_t i = 0; i < r.takes; ++i)
            if (!tc_push_u64(realloc, &x->gone, &x->gones, &x->gone_cap,
                             selection_at(x, m.start + i))) return false;
        for (uint32_t i = 0; i < r.makes; ++i) {
            TcTerm atom = x->next[m.successor + i];
            if (!next_push(x, atom)) return false;
        }
    }
    uint32_t child = successor_range(x, x->gone, x->gones, before, x->next_len);
    x->next_len = before;
    return child != UINT32_MAX && add_successor_spelled(out, child, 0);
}

/* This is on occurrences. Even if two terms are identical, distinct
 * copies can be taken simultaneously. Two reads of the same copy fit. */
static bool joint_conflict(const Explorer *x, uint32_t left, uint32_t right) {
    TcMember a = member_at(x, left), b = member_at(x, right);
    TcStoredRule r = rule_at(&x->program, a.rule), s = rule_at(&x->program, b.rule);
    for (uint32_t i = 0; i < r.takes + r.reads; ++i) {
        uint32_t count = i < r.takes ? s.takes + s.reads : s.takes;
        for (uint32_t j = 0; j < count; ++j)
            if (selection_at(x, a.start + i) == selection_at(x, b.start + j))
                return true;
    }
    return false;
}

/* The general enumerator charges every compatible nonempty subset.
 * Maximal publishes nothing on a cut. Charge the exact same amount
 * before emitting any maximal choice. See JointChoices.charge_split,
 * search_exact, conflict_test and final_store. */
static bool joint_maximal(Explorer *x, Successors *out) {
    if (!x->members) return true;
    CettaMamChoices plan = {0};
    uint64_t set = cetta_mam_choices_begin(&plan, (uint32_t)x->members);
    for (uint32_t i = 0; i < x->members; ++i)
        for (uint32_t j = 0; j < i; ++j)
            if (joint_conflict(x, i, j)) cetta_mam_choices_exclude(&plan, i, j);
    CettaMamChoiceCharge charge = cetta_mam_choices_charge(&plan, set, x->budget.limit - x->budget.spent);
    if (charge.cut) {
        x->budget.spent = x->budget.limit;
        out->budget_out = true;
        return true;
    }
    x->budget.spent += charge.cost;
    CettaMamChoiceSearch search = {0};
    cetta_mam_choices_start(&search, set);
    uint64_t choices = 0;
    while (cetta_mam_choices_next(&plan, &search, &choices))
        if (!joint_result(x, out, choices, false)) return false;
    return true;
}

/* For every, the whole group must fit. For maximal, an independent
 * subfamily of k matches witnesses at least 2^k - 1 units of work,
 * even when other matches conflict. This test needs no conflict matrix.
 * A negative answer to the bound leaves the general enumeration intact. */
static bool joint_scan(Explorer *x, Successors *out, bool *used) {
    bool all = x->how.step == TC_STEP_EVERY;
    *used = all;
    if (!x->members) return true;
    uint64_t lower = 0;
    occurrences_clear(&x->taken);
    occurrences_clear(&x->read);
    for (size_t j = 0; j < x->members; ++j) {
        TcMember m = member_at(x, j);
        TcStoredRule r = rule_at(&x->program, m.rule);
        if (!selection_available(x, m, r, false)) {
            if (all) return true;
            continue;
        }
        if (!selection_record(x, m, r)) return false;
        if (all) continue;
        uint64_t remaining = x->budget.limit - x->budget.spent;
        if (lower > (remaining - 1) / 2) {
            x->budget.spent = x->budget.limit;
            out->budget_out = true;
            *used = true;
            return true;
        }
        lower = 2 * lower + 1;
    }
    return !all || joint_result(x, out, 0, true);
}

static bool successors(Explorer *x, Successors *out) {
    successors_clear(out);
    TcStep step = x->how.step;
    if ((step == TC_STEP_MAXIMAL || step == TC_STEP_EVERY) && !x->has_store &&
        !x->view.looses && !view_spellings(x)) {
        if (!x->classified) {
            x->fixed_changes = closed_changes(x);
            x->classified = true;
        }
        x->joint = x->fixed_changes;
        if (x->joint) x->next_len = 0;
    }
    if (!collect_members(x)) return false;
    if (x->scan.active) return true;
    if (x->joint) {
        x->joint = false;
        if (step == TC_STEP_MAXIMAL) {
            if (x->solver.incomplete || x->budget.spent >= x->budget.limit) {
                out->budget_out = x->members != 0;
                return true;
            }
            if (x->members <= 64) return joint_maximal(x, out);
        }
        bool used = false;
        if (!joint_scan(x, out, &used)) return false;
        if (used) return true;
    }
    if (step == TC_STEP_ONE) {
        for (size_t m = 0; m < x->members; m++) {
            TcSpelling sp = x->member_spelling && m < x->member_spellings ? x->member_spelling[m] : 0;
            if (!add_successor_spelled(out, x->member[m].successor, sp)) return false;
        }
        return true;
    }
    if (step == TC_STEP_UNIQUE) {   /* every over the region, with one member */
        size_t in = 0, which = 0;
        for (size_t m = 0; m < x->members; m++)
            if (in_region(x, x->member[m].rule)) { in++; which = m; }
        if (in > 1) out->ambiguous = in;
        /* with a match undecided, one match may not be the only one */
        TcSpelling sp = in == 1 && x->member_spelling && which < x->member_spellings
                      ? x->member_spelling[which] : 0;
        return in != 1 || x->solver.incomplete || add_successor_spelled(out, x->member[which].successor, sp);
    }
    Bag b = {
        .snapshot = step == TC_STEP_SYNCHRONOUS,
        /* every asks each member's checks on its own, so its bag solves tells
         * as members join; the others ask the bag's checks in the ask's order */
        .tells = step == TC_STEP_EVERY || x->how.ask == TC_ASK_AFTER_TELLS,
    };
    size_t bag_cap = x->members ? x->members : 1;
    b.member = malloc(bag_cap * sizeof *b.member);
    b.base = malloc(bag_cap * sizeof *b.base);
    b.cap = b.bcap = bag_cap;
    if (!b.member || !b.base) { free(b.member); free(b.base); return false; }
    occurrences_clear(&x->taken);
    occurrences_clear(&x->read);
    bool ok = true;
    if (ok && step == TC_STEP_EVERY) {
        uint32_t result = UINT32_MAX - 1;
        x->last_spelling = 0;
        ok = every_result(x, &b, &result);
        if (ok && result != UINT32_MAX - 1) ok = add_successor_spelled(out, result, x->last_spelling);
    } else if (ok) {
        uint32_t *bags = malloc(8 * sizeof *bags);
        uint32_t *starts = malloc(8 * sizeof *starts);
        uint32_t *results = malloc(8 * sizeof *results);
        TcSpelling *spellings = malloc(8 * sizeof *spellings);
        if (!bags || !starts || !results || !spellings) {
            free(bags); free(starts); free(results); free(spellings);
            ok = false;
        } else {
        Enumeration en = {.out = out, .bags = bags, .bags_cap = 8,
                          .bag_start = starts, .starts_cap = 8,
                          .bag_result = results, .results_cap = 8,
                          .bag_spelling = spellings, .spelling_cap = 8};
        ok = enumerate_bags(x, &b, 0, &en);
        if (ok && step == TC_STEP_ROUND && !en.out->budget_out) {
            /* a bag is a round when every order of its members, each fired
             * on its own, reaches its result; the orders start from the entry
             * state, with fresh frames for the members */
            for (size_t k = 0; ok && k < en.starts && !en.out->budget_out; k++) {
                size_t start = en.bag_start[k];
                size_t end = k + 1 < en.starts ? en.bag_start[k + 1] : en.bags_len;
                size_t order_cap = end > start ? end - start : 1;
                uint32_t *order_member = malloc(order_cap * sizeof *order_member);
                uint32_t *order_base = malloc(order_cap * sizeof *order_base);
                if (!order_member || !order_base) {
                    free(order_member); free(order_base); ok = false; break;
                }
                RunOrder order = {.member = order_member, .cap = order_cap,
                    .base = order_base, .bcap = order_cap};
                for (size_t i = start; ok && i < end; i++) {
                    const TcStoredRule *r = &x->program.rule[x->member[en.bags[i]].rule];
                    uint32_t base = order.next_base;
                    ok = frame(x, base, r) &&
                         tc_push_u32(realloc, &order.member, &order.len, &order.cap, en.bags[i]) &&
                         tc_push_u32(realloc, &order.base, &order.blen, &order.bcap, base);
                    order.next_base = base + r->locals;
                }
                if (ok) {
                    int v = every_order_reaches(x, &order, en.bag_result[k]);
                    if (v == -1) ok = false;
                    else if (v == -2) en.out->budget_out = true;
                    else if (v == 1) ok = add_successor_spelled(en.out, en.bag_result[k], en.bag_spelling[k]);
                }
                free(order.member); free(order.base);
            }
        }
        if (ok && step == TC_STEP_MAXIMAL && !en.out->budget_out) {
            /* an admitted bag is maximal when no admitted bag holds its members
             * and more (Maximal: Bag.AdmitsMaximal).  Admission is not monotone
             * (a member's check may need another member's tells), so every
             * admitted bag is compared, not only the bags of one more member. */
            for (size_t k = 0; ok && k < en.starts; k++) {
                size_t n, m;
                const uint32_t *mine = kept_bag(&en, k, &n);
                bool maximal = true;
                for (size_t j = 0; maximal && j < en.starts; j++) {
                    const uint32_t *theirs = kept_bag(&en, j, &m);
                    if (m > n && members_within(mine, n, theirs, m)) maximal = false;
                }
                if (maximal) ok = add_successor_spelled(en.out, en.bag_result[k], en.bag_spelling[k]);
            }
        }
        free(en.bags); free(en.bag_start); free(en.bag_result); free(en.bag_spelling);
        }
    }
    free(b.member); free(b.base);
    return ok && !x->solver.failed;   /* a bag cut short by memory is no answer */
}

/* ======================================================================
 * 7. Exploration
 *
 * Breadth first from the initial state, each state reached expanded once.  (A
 * state can be known to the table without being reached: computing a match's
 * own successor, or a bag's result, names a state that the discipline may never
 * step to.  Only the states a step reaches are expanded, listed and counted.)
 * A state with no step is an outcome.  The steps found are kept, so that a
 * cycle among the states reached, an infinite run, is reported and not hidden
 * by visiting each state once.  In a set store, a firing that only adds atoms
 * already present changes nothing, and is no step.
 * ====================================================================== */

/* ---- Programs that propagate ----------------------------------------------
 * A program propagates when its rules only read and make: no takes, no
 * tells, every check an equation or a guard, every local of a made atom or a
 * check one of a read pattern (RuleSyntax/SetStoreSyntax: Propagates).  A
 * guard, like an equation, only filters matches: it is decided on the
 * match's values alone.  Then, at a state of fixed terms, whether a rule
 * matches some atoms depends on those atoms alone, and the atoms it makes are
 * fixed terms.  Under step every over a set store, from a state of fixed
 * terms, every state of the run holds the one before: the run is kept in one
 * store, and each step after the first meets only the matches that read an
 * atom the step before added (tcalc_delta.c).  Not when a rule takes (an atom it
 * took can be made again), tells, or asks an absence, a count or a predicate
 * query (they read the whole state); nor in a multiset store, where a firing
 * that makes an atom again adds a copy of it; nor under another discipline,
 * whose step need not fire every match; nor from a state with unknowns, which
 * a read may decide, changing atoms: those runs are explored state by state. */

/* Whether the rule propagates (above). */
static bool rule_propagates(const Explorer *x, uint32_t rule) {
    TcStoredRule r = rule_at(&x->program, rule);
    if (r.argument_sorts || r.selects || r.assembles || r.tell_choices) return false;
    if (r.takes || r.tells) return false;
    bool *read = calloc(r.locals ? r.locals : 1, sizeof *read);
    if (!read) return false;
    bool ok = true;
    for (uint32_t k = 0; ok && k < r.reads; k++)
        ok = locals_in(x->terms, pattern_at(&x->program, &r, k), read, r.locals, true);
    for (uint32_t k = 0; ok && k < r.makes; k++)
        ok = locals_in(x->terms, make_at(&x->program, &r, k), read, r.locals, false);
    for (uint32_t k = 0; ok && k < r.check_count; k++) {
        TcCheck c = check_at(&x->program, &r, k);
        ok = check_binary(c.kind) && locals_in(x->terms, c.left, read, r.locals, false) &&
             locals_in(x->terms, c.right, read, r.locals, false);
    }
    free(read);
    return ok;
}

/* Whether the run is kept in one store (above): the program propagates, the
 * interpretation is step every over a set store on the C backend, and the
 * initial atoms are fixed terms. */
static bool delta_admits(const Explorer *x, const TcTerm *initial, size_t initials) {
    if (x->dynamic || x->program.ports || x->program.contextual || x->program.collections ||
        x->program.cancellation.outer || x->program.norm_cancels || x->program.norm_carriers)
        return false;
    if (scoped_explorer(x)) return false;
    if (x->how.observe == TC_OBSERVE_FINAL) return false;
    if (x->how.step != TC_STEP_EVERY || x->how.store != TC_STORE_SET || x->how.backend != TC_BACKEND_C)
        return false;
    for (uint32_t rule = 0; rule < x->program.rules; rule++)
        if (!rule_propagates(x, rule)) return false;
    if (!initials) return true;
    if (!initial) return false;
    for (size_t i = 0; i < initials; i++)
        if (!term_node(x->terms, initial[i]).ground) return false;
    return true;
}

bool tc_explore_by_delta(TcProgram *p, const TcInterpretation *how) {
    bool scoped = tc_program_has_binding(p);
    bool dynamic = tc_dynamic_terms(p->terms) && tc_dynamic_program(p, p->atom, p->atoms);
    Explorer x = {.terms = p->terms, .program = program_view(p), .how = *how, .dynamic = dynamic};
    x.program.binding_free = !scoped && !how->conditions;
    return delta_admits(&x, p->atom, p->atoms);
}

/* A contextual firing replaces one atom of the entry view. Its local
 * substitution has no authority over the other atoms. */
static uint32_t context_successor_state(Explorer *x, TcTerm previous, uint32_t copy,
                                        TcTerm replacement, TcSpelling spelling) {
    TcState state = {.atoms = x->view.atoms, .sum = x->view.sum,
                     .size = x->view.size - (uint32_t)x->view.looses};
    trie_retain(&x->trie, state.atoms);
    x->changes = 0;
    x->loose_nexts = 0;
    bool ok = state_change(x, &state, previous, UINT32_MAX) && state_arrive(x, &state, replacement);
    if (ok && x->terms->spelling) {
        Occurrence gone = occurrence(previous, copy);
        state.spellings = tc_spell_remove(x->terms, view_spellings(x), &gone, 1);
        if (tc_has_binding(x->terms, replacement))
            state.spellings = tc_spell_cons(x->terms, state.spellings, replacement, spelling);
        if (x->terms->failed) ok = false;
    }
    for (size_t i = 0; ok && i < x->view.looses; ++i)
        ok = state_arrive(x, &state, x->view.loose[i]);
    if (!ok) { trie_release(&x->trie, state.atoms); return UINT32_MAX; }
    x->last_spelling = state.spellings;
    return state_close(x, state, x->view.state);
}

static bool context_successors(Explorer *x, Successors *next) {
    if (!x->program.contextual || next->budget_out) return true;
    x->listed_len = 0;
    bool ok = store_atoms(&x->trie, &x->places, x->terms, x->view.atoms, x->view.loose, x->view.shape,
                          (uint32_t)x->view.looses, &x->listed, &x->listed_len, &x->listed_cap);
    uint64_t remaining = x->budget.limit - x->budget.spent;
    uint64_t before = remaining;
    uint32_t copy = 0;
    for (size_t i = 0; ok && i < x->listed_len; ++i) {
        TcTerm previous = x->listed[i];
        copy = i && x->listed[i - 1] == previous ? copy + 1 : 0;
        x->program.displayed = previous;
        x->program.spelling = tc_spell_get(x->terms, view_spellings(x), previous, copy, tc_spelling(x->terms, previous));
        TcContextMoves *moves = tc_state_moves(x->terms, &x->program, &x->how, previous,
                                               &remaining, x->listed, x->listed_len);
        if (!moves) { ok = false; break; }
        TcDecision status = tc_contextual_status(moves);
        if (status == TC_DECIDED_INTERRUPTED) {
            next->budget_out = true;
            tc_contextual_free(moves);
            break;
        }
        ok = status == TC_DECIDED_DECLINED || status == TC_DECIDED_ADMITTED;
        TcTerm replacement;
        TcSpelling spelling;
        for (size_t j = 0; ok && tc_contextual_move(moves, j, &replacement, &spelling); ++j) {
            x->last_spelling = 0;
            uint32_t result = context_successor_state(x, previous, copy, replacement, spelling);
            ok = result != UINT32_MAX && add_successor_spelled(next, result, x->last_spelling);
        }
        tc_contextual_free(moves);
    }
    x->budget.spent += before - remaining;
    return ok;
}

/* The program a state is matched under: a transform that arrived as an atom
 * acts from the next step on. */
static TcDecision expansion_program(Explorer *x) {
    if (!x->dynamic) return TC_DECIDED_ADMITTED;
    if (!x->reflection.copied)
        x->reflection.full_plans = x->how.shortcuts == TC_SHORTCUTS_NONE;
    uint64_t left = x->budget.limit - x->budget.spent;
    TcDecision status = tc_reflection_prepare(&x->reflection, x->terms, &x->program, &left);
    x->budget.spent = x->budget.limit - left;
    return status;
}

/* The successors of state q, matched at its view. While x->scan is active
 * the visit ended within them. False when memory ran out. */
static bool expand(Explorer *x, uint32_t q, Successors *next) {
    if (!x->scan.active) {
        TcDecision status = expansion_program(x);
        if (status == TC_DECIDED_INTERRUPTED) { x->solver.incomplete = true; return true; }
        if (status != TC_DECIDED_ADMITTED) return false;
    }
    bool ok = (x->scan.active || view_state(x, q)) && successors(x, next) &&
              (x->scan.active || context_successors(x, next)) && !x->terms->failed;
    return ok || x->solver.incomplete;
}

/* Lists state q of the table (list_state). */
static bool list_table_state(TcOutcomes *o, Explorer *x, uint32_t q, bool ambiguous, uint64_t matches) {
    TcState s = state_at(&x->states, q);
    if (s.spellings && s.size) {
        o->spellings = tc_spell_cons(x->terms, o->spellings, (uint32_t)o->atoms, s.spellings);
        if (!o->spellings) return false;
    }
    return list_state(o, &x->trie, &x->places, x->terms, s.atoms, x->states.loose + s.loose,
                      x->states.shape + s.loose, s.looses, ambiguous, matches);
}

/* The structural order of states a and b (atoms_order), their atoms listed in
 * x->listed.  -2 when memory ran out. */
static int full_state_order(Explorer *x, uint32_t a, uint32_t b) {
    TcState sa = state_at(&x->states, a), sb = state_at(&x->states, b);
    x->listed_len = 0;
    if (!store_atoms(&x->trie, &x->places, x->terms, sa.atoms, x->states.loose + sa.loose,
                     x->states.shape + sa.loose, sa.looses, &x->listed, &x->listed_len, &x->listed_cap))
        return -2;
    size_t na = x->listed_len;
    if (!store_atoms(&x->trie, &x->places, x->terms, sb.atoms, x->states.loose + sb.loose,
                     x->states.shape + sb.loose, sb.looses, &x->listed, &x->listed_len, &x->listed_cap) ||
        !x->listed)
        return -2;
    return atoms_order(x->terms, x->listed, (uint32_t)na, (uint32_t)(x->listed_len - na));
}

/* Compare two closed successors of the same size without sorting the
 * unchanged context. The first differing term in structural order favors
 * the state with more copies. Equal size rules out the proper-prefix
 * exception (Machines.Cursor.ScheduledChanges). The diff pool coalesces
 * by handle, so one merge visits precisely the potentially changed keys. */
typedef struct {
    TcTerm pivot;
    int order;
    bool crossed;
} DeltaComparison;

static bool delta_compare(const TcTerms *terms, const uint32_t *pool,
                          size_t a, size_t na, size_t b, size_t nb, DeltaComparison *out) {
    size_t i = 0, j = 0;
    TcTerm first = 0;
    int order = 0;
    bool crossed = false;
    while (i < na || j < nb) {
        size_t at = a + 2*i, bt = b + 2*j;
        TcTerm left = i < na ? pool[at] : 0;
        TcTerm right = j < nb ? pool[bt] : 0;
        TcTerm atom = !right || (left && left < right) ? left : right;
        uint32_t l = 0, r = 0;
        if (atom == left) { l = pool[at+1]; ++i; }
        if (atom == right) { r = pool[bt+1]; ++j; }
        if (l == r) continue;
        int earlier = first ? term_order(terms, atom, first) : -1;
        if (!earlier) return false;
        /* Deltas use unsigned addition with wraparound. Shifting the
         * sign bit compares them without signed casts or overflow. */
        int side = (l ^ UINT32_C(0x80000000)) > (r ^ UINT32_C(0x80000000)) ? -1 : 1;
        if (order && order != side) crossed = true;
        if (earlier < 0) { first = atom; order = side; }
    }
    *out = (DeltaComparison){first, order, crossed};
    return true;
}

static bool delta_order(const TcTerms *terms, const uint32_t *pool,
                        size_t a, size_t na, size_t b, size_t nb, int *out) {
    DeltaComparison cmp = {0};
    if (!delta_compare(terms, pool, a, na, b, nb, &cmp)) return false;
    *out = cmp.order;
    return true;
}

static bool sibling_order(const Explorer *x, TcState a, TcState b, int *out) {
    if (a.parent == UINT32_MAX || a.parent != b.parent || a.looses || b.looses ||
        a.size != b.size || a.size > INT32_MAX ||
        state_at(&x->states, a.parent).size > INT32_MAX) return false;
    if (!a.diffs && !b.diffs) { *out = 0; return true; }
    if (!x->states.diff) return false;
    return delta_order(x->terms, x->states.diff, a.diff, a.diffs, b.diff, b.diffs, out);
}

static int state_order(Explorer *x, uint32_t a, uint32_t b) {
    if (a == b) return 0;
    int order = 0;
    if (x->how.shortcuts == TC_SHORTCUTS_NONE ||
        !sibling_order(x, state_at(&x->states, a), state_at(&x->states, b), &order))
        return full_state_order(x, a, b);
    if (!shortcut_compared(x, TC_SHORTCUT_STATE)) return order;
    int full = full_state_order(x, a, b);
    shortcut_verdict(x, TC_SHORTCUT_STATE,
                     full == -2 ? UINT32_MAX : (uint32_t)(full+1), (uint32_t)(order+1));
    return full;
}

/* The k-th of n states in the structural order of states: the least by a scan
 * when k is 0 (the earlier of two equal), otherwise by sorting them; a run's
 * successors are few.  False when memory ran out. */
static bool nth_least_state(Explorer *x, uint32_t *states, TcSpelling *spellings,
                            size_t n, size_t k, uint32_t *out, TcSpelling *out_sp) {
    if (k == 0) {
        uint32_t best = states[0];
        TcSpelling best_sp = spellings ? spellings[0] : 0;
        for (size_t i = 1; i < n; i++) {
            int c = state_order(x, states[i], best);
            if (c == -2) return false;
            if (c < 0) {
                best = states[i];
                best_sp = spellings ? spellings[i] : 0;
            }
        }
        *out = best;
        *out_sp = best_sp;
        return true;
    }
    for (size_t i = 1; i < n; i++)
        for (size_t j = i; j > 0; j--) {
            int c = state_order(x, states[j], states[j - 1]);
            if (c == -2) return false;
            if (c >= 0) break;
            uint32_t t = states[j]; states[j] = states[j - 1]; states[j - 1] = t;
            if (spellings) {
                TcSpelling s = spellings[j]; spellings[j] = spellings[j - 1]; spellings[j - 1] = s;
            }
        }
    *out = states[k];
    *out_sp = spellings ? spellings[k] : 0;
    return true;
}

static bool label_bytes_equal(const TcTerms *terms, uint32_t an, uint32_t bn) {
    if (an == bn) return true;
    if (!an || !bn || !terms->labels) return false;
    for (size_t k = 0;; k++) {
        size_t ia = (size_t)an + (k >> 2), ib = (size_t)bn + (k >> 2);
        if (ia >= terms->labels_len || ib >= terms->labels_len) break;
        uint32_t shift = (uint32_t)((k & 3u) * 8u);
        uint32_t ca = (terms->labels[ia] >> shift) & 0xFFu;
        uint32_t cb = (terms->labels[ib] >> shift) & 0xFFu;
        if (ca != cb) return false;
        if (!ca) return true;
    }
    return false;
}

static bool spelling_tree_equal(const TcTerms *terms, TcSpelling a, TcSpelling b, uint32_t depth) {
    if (a == b) return true;
    if (!a || !b || depth > TC_RULE_DEPTH || !terms->labels) return false;
    if (a >= terms->labels_len || b >= terms->labels_len) return false;
    uint32_t ac = terms->labels[a], bc = terms->labels[b];
    if (ac != bc) return false;
    if ((size_t)a + 2 + ac > terms->labels_len || (size_t)b + 2 + bc > terms->labels_len) return false;
    if (!label_bytes_equal(terms, terms->labels[a + 1], terms->labels[b + 1])) return false;
    for (uint32_t i = 0; i < ac; i++)
        if (!spelling_tree_equal(terms, terms->labels[a + 2 + i], terms->labels[b + 2 + i], depth + 1))
            return false;
    return true;
}

/* Whether two state spelling lists yield identical display trees on every
 * binding atom occurrence of state q: 1 equal, 0 differ, -1 on OOM. */
static int state_spellings_equal(Explorer *x, uint32_t q, TcSpelling sp1, TcSpelling sp2) {
    if (!x->terms->spelling || sp1 == sp2) return 1;
    TcState s = state_at(&x->states, q);
    x->listed_len = 0;
    if (!store_atoms(&x->trie, &x->places, x->terms, s.atoms, x->states.loose + s.loose,
                     x->states.shape + s.loose, s.looses, &x->listed, &x->listed_len, &x->listed_cap))
        return -1;
    uint32_t copy = 0;
    for (size_t i = 0; i < x->listed_len; i++) {
        TcTerm atom = x->listed[i];
        copy = i && x->listed[i - 1] == atom ? copy + 1 : 0;
        if (!tc_has_binding(x->terms, atom)) continue;
        TcSpelling def = tc_spelling(x->terms, atom);
        TcSpelling a = tc_spell_get(x->terms, sp1, atom, copy, def);
        TcSpelling b = tc_spell_get(x->terms, sp2, atom, copy, def);
        if (!spelling_tree_equal(x->terms, a, b, 0)) return 0;
    }
    return 1;
}

/* Whether state q holds a halt atom, its atoms listed in x->listed: 1, 0, or
 * -1 when memory ran out. */
static int state_halted(Explorer *x, uint32_t q) {
    if (!x->program.halts) return 0;
    TcState s = state_at(&x->states, q);
    x->listed_len = 0;
    if (!store_atoms(&x->trie, &x->places, x->terms, s.atoms, x->states.loose + s.loose,
                     x->states.shape + s.loose, s.looses, &x->listed, &x->listed_len, &x->listed_cap))
        return -1;
    int halted = 0;
    for (size_t i = 0; !halted && i < x->listed_len; i++)
        for (size_t h = 0; !halted && h < x->program.halts; h++) halted = x->listed[i] == explorer_halt(x, h);
    return halted;
}

static bool delta_joins(Explorer *x);
static void delta_begin(DeltaStore *s);
static bool delta_signal(Explorer *x, TcTerm atom);
static bool delta_enter(Explorer *x, uint32_t lo, uint32_t size, TcTerm seed);

#include "tcalc_schedule.inc"

static int delta_pool_cmp(Explorer *x, uint32_t a, uint32_t b) {
    TcTerm x_star = 0;
    int cmp = 0;
    {
        const DeltaRun *d = &x->delta_run;
        if (!d->meta) return -2;
        const uint32_t *ea = d->meta + 12 * (size_t)a;
        const uint32_t *eb = d->meta + 12 * (size_t)b;
        const TcTerm *ta = ea[1] && d->pool_t ? d->pool_t + ea[0] : no_items;
        const TcTerm *ma = ea[3] && d->pool_m ? d->pool_m + ea[2] : no_items;
        const TcTerm *tb = eb[1] && d->pool_t ? d->pool_t + eb[0] : no_items;
        const TcTerm *mb = eb[3] && d->pool_m ? d->pool_m + eb[2] : no_items;
        cmp = delta_lex_diff(x->terms, ta, ea[1], ma, ea[3], tb, eb[1], mb, eb[3], &x_star);
    }
    if (cmp == -3 || cmp == 3) {
        if (!delta_compute_top(x)) return -2;
        const DeltaRun *d = &x->delta_run;
        if (!d->meta) return -2;
        const TcTerm *top_a = d->top_len && d->top_atom ? d->top_atom : no_items;
        const uint32_t *top_c = d->top_len && d->top_cnt ? d->top_cnt : no_items;
        if (cmp == -3) {
            const uint32_t *eb = d->meta + 12 * (size_t)b;
            const TcTerm *tb = eb[1] && d->pool_t ? d->pool_t + eb[0] : no_items;
            return delta_has_base_gt(x->terms, top_a, top_c, d->top_len, tb, eb[1], x_star) ? -1 : 1;
        }
        const uint32_t *ea = d->meta + 12 * (size_t)a;
        const TcTerm *ta = ea[1] && d->pool_t ? d->pool_t + ea[0] : no_items;
        return delta_has_base_gt(x->terms, top_a, top_c, d->top_len, ta, ea[1], x_star) ? 1 : -1;
    }
    return cmp;
}

static bool delta_pool_nth(Explorer *x, size_t steps, size_t k, uint32_t *out) {
    if (k == 0) {
        uint32_t best = 0;
        for (size_t i = 1; i < steps; i++) {
            int c = delta_pool_cmp(x, (uint32_t)i, best);
            if (c == -2) return false;
            if (c < 0) best = (uint32_t)i;
        }
        *out = best;
        return true;
    }
    if (!reserve(&x->delta_run.order, &x->delta_run.order_cap, steps) || !x->delta_run.order) return false;
    uint32_t *tmp = malloc(steps * sizeof *tmp);
    if (!tmp) return false;
    for (size_t i = 0; i < steps; i++) x->delta_run.order[i] = (uint32_t)i;
    bool ok = true;
    for (size_t width = 1; ok && width < steps; width *= 2) {
        for (size_t lo = 0; ok && lo < steps; lo += 2 * width) {
            size_t mid = lo + width < steps ? lo + width : steps;
            size_t hi = lo + 2 * width < steps ? lo + 2 * width : steps;
            size_t i = lo, j = mid, p = lo;
            while (i < mid && j < hi) {
                uint32_t oa = x->delta_run.order[i], ob = x->delta_run.order[j];
                int c = delta_pool_cmp(x, oa, ob);
                if (c == -2) { ok = false; break; }
                tmp[p++] = c <= 0 ? (i++, oa) : (j++, ob);
            }
            while (ok && i < mid) tmp[p++] = x->delta_run.order[i++];
            while (ok && j < hi) tmp[p++] = x->delta_run.order[j++];
        }
        if (ok) memcpy(x->delta_run.order, tmp, steps * sizeof *tmp);
    }
    free(tmp);
    if (ok) *out = x->delta_run.order[k];
    return ok;
}

static uint32_t delta_materialize_best(Explorer *x) {
    size_t nm = x->delta_run.best_raw_m_len, nt = x->delta_run.best_raw_t_len;
    if (!reserve(&x->next, &x->next_cap, nm ? nm : 1)) return UINT32_MAX;
    if (nm && x->next && x->delta_run.best_raw_m)
        memcpy(x->next, x->delta_run.best_raw_m, nm * sizeof *x->next);
    x->next_len = nm;
    x->next_labels = x->delta_run.best_labels;
    x->gones = 0;
    for (size_t i = 0; i < nt; i++) {
        if (!x->delta_run.best_raw_t ||
            !tc_push_u64(realloc, &x->gone, &x->gones, &x->gone_cap, x->delta_run.best_raw_t[i]))
            return UINT32_MAX;
    }
    return successor_state(x, x->gone ? x->gone : no_occurrences, x->gones);
}

static uint32_t delta_materialize_pool(Explorer *x, uint32_t which) {
    if (!x->delta_run.meta) return UINT32_MAX;
    size_t base = 12 * (size_t)which;
    uint32_t rt_off = x->delta_run.meta[base + 4], rt_len = x->delta_run.meta[base + 5];
    uint32_t rm_off = x->delta_run.meta[base + 6], rm_len = x->delta_run.meta[base + 7];
    TcSpelling labels = x->delta_run.meta[base + 8];
    if (!reserve(&x->next, &x->next_cap, rm_len ? rm_len : 1)) return UINT32_MAX;
    if (rm_len && x->next && x->delta_run.pool_rm)
        memcpy(x->next, x->delta_run.pool_rm + rm_off, rm_len * sizeof *x->next);
    x->next_len = rm_len;
    x->next_labels = labels;
    x->gones = 0;
    for (uint32_t i = 0; i < rt_len; i++) {
        if (!x->delta_run.pool_rt ||
            !tc_push_u64(realloc, &x->gone, &x->gones, &x->gone_cap, x->delta_run.pool_rt[rt_off + i]))
            return UINT32_MAX;
    }
    return successor_state(x, x->gone ? x->gone : no_occurrences, x->gones);
}

static bool delta_run_collect(Explorer *x, bool rotating, uint32_t max_takes) {
    forget_members(x);
    if (x->delta_run.metas > 0 && x->delta_run.slots && x->delta_run.slot)
        memset(x->delta_run.slot, 0, x->delta_run.slots * sizeof *x->delta_run.slot);
    x->delta_run.active = true;
    x->delta_run.rotating = rotating;
    x->delta_run.fallback = false;
    x->delta_run.has_best = false;
    x->delta_run.top_ready = false;
    x->delta_run.max_takes = max_takes;
    x->delta_run.top_len = 0;
    x->delta_run.best_t_len = x->delta_run.best_m_len = 0;
    x->delta_run.best_raw_t_len = x->delta_run.best_raw_m_len = 0;
    x->delta_run.best_labels = 0;
    x->delta_run.best_rule = 0;
    x->delta_run.best_pick_len = 0;
    x->delta_run.metas = x->delta_run.pool_ts = x->delta_run.pool_ms = 0;
    x->delta_run.pool_rts = x->delta_run.pool_rms = x->delta_run.pool_pks = 0;
    bool ok = true;
    for (uint32_t rule = 0; ok && rule < x->program.rules && !x->delta_run.fallback; rule++) {
        TcStoredRule r = rule_at(&x->program, rule);
        if (r.same != rule || r.contextual) continue;
        if (!ensure_pick(x, (size_t)r.takes + r.reads + 1) ||
            !reserve_unknowns(&x->solver, 0) || !frame(x, 0, &r)) {
            ok = false;
            break;
        }
        ok = plan_run(x, rule, UINT32_MAX, 0, 0, 0);
    }
    x->delta_run.active = false;
    return ok && !x->solver.failed && !x->terms->failed;
}

/* Advances one step from state q for observe=run / observe=final.  Returns
 * false on memory exhaustion. */
static bool run_step(Explorer *x, uint32_t q, Successors *next, RunVisits *visits, bool gathered,
                     uint64_t *turn, uint32_t max_takes, uint32_t *next_q,
                     TcSpelling *next_sp, bool *stopped, bool *ambiguous,
                     size_t *amb_matches, bool *quiescent) {
    *stopped = *ambiguous = *quiescent = false;
    *amb_matches = 0;
    *next_sp = 0;
    /* A dependency mask needs the ordinary member-to-successor map.
     * The delta picker materializes only the winning change. */
    bool use_delta = !gathered && !x->terms->reconsider &&
                     !x->dynamic && !x->reserves_names && !x->collection_views &&
                     x->how.step == TC_STEP_ONE && x->how.backend == TC_BACKEND_C &&
                     x->how.shortcuts != TC_SHORTCUTS_NONE && !x->program.contextual &&
                     !x->program.collections && !x->program.cancellation.outer &&
                     !x->program.ports && !x->has_store &&
                     state_at(&x->states, q).looses == 0;
    if (use_delta) {
        if (!view_state(x, q)) return false;
        uint64_t saved_spent = x->budget.spent, saved_met = x->met, saved_dec = x->decided,
                 saved_tried = x->tried, saved_uni = x->solver.unifications;
        uint32_t saved_places_met = x->places.met;
        bool rotating = x->how.schedule == RUN_SCHEDULE_ROTATING;
        bool ok = delta_run_collect(x, rotating, max_takes);
        if (!ok) return x->solver.incomplete ? (*stopped = true, true) : false;
        if (x->solver.incomplete) { *stopped = true; return true; }
        if (x->delta_run.fallback) {
            x->budget.spent = saved_spent;
            x->met = saved_met;
            x->decided = saved_dec;
            x->tried = saved_tried;
            x->solver.unifications = saved_uni;
            x->places.met = saved_places_met;
        } else {
            size_t delta_steps = rotating ? (x->delta_run.metas / 12) : (x->delta_run.has_best ? 1u : 0u);
            uint32_t delta_winner = 0;
            TcSpelling delta_spelling = 0;
            if (delta_steps > 0) {
                x->last_spelling = 0;
                if (!rotating) {
                    delta_winner = delta_materialize_best(x);
                } else {
                    uint64_t peek_turn = *turn;
                    size_t k = run_pick(x->how.schedule, delta_steps, &peek_turn);
                    uint32_t which = 0;
                    if (!delta_pool_nth(x, delta_steps, k, &which)) return false;
                    delta_winner = delta_materialize_pool(x, which);
                }
                if (delta_winner == UINT32_MAX) return false;
                delta_spelling = x->last_spelling;
            }
            if (shortcut_compared(x, TC_SHORTCUT_STATE)) {
                uint64_t after_spent = x->budget.spent, after_met = x->met, after_dec = x->decided,
                         after_tried = x->tried, after_uni = x->solver.unifications;
                uint32_t after_places_met = x->places.met;
                TcShortcuts saved_sc = x->how.shortcuts;
                x->budget.spent = saved_spent;
                x->how.shortcuts = TC_SHORTCUTS_NONE;
                bool ref_ok = expand(x, q, next);
                x->how.shortcuts = saved_sc;
                x->budget.spent = after_spent;
                x->met = after_met;
                x->decided = after_dec;
                x->tried = after_tried;
                x->solver.unifications = after_uni;
                x->places.met = after_places_met;
                if (!ref_ok || x->terms->failed || x->solver.failed) {
                    shortcut_verdict(x, TC_SHORTCUT_STATE, UINT32_MAX, 0);
                    return false;
                }
                size_t ref_steps = 0;
                if (next->len) {
                    if (!next->state) {
                        shortcut_verdict(x, TC_SHORTCUT_STATE, UINT32_MAX, 0);
                        return false;
                    }
                    for (size_t i = 0; i < next->len; i++)
                        if (!(x->how.store == TC_STORE_SET && next->state[i] == q)) {
                            next->state[ref_steps] = next->state[i];
                            if (next->spelling && i < next->sp_len) next->spelling[ref_steps] = next->spelling[i];
                            ref_steps++;
                        }
                }
                uint32_t ref_winner = 0;
                TcSpelling ref_spelling = 0;
                if (ref_steps > 0) {
                    uint64_t ref_turn = *turn;
                    size_t rk = run_pick(x->how.schedule, ref_steps, &ref_turn);
                    if (!nth_least_state(x, next->state, next->spelling, ref_steps, rk, &ref_winner, &ref_spelling)) {
                        shortcut_verdict(x, TC_SHORTCUT_STATE, UINT32_MAX, 0);
                        return false;
                    }
                }
                bool same_count = rotating ? (delta_steps == ref_steps)
                                           : ((delta_steps > 0) == (ref_steps > 0));
                bool agree = same_count && (ref_steps == 0 || delta_winner == ref_winner);
                if (agree && ref_steps > 0 && x->terms->spelling) {
                    int sp_eq = state_spellings_equal(x, delta_winner, delta_spelling, ref_spelling);
                    if (sp_eq < 0) {
                        shortcut_verdict(x, TC_SHORTCUT_STATE, UINT32_MAX, 0);
                        return false;
                    }
                    if (!sp_eq) agree = false;
                }
                shortcut_verdict(x, TC_SHORTCUT_STATE, 1u, agree ? 1u : 0u);
                if (!agree) {
                    delta_steps = ref_steps;
                    delta_winner = ref_winner;
                    delta_spelling = ref_spelling;
                }
            }
            if (delta_steps == 0) { *quiescent = true; return true; }
            run_picks_among(visits, x->how.schedule, delta_steps);
            (void)run_pick(x->how.schedule, delta_steps, turn);
            *next_q = delta_winner;
            *next_sp = delta_spelling;
            return true;
        }
    }
    bool ok = gathered ? wave_successors(x, next) : expand(x, q, next);
    if (!ok) return false;
    if (next->budget_out || x->solver.incomplete) { *stopped = true; return true; }
    if (next->ambiguous) {
        *ambiguous = true;
        *amb_matches = next->ambiguous;
        return true;
    }
    if (!next->len) { *quiescent = true; return true; }
    if (!next->state) return false;
    size_t steps = 0;   /* in a set store, a firing that changes nothing is no step */
    for (size_t i = 0; i < next->len; i++)
        if (!(x->how.store == TC_STORE_SET && next->state[i] == q)) {
            next->state[steps] = next->state[i];
            if (next->spelling && i < next->sp_len) next->spelling[steps] = next->spelling[i];
            steps++;
        }
    if (steps == 0) { *quiescent = true; return true; }
    run_picks_among(visits, x->how.schedule, steps);
    return nth_least_state(x, next->state, next->spelling, steps,
                           run_pick(x->how.schedule, steps, turn), next_q, next_sp);
}

/* observe run / final: from state q, each step to the successor the schedule
 * picks of those in the structural order (the runner's: canonical, the first;
 * rotating, the n-th at the n-th step), listing each state of the run in turn
 * (run) or only the last state reached (final).  The run ends at a state with
 * no step (*finished), back at a configuration it has been in (an infinite
 * run: cyclic; under canonical, a state it has been in), at an ambiguous state
 * of unique, or when the budget is spent. */
static bool run_path(Explorer *x, TcOutcomes *o, uint32_t q, bool *finished, uint64_t *states_out) {
    x->reconsider = UINT64_MAX;
    RunVisits visits = {.period = 1};
    Successors next = {0};
    uint64_t turn = 0, visited = 0;
    bool final_only = x->how.observe == TC_OBSERVE_FINAL;
    uint32_t max_takes = 0;
    for (uint32_t r = 0; r < x->program.rules; r++) {
        TcStoredRule sr = rule_at(&x->program, r);
        if (sr.same == r && !sr.contextual && sr.takes > max_takes) max_takes = sr.takes;
    }
    bool ok = true;
    if (!spend(x)) {
        *states_out = 0;
        run_visits_free(&visits);
        return true;
    }
    int again = run_visit(&visits, q, turn);
    if (again < 0) {
        *states_out = 0;
        run_visits_free(&visits);
        return false;
    }
    if (again) {
        o->cyclic = true;
        *finished = true;
        *states_out = 0;
        run_visits_free(&visits);
        return true;
    }
    if (x->terms->spelling) {
        if (x->delta_run.seen && x->delta_run.seen_cap)
            memset(x->delta_run.seen, 0, x->delta_run.seen_cap * sizeof *x->delta_run.seen);
        if (!reserve(&x->delta_run.seen, &x->delta_run.seen_cap, (size_t)q + 1) || !x->delta_run.seen) {
            *states_out = 0;
            run_visits_free(&visits);
            return false;
        }
        x->delta_run.seen[q] = 1;
    }
    if (!final_only && !list_table_state(o, x, q, false, 0)) {
        *states_out = 0;
        run_visits_free(&visits);
        return false;
    }
    visited++;
    int halted = state_halted(x, q);
    if (halted) {   /* a halt atom: the run ends here */
        ok = halted > 0;
        if (ok && final_only) ok = list_table_state(o, x, q, false, 0);
        *finished = ok;
        *states_out = visited;
        run_visits_free(&visits);
        return ok;
    }
    bool scheduled = false, gathered = false;
    if (!final_only) ok = scheduled_run(x, o, q, &visits, finished, &scheduled, &gathered);
    if (!ok || scheduled) {
        *states_out = o->outcomes;
        run_visits_free(&visits);
        return ok;
    }
    for (;;) {
        uint32_t next_q = 0;
        TcSpelling next_sp = 0;
        bool stopped = false, ambiguous = false, quiescent = false;
        size_t amb_matches = 0;
        ok = run_step(x, q, &next, &visits, gathered, &turn, max_takes,
                      &next_q, &next_sp, &stopped, &ambiguous, &amb_matches, &quiescent);
        gathered = false;
        if (!ok) break;
        if (stopped) {
            if (final_only) ok = list_table_state(o, x, q, false, 0);
            break;
        }
        if (ambiguous) {
            if (final_only) ok = list_table_state(o, x, q, false, 0);
            if (ok) ok = list_table_state(o, x, q, true, amb_matches);
            *finished = ok;
            break;
        }
        if (quiescent) {
            if (final_only) ok = list_table_state(o, x, q, false, 0);
            *finished = ok;
            break;
        }
        if (!spend(x)) {
            if (final_only) ok = list_table_state(o, x, q, false, 0);
            break;
        }
        again = run_visit(&visits, next_q, turn);
        if (again < 0) { ok = false; break; }
        if (again) {
            if (final_only) ok = list_table_state(o, x, q, false, 0);
            o->cyclic = true;
            *finished = ok;
            break;
        }
        if (x->terms->spelling) {
            if (!reserve(&x->delta_run.seen, &x->delta_run.seen_cap, (size_t)next_q + 1) || !x->delta_run.seen) {
                ok = false;
                break;
            }
            if (!x->delta_run.seen[next_q]) {
                x->delta_run.seen[next_q] = 1;
                if (x->states.state && next_q < x->states.states)
                    x->states.state[next_q].spellings = next_sp;
            }
        }
        q = next_q;
        if (x->terms->reconsider) reconsider_after(x, q);
        if (!final_only && !(ok = list_table_state(o, x, q, false, 0))) break;
        visited++;
        int stop = state_halted(x, q);
        if (stop) {
            ok = stop > 0;
            if (ok && final_only) ok = list_table_state(o, x, q, false, 0);
            *finished = ok;
            break;
        }
    }
    *states_out = visited;
    run_visits_free(&visits);
    successors_free(&next);
    return ok;
}

/* An explorer of the program under the interpretation.  False when it cannot
 * start: memory ran out, or the flat decider cannot take the program. */
static bool explorer_start(Explorer *x) {
    x->solver.issued = x->image && x->image->branching ? x->image->input_issued : x->terms->issued;
    if (!x->has_store)
        for (size_t i = 0; i < x->program.checks && !x->reserves_names; i += 4)
            x->reserves_names = x->program.check[i] == TC_CHECK_ISSUE;
    if (!x->has_store)
        for (size_t i = 0; i < x->program.rules && !x->collection_views; ++i)
            x->collection_views = x->program.rule[i].selects || x->program.rule[i].assembles ||
                                  x->program.rule[i].tell_choices || x->program.rule[i].argument_sorts;
    /* A flat plan has neither alternative member views nor a ledger. */
    if (x->dynamic || x->reserves_names || x->collection_views) x->how.backend = TC_BACKEND_C;
    if (x->program.norm_cancels || x->program.norm_carriers || x->terms->norm_count) {
        if (!tc_terms_push_norms(x->terms, &x->norm_saved, x->program.norm_cancel, x->program.norm_cancels,
                                 x->program.norm_carrier, x->program.norm_carriers))
            return false;
        x->norm_pushed = true;
    }
    if (x->terms->norm_count) {
        TcTerm *nt = malloc((x->program.terms ? x->program.terms : 1) * sizeof *nt);
        TcSpelling *np = calloc(x->program.rules ? x->program.rules : 1, sizeof *np);
        uint64_t *nc = malloc((x->program.checks ? x->program.checks : 1) * sizeof *nc);
        TcTerm *nh = malloc((x->program.halts ? x->program.halts : 1) * sizeof *nh);
        if (!nt || !np || !nc || !nh) {
            free(nt); free(np); free(nc); free(nh);
            return false;
        }
        if (x->program.terms && x->program.term)
            memcpy(nt, x->program.term, x->program.terms * sizeof *nt);
        if (x->program.checks && x->program.check)
            memcpy(nc, x->program.check, x->program.checks * sizeof *nc);
        free(x->norm_term); x->norm_term = nt; x->norm_terms = x->program.terms;
        free(x->norm_products); x->norm_products = np; x->norm_products_len = x->program.rules;
        free(x->norm_check); x->norm_check = nc; x->norm_checks = x->program.checks;
        free(x->norm_halt); x->norm_halt = nh; x->norm_halts = x->program.halts;
        for (size_t h = 0; x->program.halt && h < x->program.halts; ++h) {
            TcTerm norm = tc_normalize_term(x->terms, x->program.halt[h], NULL);
            if (!norm) return false;
            x->norm_halt[h] = norm;
        }
        for (size_t ri = 0; x->program.rule && ri < x->program.rules; ++ri) {
            TcStoredRule r = x->program.rule[ri];
            TcSpelling prods = 0;
            for (uint32_t m = 0; x->program.term && m < r.makes; ++m) {
                size_t idx = (size_t)r.terms + r.takes + r.reads + 2 * (size_t)r.tells + m;
                TcTerm raw = x->program.term[idx];
                TcSpelling sp = tc_spell_get(x->terms, r.products, m, 0, tc_spelling(x->terms, raw));
                TcTerm norm = x->terms->spelling ? tc_normalize_term(x->terms, raw, &sp)
                                                 : tc_normalize_term(x->terms, raw, NULL);
                if (!norm || x->terms->failed) return false;
                x->norm_term[idx] = norm;
                if (x->terms->spelling && tc_has_binding(x->terms, norm)) {
                    prods = tc_spell_cons(x->terms, prods, m, sp);
                    if (x->terms->failed) return false;
                }
            }
            x->norm_products[ri] = prods ? prods : r.products;
            for (uint32_t ci = 0; x->program.check && ci < r.check_count; ++ci) {
                size_t off = 4 * ((size_t)r.checks + ci);
                TcCheckKind ck = (TcCheckKind)x->program.check[off];
                if (check_binary(ck)) {
                    TcTerm nl = tc_normalize_term(x->terms, (TcTerm)x->program.check[off + 1], NULL);
                    TcTerm nr = tc_normalize_term(x->terms, (TcTerm)x->program.check[off + 2], NULL);
                    if (!nl || !nr || x->terms->failed) return false;
                    x->norm_check[off + 1] = nl;
                    x->norm_check[off + 2] = nr;
                }
            }
        }
    }
    if (x->how.backend != TC_BACKEND_X86_FLAT) return true;
    struct FlatPlan *plans = calloc(x->program.rules ? x->program.rules : 1, sizeof *plans);
    if (!plans) return false;
    free(x->plans);
    x->plans = plans;
    x->plans_len = x->program.rules;
    return flat_start(x);
}

static void explorer_pop_norms(Explorer *x) {
    if (x->norm_pushed) {
        tc_terms_pop_norms(x->terms, &x->norm_saved);
        x->norm_pushed = false;
    }
}

/* Releases the exploration's storage; every map of atoms goes with the pool. */
static void explorer_free(Explorer *x) {
    tc_reflection_free(&x->reflection);
    free(x->actors);
    free(x->norm_saved.extra);
    free(x->norm_term); free(x->norm_check); free(x->norm_halt); free(x->norm_products);
    free(x->member); free(x->member_spelling); free(x->selection); free(x->next); free(x->known); free(x->pick);
    free(x->selection_view); free(x->pick_view);
    free(x->choice);
    tc_collection_search_free(&x->align);
    free(x->revive);
    free(x->heads.bits);
    free(x->plans); free(x->flat_words); free(x->key);
    free(x->batch_cursor); free(x->batch_output); free(x->batch_atom); free(x->batch_occurrence);
    free(x->view.loose); free(x->view.shape); free(x->view.copy);
    free(x->present.loose); free(x->present.shape); free(x->present.copy);
    free(x->loose_next); free(x->shape_next); free(x->change); free(x->gone); free(x->listed);
    occurrences_free(&x->taken); occurrences_free(&x->read);
    delta_free(&x->delta_store);
    delta_run_free(&x->delta_run);
    fired_free(&x->fired);
    solver_free(&x->solver);
    states_free(&x->states);
    places_free(&x->places);
    trie_free(&x->trie);
}

/* observe outcomes: the exploration of every state reached, as the runner's
 * lane.  The runner keeps the states reached and the steps among them. */
typedef struct {
    Successors next;   /* the successors of the state expanded last */
    uint64_t *choice; size_t choices, choice_cap;
    uint32_t selected, position;
} ExplorationPath;

typedef struct {
    Explorer *x;
    TcOutcomes *o;
    ExplorationPath *path;
} Exploration;

/* The run graph records distinct successors in discovery order. The
 * first admitted member giving a successor names the edge on discovery.
 * A replay may cite any admitted member giving that same successor. Rule
 * indices are stable as the reflective program grows, pointers are not.
 * Record only on request, and allocate the public terms only after a
 * successful selection. Replay computes the same firings and consults
 * the supplied choices only to select among them. */
static bool note_choices(const Explorer *x, const Successors *next, uint64_t **choice,
                         size_t *count, size_t *capacity) {
    size_t m = 0;
    for (size_t i = 0; i < next->len; ++i) {
        while (m < x->members && x->member[m].successor != next->state[i]) m++;
        if (m == x->members || i > UINT32_MAX) return false;
        uint64_t row = ((uint64_t)i << 32) | x->member[m].rule;
        if (!tc_push_u64(realloc, choice, count, capacity, row)) return false;
    }
    return true;
}

static bool choice_label(const Explorer *x, uint32_t rule, TcTerm mark) {
    if (rule >= x->program.rules || !x->program.rule || !x->program.name) return false;
    size_t n = 0;
    const char *name = x->program.name + x->program.rule[rule].name;
    const char *label = tc_bytes(x->terms, mark, &n);
    return label && strlen(name) == n && !memcmp(name, label, n);
}

/* An undecided match can leave a well-formed citation open. It cannot
 * supply a missing row, a negative position or an undeclared label.
 * Check this only on a failed replay, never in ordinary search. */
static bool pending_choice(const Explorer *x, uint32_t position) {
    if (!x->pending) return false;
    TcTerm steps = x->how.replay_steps;
    if (position + 1 >= tc_length(x->terms, steps)) return false;
    TcTerm row = tc_item(x->terms, steps, position + 1);
    uint32_t arity = tc_length(x->terms, row);
    if (arity != 2 && arity != 3) return false;
    if (arity == 3) {
        TcTerm which = tc_item(x->terms, row, 2);
        if (tc_kind(x->terms, which) != TC_INTEGER || tc_value(x->terms, which) < 0 ||
            (uint64_t)tc_value(x->terms, which) >= UINT32_MAX) return false;
    }
    TcTerm index = tc_item(x->terms, row, 0), mark = tc_item(x->terms, row, 1);
    if (tc_kind(x->terms, mark) != TC_STRING || tc_kind(x->terms, index) != TC_INTEGER ||
        tc_value(x->terms, index) < 0 || (uint64_t)tc_value(x->terms, index) > UINT32_MAX) return false;
    for (uint32_t i = 0; i < x->program.rules; ++i)
        if (choice_label(x, i, mark)) return true;
    return false;
}

static bool follow_choice(const Explorer *x, Successors *next, uint32_t *position) {
    TcTerm steps = x->how.replay_steps;
    uint32_t length = tc_length(x->terms, steps);
    if (!length || *position >= length - 1) return false;
    TcTerm row = tc_item(x->terms, steps, *position + 1);
    uint32_t arity = tc_length(x->terms, row);
    if (arity != 2 && arity != 3) return false;
    TcTerm index = tc_item(x->terms, row, 0), mark = tc_item(x->terms, row, 1);
    if (tc_kind(x->terms, index) != TC_INTEGER || tc_kind(x->terms, mark) != TC_STRING) return false;
    int64_t i = tc_value(x->terms, index);
    if (i < 0 || (uint64_t)i >= next->len || !next->state) return false;
    uint32_t to = next->state[i];
    size_t first = 0, end = x->members;
    if (arity == 3) {
        TcTerm which = tc_item(x->terms, row, 2);
        if (tc_kind(x->terms, which) != TC_INTEGER || tc_value(x->terms, which) < 0 ||
            (uint64_t)tc_value(x->terms, which) >= end) return false;
        first = (size_t)tc_value(x->terms, which);
        end = first + 1;
    }
    for (size_t m = first; m < end; ++m) {
        if (x->member[m].successor != to || !x->member[m].alone ||
            !choice_label(x, x->member[m].rule, mark)) continue;
        next->state[0] = to;
        next->len = 1;
        (*position)++;
        return true;
    }
    return false;
}

/* A state edge can have several witnesses. Emit one extension for
 * each admitted member, along with the position of its successor
 * in the ordinary (deduplicated) edge list. A set's self-loops
 * are already absent from that list. Build the inverse only here. */
static TcTerm member_choices(Explorer *x, const Successors *next) {
    if (x->members >= UINT32_MAX || x->members >= SIZE_MAX / sizeof(TcTerm) ||
        next->len > UINT32_MAX || next->len > SIZE_MAX / 4 / sizeof(uint32_t) ||
        (next->len && !next->state)) return 0;
    size_t width = 2;
    while (width < next->len * 2) width *= 2;
    uint32_t *lookup = calloc(width, sizeof *lookup);
    TcTerm *rows = malloc((1 + x->members) * sizeof *rows);
    if (!lookup || !rows) { free(lookup); free(rows); return 0; }
    for (size_t i = 0; i < next->len; i++) {
        size_t h = (size_t)hash_atom(next->state[i]) & (width - 1);
        while (lookup[h]) h = (h + 1) & (width - 1);
        lookup[h] = (uint32_t)(i + 1);
    }
    rows[0] = tc_symbol(x->terms, "extensions", 10);
    bool ok = rows[0] != 0;
    uint32_t count = 1;
    for (size_t m = 0; ok && m < x->members; m++) {
        TcMember member = x->member[m];
        if (!member.alone) continue;
        size_t h = (size_t)hash_atom(member.successor) & (width - 1);
        while (lookup[h] && next->state[lookup[h] - 1] != member.successor)
            h = (h + 1) & (width - 1);
        if (!lookup[h]) continue;
        if (member.rule >= x->program.rules || !x->program.rule || !x->program.name) { ok = false; break; }
        const char *name = x->program.name + x->program.rule[member.rule].name;
        TcTerm row[3] = {0, 0, 0};
        row[0] = tc_integer(x->terms, lookup[h] - 1);
        row[1] = tc_string(x->terms, name, strlen(name));
        row[2] = tc_integer(x->terms, (int64_t)m);
        rows[count] = row[0] && row[1] && row[2] ? tc_expression(x->terms, row, 3) : 0;
        ok = rows[count++] != 0;
    }
    TcTerm result = ok ? tc_expression(x->terms, rows, count) : 0;
    free(rows);
    free(lookup);
    return result;
}

/* On a successful depth-first cut each open parent points just past
 * the edge to its active child. Discard the abandoned alternatives. */
static TcTerm selected_choices(Exploration *e, const RunGraph *g) {
    uint32_t at = e->path->selected;
    if (!g->visits || at >= g->len) return 0;
    size_t n = 1;
    for (uint32_t v = at; g->visits[v].parent != UINT32_MAX; v = g->visits[v].parent) {
        if (g->visits[v].parent >= g->len || n >= g->len || n >= UINT32_MAX) return 0;
        n++;
    }
    if (n > SIZE_MAX / sizeof(TcTerm)) return 0;
    TcTerm *path = malloc(n * sizeof *path);
    if (!path) return 0;
    Explorer *x = e->x;
    path[0] = tc_symbol(x->terms, "steps", 5);
    bool ok = path[0] != 0;
    for (size_t i = n - 1; ok && i; i--) {
        at = g->visits[at].parent;
        size_t end = g->visits[at].next;
        if (!end || end > e->path->choices || !e->path->choice) { ok = false; break; }
        uint64_t record = e->path->choice[end - 1];
        uint32_t rule = (uint32_t)record;
        if (rule >= x->program.rules || !x->program.rule || !x->program.name) { ok = false; break; }
        const char *name = x->program.name + x->program.rule[rule].name;
        TcTerm row[2] = {0, 0};
        row[0] = tc_integer(x->terms, (int64_t)(record >> 32));
        row[1] = tc_string(x->terms, name, strlen(name));
        path[i] = row[0] && row[1] ? tc_expression(x->terms, row, 2) : 0;
        ok = path[i] != 0;
    }
    TcTerm result = ok ? tc_expression(x->terms, path, (uint32_t)n) : 0;
    free(path);
    return result;
}

/* A selection reads a whole terminal state. An unanswered continuation
 * is not a result. The observer contributes no matching or firing rules. */
static RunExpansion terminal_state(TcOutcomes *o, Explorer *x, uint32_t q) {
    if (x->how.first && !x->how.keep_outcomes) {
        TcState s = state_at(&x->states, q);
        if (s.size != 1) return RUN_EXPANDED;
        x->listed_len = 0;
        if (!store_atoms(&x->trie, &x->places, x->terms, s.atoms, x->states.loose + s.loose,
                         x->states.shape + s.loose, s.looses, &x->listed, &x->listed_len, &x->listed_cap))
            return RUN_FAILED;
        if (x->listed_len != 1 || !x->listed) return RUN_FAILED;
        TcTerm a = x->listed[0];
        if (!tc_length(x->terms, a) || tc_item(x->terms, a, 0) != x->how.first) return RUN_EXPANDED;
        if (!tc_ground(x->terms, a)) {
            x->outstanding = true;
            return RUN_EXPANDED;
        }
    }
    if (!list_table_state(o, x, q, false, 0)) return RUN_FAILED;
    if (x->how.keep_outcomes) {
        if (x->first_witness == UINT32_MAX && o->outcomes) {
            size_t count = 0;
            const TcTerm *items = tc_outcome_atoms(o, o->outcomes - 1, &count);
            if (count == 1 && tc_length(x->terms, items[0]) &&
                tc_item(x->terms, items[0], 0) == x->how.first && tc_ground(x->terms, items[0]))
                x->first_witness = q;
        }
        return RUN_EXPANDED;
    }
    return x->how.first ? RUN_STOP : RUN_EXPANDED;
}

/* Expands state q: its successors are its steps, and q is listed when it has
 * none (an outcome), when it holds a halt atom (an outcome, not expanded) or
 * when it is ambiguous (unique). */
static RunExpansion explore_state(void *lane, uint32_t q, RunGraph *g) {
    Exploration *e = lane;
    Explorer *x = e->x;
    Successors *next = &e->path->next;
    if (!x->scan.active) {
        if (!spend(x)) return RUN_STOP;
        int halted = state_halted(x, q);
        if (halted < 0) return RUN_FAILED;
        if (x->how.record_steps && !x->how.keep_outcomes) e->path->selected = g->place[q] - 1;
        if (halted && x->how.replay_steps && e->path->position + 1 != tc_length(x->terms, x->how.replay_steps)) {
            e->o->invalid_steps = true;
            return RUN_STOP;
        }
        if (halted) return run_steps(g, NULL, 0) ? terminal_state(e->o, x, q) : RUN_FAILED;
        x->pending = false;
    }
    if (!expand(x, q, next)) return x->solver.incomplete ? RUN_STOP : RUN_FAILED;
    if (next->budget_out || x->solver.incomplete) return RUN_STOP;
    if (x->scan.active) return RUN_PAUSED;
    if (x->how.store == TC_STORE_SET && next->len) {   /* a firing that changes nothing is no step */
        if (!next->state) return RUN_FAILED;
        size_t kept = 0;
        for (size_t i = 0; i < next->len; i++)
            if (next->state[i] != q) next->state[kept++] = next->state[i];
        next->len = kept;
    }
    if (x->how.record_steps && !note_choices(x, next, &e->path->choice, &e->path->choices, &e->path->choice_cap)) return RUN_FAILED;
    if (x->how.replay_steps) {
        if (x->how.extend_steps && next->len &&
            e->path->position + 1 == tc_length(x->terms, x->how.replay_steps)) {
            e->o->steps = member_choices(x, next);
            if (!e->o->steps) return RUN_FAILED;
            return x->pending ? RUN_STOP : RUN_EXPANDED;
        }
        if (next->len || e->path->position + 1 != tc_length(x->terms, x->how.replay_steps)) {
            if (!follow_choice(x, next, &e->path->position)) {
                e->o->invalid_steps = !pending_choice(x, e->path->position);
                return RUN_STOP;
            }
        } else if (x->pending) return RUN_STOP;
    }
    /* step one: each state reached for the first time, by the first member
     * that reaches it (each successor is listed once, members are not) */
    for (size_t m = 0; x->derive && m < x->members; m++) {
        uint32_t to = x->member[m].successor;
        if (!run_reached(g, to) && x->member[m].firing != UINT32_MAX &&
            (to >= x->fired.firsts || !x->fired.first[to]) &&
            !fired_first(&x->fired, to, x->member[m].firing))
            x->derive = false;
    }
    bool ok = run_steps(g, next->state, next->len);
    if (ok && next->ambiguous) ok = list_table_state(e->o, x, q, true, next->ambiguous);
    else if (ok && !x->pending && next->len == 0) return terminal_state(e->o, x, q);
    return ok ? RUN_EXPANDED : RUN_FAILED;
}

/* The work an exploration counted (tcalc_core.h), and the verdicts of the
 * shortcuts it compared, into its outcomes. */
static void count_work(TcOutcomes *o, const Explorer *x) {
    o->unifications = x->solver.unifications;
    o->atoms_met = x->met;
    o->matches = x->decided;
    o->atoms_stored = x->trie.held + x->states.looses + x->delta_store.atoms;
    o->patterns_tried = x->tried;
    o->identity_work = x->trie.compared + x->states.compared;
    o->indexes = x->places.met;
    for (int p = 0; p < TC_SHORTCUT_POINTS; p++) {
        o->shortcuts_agreed[p] = x->shortcut_agreed[p];
        o->shortcuts_disagreements[p] = x->shortcut_disagreements[p];
        o->shortcuts_uncovered[p] = x->shortcut_uncovered[p];
    }
}

/* ---- Step every over a set store, in one store ------------------------------
 * The run of a program that propagates, by delta (above), is tcalc_delta.c. */
#include "tcalc_delta.c"

/* One exploration between two visits. The ordinary run drains it in one
 * call. A reader keeps it, with the states met, the terms and the budget
 * spent, and asks for one more state, or one more step of a plan, at a
 * time. The reader of a single answer also reads the edges chosen on the
 * way to it. */
struct TcExploration {
    Explorer x;
    RunGraph graph;
    ExplorationPath path;
    TcOutcomes o;
    size_t position;    /* the next state to expand, in the order met; of a single step, the next of its successors */
    uint32_t source;    /* the state whose single step this is, */
    bool one_step, expanded;   /* and whether its successors are known */
    bool ended, ok;     /* no visit is left; none of them failed */
};

static void start_graph(Explorer *x, bool scoped, bool contextual, bool has_open) {
    x->derive = !x->dynamic && !scoped && !contextual && !has_open &&
                x->how.step == TC_STEP_ONE && x->how.store == TC_STORE_MULTISET &&
                x->how.backend == TC_BACKEND_C && x->how.shortcuts != TC_SHORTCUTS_NONE;
    x->independent = x->how.step == TC_STEP_ONE && !contextual;
    x->first_witness = UINT32_MAX;
}

/* The term table is the program's again. */
void tc_exploration_release(TcExploration *e) {
    free(e->path.choice);
    successors_free(&e->path.next);
    run_graph_free(&e->graph);
    outcomes_clear(&e->o);
    explorer_pop_norms(&e->x);
    explorer_free(&e->x);
}

static void exploration_end(TcExploration *e, bool ok, bool finished) {
    const Explorer *x = &e->x;
    TcOutcomes *o = &e->o;
    o->finished = ok && finished;
    o->decider_failed = x->flat_failed;
    o->disagreed = x->disagreed;
    o->work = x->budget.spent;
    count_work(o, x);
    o->memory_ok = (ok || x->flat_failed) && !x->solver.failed && !x->terms->failed && !x->trie.failed;
    e->ok = ok;
    e->ended = true;
}

/* What a program asks of its explorations. The first three depend on the atoms
 * of the first state too, and are given. */
typedef struct { bool scoped, contextual, dynamic, normals, open, planned, names; } ProgramNeeds;

/* Decides the others and readies the program: its laws of normal forms are
 * admitted, and its plans and resident batches are chosen once (tcalc_plan.c). */
static TcDecision program_ready(TcProgram *program, const TcInterpretation *how, ProgramNeeds *needs) {
    needs->normals = tc_program_has_normals(program);
    if (needs->normals) {
        TcDecision status = tc_program_check_normals(program, how->store, NULL, 0);
        if (status != TC_DECIDED_ADMITTED) return status;
    }
    for (size_t i = 0; i < program->norm_carriers; ++i)
        if (program->norm_carrier[i].open) needs->open = true;
    if (!needs->scoped && !needs->contextual && !needs->normals && how->backend == TC_BACKEND_C &&
        how->step == TC_STEP_ONE && how->shortcuts != TC_SHORTCUTS_NONE) resident_prepare(program);
    needs->planned = plans_prepare(program);
    needs->names = !needs->dynamic && tc_private_issuance(program, how);
    return TC_DECIDED_ADMITTED;
}

/* An empty borrowed span for callers with no prepared index. */
static const uint64_t no_rule_masks[1] = {0};

/* Brings the exploration to its entry state. A run with no frontier is
 * over at once: in one store by delta, or along one path. */
static void exploration_begin(TcExploration *e, const TcProgram *program, ProgramNeeds needs) {
    e->x.program.binding_free = !needs.scoped && !e->x.how.conditions;
    e->x.private_names = needs.names && tc_private_atoms(e->x.terms, program->atom, program->atoms);
    if (!needs.planned || !explorer_start(&e->x)) {
        exploration_end(e, false, false);
        return;
    }
    bool finished = false;
    if (!e->x.how.first && delta_admits(&e->x, program->atom, program->atoms)) {
        bool ok = delta_run(&e->x, program->atom, program->atoms, &e->o, &finished);
        exploration_end(e, ok, finished);
        return;
    }
    uint32_t initial = explorer_state(&e->x, program->atom, program->atoms, program->spellings);
    if (initial == UINT32_MAX) {
        exploration_end(e, e->x.solver.incomplete, false);
        return;
    }
    if (e->x.how.observe == TC_OBSERVE_RUN || e->x.how.observe == TC_OBSERVE_FINAL) {
        uint64_t states = 0;
        bool ok = run_path(&e->x, &e->o, initial, &finished, &states);
        e->o.states = states;
        exploration_end(e, ok, finished);
        return;
    }
    /* step one keeps the firings met, to look up independent ones (section 5) */
    start_graph(&e->x, needs.scoped, needs.contextual, needs.open);
    if (!run_reach(&e->graph, initial)) {
        exploration_end(e, false, false);
        return;
    }
    e->o.states = e->graph.len;
    e->o.work = e->x.budget.spent;
}

static bool successor_input(TcProgram *program, const TcTerm *atoms, size_t n) {
    if (!atoms) return n == 0;
    for (size_t i = 0; i < n; i++)
        if (!state_term_ok(program->terms, atoms[i])) return false;
    return true;
}

/* A single step shares the explorer and receiver plans, but never
 * schedules a successor or treats a quiescent input as an answer. */
static void successor_begin(TcExploration *e, ProgramNeeds needs,
                            const TcTerm *atoms, size_t n, TcSpelling labels) {
    e->one_step = true;
    e->x.program.binding_free = !needs.scoped && !e->x.how.conditions;
    e->x.private_names = needs.names && tc_private_atoms(e->x.terms, atoms, n);
    if (!needs.planned || !explorer_start(&e->x)) {
        exploration_end(e, false, false);
        return;
    }
    e->source = explorer_state(&e->x, atoms, n, labels);
    e->o.states = e->x.states.states;
    if (e->source == UINT32_MAX) exploration_end(e, e->x.solver.incomplete, false);
    else if (!spend(&e->x)) exploration_end(e, true, false);
}

static bool successor_visit(TcExploration *e) {
    bool ok = true;
    if (!e->expanded) {
        ok = expand(&e->x, e->source, &e->path.next);
        e->o.states = e->x.states.states;
        e->o.work = e->x.budget.spent;
        e->o.atoms_met = e->x.met;
        e->o.matches = e->x.decided;
        if (ok && e->x.scan.active) return true;
        e->expanded = true;
    }
    if (ok && !e->path.next.budget_out) {
        if (e->path.next.ambiguous)
            ok = list_table_state(&e->o, &e->x, e->source, true, e->path.next.ambiguous);
        else if (e->position < e->path.next.len) {
            if (!e->path.next.state) ok = false;
            else {
                uint32_t to = e->path.next.state[e->position++];
                if (e->x.how.store != TC_STORE_SET || to != e->source)
                    ok = list_table_state(&e->o, &e->x, to, false, 0);
                if (ok && e->position < e->path.next.len) return true;
            }
        }
    }
    exploration_end(e, ok, !e->path.next.budget_out && !e->x.solver.incomplete);
    return false;
}

/* Expands the next state met, or takes the next step within it. True while
 * there is more to visit. */
bool tc_exploration_visit(TcExploration *e) {
    if (e->ended) return false;
    if (e->one_step) return successor_visit(e);
    Exploration lane = {.x = &e->x, .o = &e->o, .path = &e->path};
    RunExpansion status = run_breadth_visit(&e->graph, &e->position, explore_state, &lane);
    e->o.states = e->graph.len;
    e->o.work = e->x.budget.spent;
    if (e->x.single_probe) {
        e->o.atoms_met = e->x.met;
        e->o.matches = e->x.decided;
    }
    if (status == RUN_PAUSED || (status == RUN_EXPANDED && e->position < e->graph.len)) return true;
    bool cyclic = false, ok = status != RUN_FAILED && run_cyclic(&e->graph, &cyclic);
    e->o.cyclic = cyclic;
    exploration_end(e, ok, status == RUN_EXPANDED && !e->x.outstanding);
    return false;
}

const TcOutcomes *tc_exploration_view(const TcExploration *e) { return &e->o; }

TcExploration *tc_exploration_open(TcProgram *program, const TcInterpretation *how, bool single_probe,
                                    const TcProgram *state) {
    bool contextual = tc_program_has_contexts(program);
    if (single_probe && (how->step != TC_STEP_ONE || how->backend != TC_BACKEND_C ||
                         (!state && how->observe != TC_OBSERVE_OUTCOMES))) return NULL;
    if (state) {        /* the successors of one state */
        if (program->terms != state->terms || !successor_input(program, state->atom, state->atoms)) return NULL;
        if (tc_program_has_normals(program))
            for (size_t i = 0; i < state->atoms; i++)
                if (!tc_ground(program->terms, state->atom[i])) return NULL;
        contextual = contextual || tc_program_needs_general_matching(program);
    } else if (how->first) {   /* one answer and the steps to it */
        if (how->step != TC_STEP_ONE || how->observe != TC_OBSERVE_OUTCOMES ||
            !how->shortest || !how->record_steps || how->replay_steps || how->keep_outcomes ||
            how->first >= tc_total_nodes(program->terms) || tc_kind(program->terms, how->first) != TC_SYMBOL ||
            tc_program_has_contextual_actions(program)) return NULL;
    } else {            /* every outcome */
        if (how->record_steps || how->replay_steps || how->extend_steps || how->keep_outcomes) return NULL;
        contextual = contextual || tc_program_needs_general_matching(program);
    }
    ProgramNeeds needs = {
        .scoped = state ? program_bindings(program, state->atom, state->atoms) : tc_program_has_binding(program),
        .contextual = contextual,
        .dynamic = state ? tc_dynamic_program(program, state->atom, state->atoms)
                         : tc_dynamic_program(program, program->atom, program->atoms)};
    if (program_ready(program, how, &needs) != TC_DECIDED_ADMITTED) return NULL;
    TcExploration *e = malloc(sizeof *e);
    if (!e) return NULL;
    *e = (TcExploration){
        .x = {.terms = program->terms, .program = program_view(program), .dynamic = needs.dynamic,
              .rule_masks = no_rule_masks, .single_probe = single_probe,
              .how = *how, .budget = {.limit = how->budget}},
        .graph = {.keep_steps = true},
        .o = {.memory_ok = true}};
    if (state) successor_begin(e, needs, state->atom, state->atoms, state->spellings);
    else exploration_begin(e, program, needs);
    return e;
}

TcDecision tc_selection_next(TcExploration *e, uint64_t *remaining, TcTerm *steps) {
    *steps = 0;
    if (e->ended) return TC_DECIDED_DECLINED;
    bool more = tc_exploration_visit(e);
    *remaining = e->x.budget.limit - e->x.budget.spent;
    if (more) return TC_DECIDED_ADMITTED;
    if (!e->ok || !e->o.memory_ok) return TC_DECIDED_NO_MEMORY;
    if (!e->o.outcomes) return e->o.finished ? TC_DECIDED_DECLINED : TC_DECIDED_INTERRUPTED;
    if (!run_breadth_path(&e->graph, e->path.selected)) return TC_DECIDED_NO_MEMORY;
    Exploration lane = {.x = &e->x, .o = &e->o, .path = &e->path};
    *steps = selected_choices(&lane, &e->graph);
    return *steps ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

static uint64_t *head_scratch(size_t words) {
    if (!words) return NULL;
    return calloc(words, sizeof(uint64_t));
}

TcOutcomes *tc_explore(TcProgram *program, const TcInterpretation *how) {
    HeadPaths once = {.prepared = true};
    TcOutcomes *out = tc_explore_indexed(program, how, &once);
    free(once.bits);
    return out;
}

/* A finite word can visit the same state more than once. Use normal
 * expansion at each position. Only the supplied word advances the cursor,
 * even when the state was seen. */
static bool replay_word(TcExploration *e, bool *finished) {
    if (!e->graph.order) return false;
    uint32_t q = e->graph.order[0];
    RunExpansion step = RUN_EXPANDED;
    while (step == RUN_EXPANDED && !*finished) {
        uint32_t position = e->path.position;
        size_t seen = e->graph.len;
        Exploration lane = {.x = &e->x, .o = &e->o, .path = &e->path};
        step = explore_state(&lane, q, &e->graph);
        if (step != RUN_EXPANDED) break;
        *finished = e->path.position == position;
        if (*finished) break;
        if (e->path.next.len != 1 || !e->path.next.state) return false;
        q = e->path.next.state[0];
        if (e->graph.len == seen) e->o.cyclic = true;
    }
    return step != RUN_FAILED;
}

/* The steps to the answer found, as asked for: recorded, replayed, or the
 * extensions of the word that was replayed. */
static bool exploration_steps(TcExploration *e, const TcInterpretation *how) {
    if (e->o.outcomes && how->record_steps && (!how->keep_outcomes || e->x.first_witness != UINT32_MAX)) {
        if (how->keep_outcomes) {
            if (!e->graph.place || e->x.first_witness >= e->graph.places) return false;
            e->path.selected = e->graph.place[e->x.first_witness] - 1;
        }
        if (how->shortest && !run_breadth_path(&e->graph, e->path.selected)) return false;
        Exploration lane = {.x = &e->x, .o = &e->o, .path = &e->path};
        TcTerm steps = selected_choices(&lane, &e->graph);
        e->o.steps = steps;
        return steps != 0;
    }
    if (e->o.outcomes && how->replay_steps) e->o.steps = how->replay_steps;
    if (e->o.finished && how->replay_steps && !e->o.outcomes && !e->o.steps) {
        if (!how->extend_steps) { e->o.invalid_steps = true; return true; }
        TcTerm none = tc_symbol(e->x.terms, "extensions", 10);
        TcTerm steps = none ? tc_expression(e->x.terms, &none, 1) : 0;
        e->o.steps = steps;
        return steps != 0;
    }
    return true;
}

TcOutcomes *tc_explore_indexed(TcProgram *program, const TcInterpretation *how, HeadPaths *index) {
    if (how->extend_steps && !how->replay_steps) return NULL;
    if (how->keep_outcomes && (!how->record_steps || !how->shortest)) return NULL;
    if ((how->record_steps || how->replay_steps) &&
        (!how->first || how->step != TC_STEP_ONE || (how->record_steps && how->replay_steps) ||
         tc_program_has_contextual_actions(program))) return NULL;
    if (how->replay_steps &&
        (how->replay_steps >= tc_total_nodes(program->terms) ||
         !tc_length(program->terms, how->replay_steps) ||
         tc_item(program->terms, how->replay_steps, 0) != tc_symbol(program->terms, "steps", 5))) return NULL;
    if (how->first && (how->observe != TC_OBSERVE_OUTCOMES ||
                       how->first >= tc_total_nodes(program->terms) ||
                       tc_kind(program->terms, how->first) != TC_SYMBOL)) return NULL;
    TcOutcomes *o = malloc(sizeof *o);
    if (!o) return NULL;
    *o = (TcOutcomes){0};
    ProgramNeeds needs = {
        .scoped = tc_program_has_binding(program),
        .contextual = tc_program_has_contexts(program) || tc_program_needs_general_matching(program),
        .dynamic = tc_dynamic_program(program, program->atom, program->atoms)};
    TcDecision ready = program_ready(program, how, &needs);
    if (ready == TC_DECIDED_NO_MEMORY) return o;   /* memory_ok is false */
    if (ready != TC_DECIDED_ADMITTED) { free(o); return NULL; }
    /* The reader can lend immutable rule masks. Only the two scratch
     * rows that select candidates belong to this particular exploration. */
    ProgramView rules = program_view(program);
    bool indexed = needs.planned && !needs.normals && !program->collections && !program->terms->digits &&
        how->step == TC_STEP_ONE && how->shortcuts == TC_SHORTCUTS_TAKEN &&
        program->atoms <= 4 && index_heads(index, program->terms, &rules, program->rules);
    size_t scratch = indexed ? 2 * index->words : 0;
    TcExploration e = {
        .x = {.terms = program->terms, .program = rules, .dynamic = needs.dynamic,
              .rule_masks = index->bits,
              .heads = {.length = scratch, .bits = head_scratch(scratch)},
              .how = *how, .budget = {.limit = how->budget}},
        .graph = {.keep_steps = true},
        .o = {.memory_ok = true}};
    if (e.x.heads.bits) {
        e.x.heads.prepared = true;
        e.x.heads.size = index->size;
        e.x.heads.words = index->words;
        e.x.heads.paths = index->paths;
        memcpy(e.x.heads.path, index->path, sizeof index->path);
        e.x.mask_words = index->length;
    }
    exploration_begin(&e, program, needs);
    if (!e.ended) {
        bool ok = true, finished = false;
        if (how->replay_steps) ok = replay_word(&e, &finished);
        else if (how->first && !how->shortest) {
            Exploration lane = {.x = &e.x, .o = &e.o, .path = &e.path};
            bool cyclic = false;
            uint32_t initial = e.graph.order ? e.graph.order[0] : 0;
            ok = run_depth_first(&e.graph, initial, explore_state, &lane, &finished, &cyclic);
            e.o.cyclic = cyclic;
        } else while (tc_exploration_visit(&e)) {}
        if (!e.ended) {
            e.o.states = e.graph.len;
            exploration_end(&e, ok, finished && !e.x.outstanding);
        }
        if (e.ok && !exploration_steps(&e, how)) exploration_end(&e, false, false);
    }
    *o = e.o;
    e.o = (TcOutcomes){0};
    tc_exploration_release(&e);
    return o;
}

/* The successors of one state, all at once: the step that can pause, without a
 * pause. With `inspecting`, the program's patterns read the atoms as data. */
static TcOutcomes *successors_from(TcProgram *program, const TcInterpretation *how,
                                   const TcTerm *atoms, size_t n, TcSpelling labels, bool inspecting) {
    if (!successor_input(program, atoms, n)) return NULL;
    if (tc_program_has_normals(program) && atoms)
        for (size_t i = 0; i < n; i++)
            if (!tc_ground(program->terms, atoms[i])) return NULL;
    TcOutcomes *o = malloc(sizeof *o);
    if (!o) return NULL;
    *o = (TcOutcomes){0};
    ProgramNeeds needs = {
        .scoped = program_bindings(program, atoms, n),
        .contextual = tc_program_has_contexts(program) || tc_program_needs_general_matching(program),
        .dynamic = tc_dynamic_program(program, atoms, n)};
    TcDecision ready = program_ready(program, how, &needs);
    if (ready == TC_DECIDED_NO_MEMORY) return o;   /* memory_ok is false */
    if (ready != TC_DECIDED_ADMITTED) { free(o); return NULL; }
    TcExploration e = {
        .x = {.terms = program->terms, .program = program_view(program), .dynamic = needs.dynamic,
              .rule_masks = no_rule_masks, .inspecting = inspecting,
              .how = *how, .budget = {.limit = how->budget}},
        .o = {.memory_ok = true}};
    successor_begin(&e, needs, atoms, n, labels);
    while (tc_exploration_visit(&e)) {}
    *o = e.o;
    e.o = (TcOutcomes){0};
    tc_exploration_release(&e);
    return o;
}

TcOutcomes *tc_successors(TcProgram *program, const TcInterpretation *how,
                          const TcTerm *atoms, size_t n) {
    return successors_from(program, how, atoms, n, atoms == program->atom ? program->spellings : 0, false);
}

/* A read observes an occurrence as data. Only its supplied pattern may
 * produce the match, even if the occurrence could fire on its own. */
TcOutcomes *tc_probe_atom(TcProgram *reader, const TcInterpretation *how, TcTerm atom) {
    return successors_from(reader, how, &atom, 1, 0, true);
}

TcOutcomes *tc_successors_of(TcProgram *program, const TcInterpretation *how, const TcProgram *state) {
    if (program->terms != state->terms) return NULL;
    return successors_from(program, how, state->atom, state->atoms, state->spellings, false);
}

int tc_quiescent(TcProgram *program, const TcInterpretation *how,
                 const TcTerm *atoms, size_t n) {
    TcOutcomes *o = tc_successors(program, how, atoms, n);
    if (!o) return -1;
    if (!o->memory_ok || !o->finished) { tc_outcomes_free(o); return -1; }
    int quiescent = o->outcomes == 0;   /* an ambiguous state of unique has no step either */
    tc_outcomes_free(o);
    return quiescent;
}

TcTerm *tc_canonical_key(TcTerms *terms, const TcTerm *atoms, size_t n, TcStore store,
                         size_t *count) {
    for (size_t i = 0; i < n; i++)
        if (!state_term_ok(terms, atoms[i])) return NULL;
    TcTerm *key = malloc((n ? n : 1) * sizeof *key);
    uint32_t m = (uint32_t)n;
    bool ground;
    if (!key) return NULL;
    if (n) memcpy(key, atoms, n * sizeof *key);
    if (!canonical_form(terms, key, &m, store, &ground, NULL, NULL) || terms->failed) { free(key); return NULL; }
    *count = m;
    return key;
}

/* ---- A firing decided over a host's store ---------------------------------- */

static TcDecision store_decision(TcStoreStatus s) {
    if (s == TC_STORE_INTERRUPTED) return TC_DECIDED_INTERRUPTED;
    if (s == TC_STORE_NO_MEMORY) return TC_DECIDED_NO_MEMORY;
    return TC_DECIDED_INVALIDATED;
}

static TcDecision commit_decision(TcCommitStatus c) {
    switch (c) {
    case TC_COMMIT_DONE: return TC_DECIDED_ADMITTED;
    case TC_COMMIT_REFUSED: return TC_DECIDED_STORE_REFUSED;
    case TC_COMMIT_HOST_ERROR: return TC_DECIDED_HOST_ERROR;
    case TC_COMMIT_INTERRUPTED: return TC_DECIDED_INTERRUPTED;
    default: return TC_DECIDED_NO_MEMORY;
    }
}

/* Enabled (Core's Firing.Shapes): the takes are distinct occurrences, and a
 * read is never a taken one.  Two reads may share an occurrence. */
static bool selection_enabled(const TcOccurrence *selected, uint32_t takes, size_t total) {
    for (uint32_t i = 0; i < takes; i++)
        for (size_t j = i + 1; j < total; j++)
            if (selected[i] == selected[j]) return false;
    return true;
}

static TcDecision import_occurrence(Explorer *x, TcOccurrence occurrence, TcTerm *out) {
    if (!store_spend(x)) return store_decision(x->store_status);
    TcTerm atom = 0;
    TcStoreStatus (*import_atom)(void *, TcDecideScope *, TcTerms *, TcOccurrence, TcTerm *) =
        x->store.import;
    if (!import_atom) return TC_DECIDED_INVALIDATED;
    const void *store = x->store.store;
    TcTerms *terms = x->terms;
    TcStoreStatus status;
    {
        TcDecideScope scope = {x};
        status = import_atom((void *)store, &scope, terms, occurrence, &atom);
    }
    if (status != TC_STORE_READY) return store_decision(status);
    *out = atom;
    return TC_DECIDED_ADMITTED;
}

static TcDecision find_ports(Explorer *x, const TcStoredRule *r, TcOccurrence *selected,
                             TcFindCursor *search, size_t fixed);

/* The match itself: the selected atoms imported and unified with the rule's
 * patterns, then the protocol tc_fire, whose admit hook commits through the
 * store (tc_fire_admit). */
static TcDecision decide_match(Explorer *x, uint32_t rule,
                               const TcOccurrence *selected, size_t nselected) {
    TcStoredRule r = rule_at(&x->program, rule);
    size_t total = (size_t)r.takes + r.reads;
    if (nselected != total) return TC_DECIDED_DECLINED;
    if (total) {
        if (!selected || !selection_enabled(selected, r.takes, total))
            return TC_DECIDED_DECLINED;
    }
    if (!frame(x, 0, &r)) return TC_DECIDED_NO_MEMORY;
    if ((r.selects && selected) || r.tell_choices) {
        /* The caller fixed the occurrences, but their decompositions
         * still have to be searched together with the later ports. */
        TcOccurrence *choice = calloc(total ? total : 1, sizeof *choice);
        if (!choice) return TC_DECIDED_NO_MEMORY;
        if (total && selected) memcpy(choice, selected, total * sizeof *choice);
        TcFindCursor search = tc_find_start(total);
        TcDecision d = find_ports(x, &r, choice, &search, total);
        free(choice);
        if (d != TC_DECIDED_ADMITTED) return d;
        if (!store_admit_selected(x, rule, &r, selected))
            return x->solver.incomplete ? TC_DECIDED_INTERRUPTED : TC_DECIDED_NO_MEMORY;
        return commit_decision(x->commit);
    }
    if (total) {
      if (!selected) return TC_DECIDED_DECLINED;
      for (uint32_t k = 0; k < total; k++) {
        TcTerm atom = 0;
        TcDecision imported = import_occurrence(x, selected[k], &atom);
        if (imported != TC_DECIDED_ADMITTED) return imported;
        if ((r.self == k + 1 && atom != pattern_at(&x->program, &r, k)) ||
            !compatible_call(x, r.argument_sorts, k, atom) ||
            !unify(x, pattern_at(&x->program, &r, k), 0, atom, 0)) {
            if (x->solver.incomplete) return TC_DECIDED_INTERRUPTED;
            return x->solver.failed || x->terms->failed ? TC_DECIDED_NO_MEMORY : TC_DECIDED_DECLINED;
        }
      }
    }
    x->fire = r;
    x->fire_rule = rule;
    tc_fire_outcome out = tc_fire(x);
    if (x->solver.incomplete) return TC_DECIDED_INTERRUPTED;
    if (x->store_status != TC_STORE_READY) return store_decision(x->store_status);
    if (out == tc_fire_answered) return commit_decision(x->commit);
    if (out == tc_fire_declined)
        return x->solver.failed || x->terms->failed ? TC_DECIDED_NO_MEMORY : TC_DECIDED_DECLINED;
    return TC_DECIDED_NO_MEMORY;
}

TcDecision tc_decide(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                     const TcStoreOps *ops, const TcOccurrence *selected, size_t nselected,
                     TcTerms *t, const TcTerm **made, size_t *nmade) {
    *made = NULL;
    *nmade = 0;
    if (!p || !how || !ops || !t || p->terms != t || rule >= p->rules || (nselected && !selected))
        return TC_DECIDED_DECLINED;
    if (!ops->open || !ops->next || !ops->close || !ops->import || !ops->commit)
        return TC_DECIDED_DECLINED;
    if (tc_program_has_normals(p)) {
        TcDecision nst = tc_program_check_normals(p, how->store, NULL, 0);
        if (nst != TC_DECIDED_ADMITTED) return nst;
    }
    TcInterpretation one = *how;
    one.step = TC_STEP_ONE;                       /* one decision, one match */
    one.backend = TC_BACKEND_C;
    Explorer x = {.rule_masks = no_rule_masks, .terms = t, .program = program_view(p),
                  .how = one, .budget = {.limit = one.budget}};
    if (!explorer_start(&x)) { explorer_pop_norms(&x); explorer_free(&x); return TC_DECIDED_NO_MEMORY; }
    x.store = *ops;
    x.has_store = true;
    x.selected = selected;
    x.store_status = TC_STORE_READY;
    x.commit = TC_COMMIT_NO_MEMORY;
    x.terms->decided_len = 0;
    TcDecision d = decide_match(&x, rule, selected, nselected);
    explorer_pop_norms(&x);
    if (d == TC_DECIDED_ADMITTED) {
        const TcTerm *decided = x.terms->decided;
        size_t decided_len = x.terms->decided_len;
        explorer_free(&x);                       /* T's table back, decided atoms with it */
        *made = decided;
        *nmade = decided_len;
        return d;
    }
    explorer_free(&x);
    return d;
}

/* Every pinned cursor lives in the call that borrowed it from the store.
 * A failed branch restores the solver before the next row. After success
 * the bindings survive until the store sees the selection. */
static TcDecision find_rows(Explorer *x, const TcStoredRule *r, TcOccurrence *selected,
                            TcFindCursor *search, size_t fixed, TcTerm pattern, void *view) {
    size_t leg = search->at;
    bool pinned = leg < fixed;
    tc_find_reply(search, true);
    TcDecision result = TC_DECIDED_DECLINED;
    Mark before = mark(&x->solver);
    bool fetched = false, more = false;
    TcCollectionSearch choices = {0};
    TcTerm atom = 0;
    while (search->action != TC_FIND_CLOSE) {
        if (search->action == TC_FIND_FETCH) {
            TcStoreStatus item = fetched ? TC_STORE_END : TC_STORE_READY;
            if (!pinned) {
                TcStoreStatus (*next)(void *, TcOccurrence *) = x->store.next;
                if (!next) { result = TC_DECIDED_INVALIDATED; break; }
                TcOccurrence at = 0;
                item = next(view, &at);
                if (item == TC_STORE_READY) selected[leg] = at;
            }
            if (item == TC_STORE_END) { tc_find_reply(search, false); continue; }
            if (item != TC_STORE_READY) { result = store_decision(item); break; }
            fetched = true;
            tc_find_reply(search, true);
        } else if (search->action == TC_FIND_SOLVE) {
            if (!more) {
                bool usable = true;
                for (size_t i = 0; i < leg && i < r->takes; ++i)
                    if (selected[i] == selected[leg]) { usable = false; break; }
                if (!usable) { tc_find_reply(search, false); continue; }
                result = import_occurrence(x, selected[leg], &atom);
                if (result != TC_DECIDED_ADMITTED) break;
            }
            TcTerm subject = atom;
            if (r->selects) {
                result = member_view(x, &choices, false, pattern, atom, &subject);
                more = result == TC_DECIDED_ADMITTED;
                if (!more) {
                    if (result != TC_DECIDED_DECLINED) break;
                    /* Reuse the choice buffer for the next row. */
                    choices.length = 0;
                    choices.advance = false;
                    tc_find_reply(search, false);
                    continue;
                }
            }
            bool matched = unify(x, pattern, 0, subject, 0);
            if (x->solver.incomplete) { result = TC_DECIDED_INTERRUPTED; break; }
            if (x->solver.failed || x->terms->failed) { result = TC_DECIDED_NO_MEMORY; break; }
            result = TC_DECIDED_DECLINED;
            tc_find_reply(search, matched);
        } else if (search->action == TC_FIND_RESTORE) {
            undo(&x->solver, before);
            tc_find_reply(search, more);
        } else {
            result = find_ports(x, r, selected, search, fixed);
            if (result != TC_DECIDED_DECLINED) break;
        }
    }
    if (search->action == TC_FIND_CLOSE) tc_find_reply(search, false);
    tc_collection_search_free(&choices);
    return result;
}

static TcDecision find_ports(Explorer *x, const TcStoredRule *r, TcOccurrence *selected,
                             TcFindCursor *search, size_t fixed) {
    if (search->action == TC_FIND_CHECK) {
        TcDecision d = tell_trials(x, 0, r, selected, NULL);
        tc_find_reply(search, d == TC_DECIDED_ADMITTED);
        return d;
    }
    size_t leg = search->at;
    TcTerm pattern = pattern_at(&x->program, r, (uint32_t)leg);
    if (leg < fixed) return find_rows(x, r, selected, search, fixed, pattern, NULL);
    TcStoreStatus (*open)(void *, const TcTerms *, TcTerm, void **) = x->store.open;
    void (*close)(void *) = x->store.close;
    if (!open || !x->store.next || !close) return TC_DECIDED_INVALIDATED;
    TcTerm probe = r->selects ? tc_unknown(x->terms, x->solver.unknowns) :
                               resolve(x->terms, &x->solver, pattern, 0);
    if (!probe || x->solver.failed || x->terms->failed) return TC_DECIDED_NO_MEMORY;
    void *view = NULL;
    TcStoreStatus status = open(x->store.store, x->terms, probe, &view);
    if (status != TC_STORE_READY) return store_decision(status);
    TcDecision result = find_rows(x, r, selected, search, fixed, pattern, view);
    close(view);
    return result;
}

static TcDecision find_ready(Explorer *x, const TcStoredRule *r, TcOccurrence *selected,
                             bool fixed, TcOccurrence first) {
    if (!frame(x, 0, r)) return TC_DECIDED_NO_MEMORY;
    TcFindCursor search = tc_find_start((size_t)r->takes + r->reads);
    if (fixed) selected[0] = first;
    return find_ports(x, r, selected, &search, fixed ? 1 : 0);
}

static void write_match_witness(FILE *trace, const TcStoredRule *r, const Solver *solver,
                                const TcOccurrence *selected) {
    uint64_t counts[] = {r->takes, r->reads, r->locals, solver->unknowns};
    (void)fwrite(counts, sizeof *counts, sizeof counts / sizeof *counts, trace);
    (void)fwrite(selected, sizeof *selected, (size_t)r->takes + r->reads, trace);
    if (r->locals && solver->local)
        (void)fwrite(solver->local, sizeof *solver->local, r->locals, trace);
    if (solver->unknowns && solver->unknown)
        (void)fwrite(solver->unknown, sizeof *solver->unknown, solver->unknowns, trace);
}

static TcDecision find_firing(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                              const TcStoreOps *ops, const TcOccurrence *first,
                              TcOccurrence *selection, size_t count, FILE *trace) {
    if (!p || !how || !ops || rule >= p->rules ||
        !ops->open || !ops->next || !ops->close || !ops->import || !ops->commit)
        return TC_DECIDED_DECLINED;
    if (tc_program_has_normals(p)) {
        TcDecision nst = tc_program_check_normals(p, how->store, NULL, 0);
        if (nst != TC_DECIDED_ADMITTED) return nst;
    }
    TcInterpretation one = *how;
    one.step = TC_STEP_ONE;
    one.backend = TC_BACKEND_C;
    Explorer x = {.rule_masks = no_rule_masks, .terms = p->terms, .program = program_view(p), .how = one,
                  .budget = {.limit = one.budget}, .has_store = true,
                  .store_status = TC_STORE_READY, .commit = TC_COMMIT_NO_MEMORY};
    x.store = *ops;
    if (!explorer_start(&x)) { explorer_pop_norms(&x); explorer_free(&x); return TC_DECIDED_NO_MEMORY; }
    TcStoredRule r = rule_at(&x.program, rule);
    size_t total = (size_t)r.takes + r.reads;
    if ((first && !total) || count != total) {
        explorer_pop_norms(&x);
        explorer_free(&x);
        return first && !total ? TC_DECIDED_DECLINED : TC_DECIDED_INVALIDATED;
    }
    TcOccurrence *selected = selection;
    x.terms->decided_len = 0;
    TcDecision result = find_ready(&x, &r, selected, first != NULL, first ? *first : 0);
    if (result == TC_DECIDED_ADMITTED)
        result = store_admit_selected(&x, rule, &r, selected) ?
            commit_decision(x.commit) : TC_DECIDED_NO_MEMORY;
    if (trace && result == TC_DECIDED_ADMITTED)
        write_match_witness(trace, &r, &x.solver, selected);
    explorer_pop_norms(&x);
    explorer_free(&x);
    return result;
}

TcDecision tc_find_firing_selected(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                                   const TcStoreOps *ops, const TcOccurrence *first,
                                   TcOccurrence *selected, size_t count) {
    if (!selected) return TC_DECIDED_INVALIDATED;
    return find_firing(p, rule, how, ops, first, selected, count, NULL);
}

TcDecision tc_find_firing_traced(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                                 const TcStoreOps *ops, const TcOccurrence *first, FILE *trace) {
    if (!p || rule >= p->rules) return TC_DECIDED_DECLINED;
    ProgramView program = program_view(p);
    TcStoredRule r = rule_at(&program, rule);
    size_t count = (size_t)r.takes + r.reads;
    TcOccurrence *selected = calloc(count ? count : 1, sizeof *selected);
    if (!selected) return TC_DECIDED_NO_MEMORY;
    TcDecision result = find_firing(p, rule, how, ops, first, selected, count, trace);
    free(selected);
    return result;
}

TcDecision tc_find_firing(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                          const TcStoreOps *ops, const TcOccurrence *first) {
    return tc_find_firing_traced(p, rule, how, ops, first, NULL);
}

/* What the left side of a law leaves open in its sort has its value from the sort of the place, before the first
 * premise asks with it. The sort of the finished instance is compared with that of the place in any case, so where
 * the solver cannot decide this match, the variables stay open for the premises. */
static TcDecision match_place(Explorer *x, const TcStoredRule *r, TcTerm place) {
    TcTerm open = resolve(x->terms, &x->solver, r->sort, 0);
    TcTerm view = !open || tc_ground(x->terms, open) ? open : tc_sort_view(x->terms, place, open, TC_NULLARY_APPLIED);
    if (!view || x->solver.failed || x->terms->failed) return TC_DECIDED_NO_MEMORY;
    if (view == open) return TC_DECIDED_ADMITTED;
    Mark before = mark(&x->solver);
    if (unify(x, r->sort, 0, view, 0)) return TC_DECIDED_ADMITTED;
    if (x->solver.failed || x->terms->failed) return TC_DECIDED_NO_MEMORY;
    if (!x->solver.incomplete) return TC_DECIDED_DECLINED;
    /* Without work left nothing was found out, and the premises can find out nothing either. */
    if (x->budget.spent >= x->budget.limit) return TC_DECIDED_INTERRUPTED;
    undo(&x->solver, before);
    x->solver.incomplete = false;
    return TC_DECIDED_ADMITTED;
}

/* ---- Every firing of a rule over a host's store ----------------------------
 * The search of tc_find_firing, gone on after each admitted selection: each
 * is committed through the host when met, and the bindings it made are
 * undone before the next atom is tried.  A step is one match and a state is a
 * bag of terms, so at each pattern one copy of each atom term is tried: the
 * first of the copies a cursor lists one after another (plan_probe does the
 * same over the explorer's own views).  A host that lists an atom's copies
 * apart has its selections met more than once, each with the same result. */

/* What a firing kept at a premise needs in order to go on: the values of its
 * locals and unknowns, after a word of flags and the number of unknowns. */
enum { KEPT_BINDING_FREE = 1, KEPT_OPEN_VALUES = 2, KEPT_SHORT_VALUES = 4, KEPT_UNFIXED = 8 };

static bool keep_values(Explorer *x, const TcStoredRule *r) {
    uint32_t flags = (x->program.binding_free ? KEPT_BINDING_FREE : 0u) | (x->solver.open_values ? KEPT_OPEN_VALUES : 0u) |
                     (x->solver.short_values ? KEPT_SHORT_VALUES : 0u) | (x->solver.unfixed ? KEPT_UNFIXED : 0u);
    x->listed_len = 0;
    bool ok = tc_push_u32(realloc, &x->listed, &x->listed_len, &x->listed_cap, flags) &&
              tc_push_u32(realloc, &x->listed, &x->listed_len, &x->listed_cap, x->solver.unknowns);
    for (uint32_t i = 0; ok && i < r->locals; ++i)
        ok = tc_push_u32(realloc, &x->listed, &x->listed_len, &x->listed_cap, local_at(&x->solver, i));
    for (uint32_t i = 0; ok && i < x->solver.unknowns; ++i)
        ok = tc_push_u32(realloc, &x->listed, &x->listed_len, &x->listed_cap, unknown_at(&x->solver, i));
    return ok && tc_keep_firing(&x->store, x->listed, x->listed_len);
}

static bool restore_values(Explorer *x, const TcStoredRule *r, const uint32_t *value, size_t values) {
    if (values < 2 || values - 2 < r->locals || values - 2 - r->locals != value[1] ||
        !reserve(&x->solver.unknown, &x->solver.unknown_cap, (size_t)value[1] + 1)) return false;
    x->program.binding_free = (value[0] & KEPT_BINDING_FREE) != 0;
    x->solver.open_values = (value[0] & KEPT_OPEN_VALUES) != 0;
    x->solver.short_values = (value[0] & KEPT_SHORT_VALUES) != 0;
    x->solver.unfixed = (value[0] & KEPT_UNFIXED) != 0;
    x->solver.unknowns = value[1];
    for (uint32_t i = 0; i < r->locals; ++i) x->solver.local[i] = value[2 + (size_t)i];
    for (uint32_t i = 0; i < x->solver.unknowns; ++i) x->solver.unknown[i] = value[2 + (size_t)r->locals + i];
    return true;
}

static TcDecision firings_selection(Explorer *x, uint32_t rule_idx, const TcStoredRule *r, TcOccurrence *selected,
                                    uint32_t leg, bool premises, uint64_t *count) {
    if (x->solver.incomplete) return TC_DECIDED_INTERRUPTED;
    if (leg == r->takes && x->image && x->image->place) {
        TcDecision fits = match_place(x, r, x->image->place);
        if (fits != TC_DECIDED_ADMITTED) return fits;
    }
    if (leg == r->takes + r->reads) return tell_trials(x, rule_idx, r, selected, count);
    TcTerm pattern = pattern_at(&x->program, r, leg);
    TcStoreStatus (*open)(void *, const TcTerms *, TcTerm, void **) = x->store.open;
    TcStoreStatus (*next)(void *, TcOccurrence *) = x->store.next;
    void (*close)(void *) = x->store.close;
    TcStoreStatus (*import_atom)(void *, TcDecideScope *, TcTerms *, TcOccurrence, TcTerm *) =
        x->store.import;
    uint64_t (*copies)(void *, TcOccurrence) = x->store.copies;
    if (!open || !next || !close || !import_atom) return TC_DECIDED_INVALIDATED;
    TcTerm probe = r->selects ? tc_unknown(x->terms, x->solver.unknowns) : resolve(x->terms, &x->solver, pattern, 0);
    if (!probe || x->solver.failed || x->terms->failed) return TC_DECIDED_NO_MEMORY;
    void *cursor = NULL;
    bool read_premise = premises && leg >= r->takes;
    uint32_t index = read_premise ? leg - r->takes : 0;
    /* A later obligation can suggest an instance of a parameter shared
     * with this one. It is still checked in its original position. */
    TcTerm later = 0;
    if (read_premise && !tc_ground(x->terms, probe) && index + 1 < r->reads) {
        size_t start = x->solver.build_len;
        for (uint32_t j = index + 1; j < r->reads; ++j) {
            TcTerm form = resolve(x->terms, &x->solver, pattern_at(&x->program, r, r->takes + j), 0);
            if (!form || !build_push(&x->solver, form)) return TC_DECIDED_NO_MEMORY;
        }
        later = build_make(x->terms, &x->solver, start);
        if (!later) return TC_DECIDED_NO_MEMORY;
    }
    uint64_t remaining = x->budget.limit - x->budget.spent;
    bool keeps_bindings = false;
    TcStoreStatus status = tc_open_firing_cursor(&x->store, x->terms, probe, read_premise, index,
                                                 &cursor, &remaining, &keeps_bindings, later);
    x->budget.spent = x->budget.limit - remaining;
    if (read_premise && tc_firing_kept(&x->store) && !keep_values(x, r)) {
        if (status == TC_STORE_READY) close(cursor);
        return TC_DECIDED_NO_MEMORY;
    }
    if (read_premise && status == TC_STORE_END) return TC_DECIDED_DECLINED;
    if (status != TC_STORE_READY) return store_decision(status);
    TcDecision result = TC_DECIDED_DECLINED;
    TcTerm tried = 0;   /* the atom term last tried at this pattern */
    bool undecided = false;
    for (;;) {
        TcOccurrence at = 0;
        status = next(cursor, &at);
        if (status == TC_STORE_END) break;
        if (status != TC_STORE_READY) { result = store_decision(status); break; }
        uint64_t held = 0;   /* the copies of the atom the takes before this pattern hold */
        for (uint32_t i = 0; i < leg && i < r->takes; i++) held += selected[i] == at;
        if (held && held >= (copies ? copies((void *)x->store.store, at) : 1)) continue;   /* none left */
        if (!store_spend(x)) { result = store_decision(x->store_status); break; }
        Mark before = mark(&x->solver);
        TcTerm atom = 0;
        const void *store = x->store.store;
        TcTerms *terms = x->terms;
        {
            TcDecideScope scope = {x};
            status = import_atom((void *)store, &scope, terms, at, &atom);
        }
        if (status != TC_STORE_READY) { undo(&x->solver, before); result = store_decision(status); break; }
        if ((r->self == leg + 1 && atom != pattern) ||
            (atom == tried && !(read_premise && x->program.proof_alternatives))) {
            undo(&x->solver, before);
            continue;
        }
        tried = atom;
        if (!compatible_call(x, r->argument_sorts, leg, atom)) {
            result = TC_DECIDED_DECLINED;
        } else if (r->selects && r->self != leg + 1 && !keeps_bindings) {
            TcCollectionSearch search = {0};
            TcTerm view = 0;
            selected[leg] = at;
            if (x->pick) pick_put(x, leg, occurrence(atom, (uint32_t)held));
            while ((result = member_view(x, &search, false, pattern, atom, &view)) == TC_DECIDED_ADMITTED) {
                Mark trial = mark(&x->solver);
                result = TC_DECIDED_DECLINED;
                if (unify(x, pattern, 0, view, 0))
                    result = firings_selection(x, rule_idx, r, selected, leg + 1, premises, count);
                else if (x->solver.incomplete) result = TC_DECIDED_INTERRUPTED;
                else if (x->solver.failed || x->terms->failed) result = TC_DECIDED_NO_MEMORY;
                undo(&x->solver, trial);
                if (result != TC_DECIDED_DECLINED) break;
            }
            tc_collection_search_free(&search);
        } else if (keeps_bindings || unify(x, pattern, 0, atom, 0)) {
            selected[leg] = at;
            if (x->pick) pick_put(x, leg, occurrence(atom, (uint32_t)held));
            result = firings_selection(x, rule_idx, r, selected, leg + 1, premises, count);
        } else if (x->solver.incomplete) {
            result = TC_DECIDED_INTERRUPTED;
        } else if (x->solver.failed || x->terms->failed) {
            result = TC_DECIDED_NO_MEMORY;
        }
        if (x->solver.incomplete) result = TC_DECIDED_INTERRUPTED;
        else if (x->solver.failed || x->terms->failed) result = TC_DECIDED_NO_MEMORY;
        undo(&x->solver, before);
        /* An answer that is left undecided says nothing about the others,
         * whichever of them came first. */
        bool independent = !premises && x->image && x->image->branching && x->how.step == TC_STEP_ONE;
        if ((read_premise || independent) && result == TC_DECIDED_INTERRUPTED &&
            x->budget.spent < x->budget.limit) {
            x->solver.incomplete = x->solver.unresolved = false;
            undecided = true;
            result = TC_DECIDED_DECLINED;
        }
        if (result != TC_DECIDED_DECLINED) break;
    }
    close(cursor);
    return undecided && result == TC_DECIDED_DECLINED ? TC_DECIDED_INTERRUPTED : result;
}

static TcDecision common_in(Explorer *x, TcTerm input, uint32_t caller_locals,
                            TcTerm pattern, uint32_t rule_locals, TcTerm *result) {
    TcStoredRule joint = {.locals = caller_locals + rule_locals};
    TcDecision status = TC_DECIDED_NO_MEMORY;
    /* A caller can have unresolved unknowns from an earlier match.
     * Fresh variables for the rule start beyond all of those. */
    uint32_t unknowns = max_unknown(x->terms, input);
    if (frame(x, 0, &joint) && reserve_unknowns(&x->solver, unknowns) && x->solver.unknown) {
        memset(x->solver.unknown, 0, unknowns * sizeof(*x->solver.unknown));
        if (unify_scoped(x->terms, &x->solver, &x->budget, input, 0, pattern, caller_locals)) {
            TcTerm value = resolve(x->terms, &x->solver, input, 0);
            if (value) {
                if (tc_ground(x->terms, value)) { *result = value; status = TC_DECIDED_ADMITTED; }
                else status = TC_DECIDED_INTERRUPTED;
            }
        } else if (!x->solver.failed && !x->terms->failed) {
            status = x->solver.incomplete ? TC_DECIDED_INTERRUPTED : TC_DECIDED_DECLINED;
        }
    }
    return status;
}

TcDecision tc_common_input(TcTerms *terms, TcTerm input, uint32_t caller_locals,
                           TcTerm pattern, uint32_t rule_locals, TcTerm *result, uint64_t *remaining) {
    *result = 0;
    if (!*remaining || caller_locals > UINT32_MAX - rule_locals) return TC_DECIDED_INTERRUPTED;
    Explorer x = {.rule_masks = no_rule_masks, .terms = terms, .budget = {.limit = *remaining}};
    TcDecision status = common_in(&x, input, caller_locals, pattern, rule_locals, result);
    *remaining = x.budget.limit - x.budget.spent;
    explorer_free(&x);
    return status;
}

static TcDecision suggested_in(Explorer *x, TcTerm input, TcKind kind, uint32_t locals,
                               TcTerm values, uint32_t width, const TcTerm *stream, uint64_t index,
                               TcTerm *result) {
    bool *used = calloc(locals ? locals : 1, sizeof(*used));
    if (!used) return TC_DECIDED_NO_MEMORY;
    TcStoredRule request = {.locals = locals};
    TcDecision status = TC_DECIDED_NO_MEMORY;
    if (!slots_in(x->terms, input, kind, used, locals, true)) status = TC_DECIDED_INTERRUPTED;
    else if (kind == TC_LOCAL ? frame(x, 0, &request) : reserve_unknowns(&x->solver, locals)) {
        if (kind == TC_UNKNOWN) memset(x->solver.unknown, 0, locals * sizeof(*x->solver.unknown));
        uint32_t left = 0;
        for (uint32_t slot = 0; slot < locals; ++slot) left += used[slot];
        /* Enumerate a finite author's list by mixed radix and an open
         * stream by diagonals. Both supply each used slot exactly once. */
        for (uint32_t slot = 0; slot < locals; ++slot) {
            if (!used[slot]) continue;
            --left;
            TcTerm choice;
            if (stream) {
                choice = stream[left ? tc_split_rank(&index) : index];
                if (!left) index = 0;
                if (!choice) { status = TC_DECIDED_DECLINED; break; }
            } else {
                choice = tc_item(x->terms, values, 1 + (uint32_t)(index % (width - 1)));
                index /= width - 1;
            }
            if (!assign(&x->solver, kind == TC_LOCAL, slot, choice)) break;
        }
        if (x->solver.failed) status = TC_DECIDED_NO_MEMORY;
        else if (index || status == TC_DECIDED_DECLINED) status = TC_DECIDED_DECLINED;
        else {
            *result = resolve(x->terms, &x->solver, input, 0);
            status = *result ? TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
        }
    }
    free(used);
    return status;
}

TcDecision tc_suggested_input(TcTerms *terms, TcTerm input, uint32_t locals,
                              TcTerm values, uint64_t index, TcTerm *result, uint64_t *remaining) {
    *result = 0;
    uint32_t width = tc_length(terms, values);
    if (width < 2 || !tc_ground(terms, values)) return TC_DECIDED_DECLINED;
    if (!*remaining) return TC_DECIDED_INTERRUPTED;
    --*remaining;
    Explorer x = {.rule_masks = no_rule_masks, .terms = terms};
    TcDecision status = suggested_in(&x, input, TC_LOCAL, locals, values, width, NULL, index, result);
    explorer_free(&x);
    return status;
}

TcDecision tc_diagonal_input(TcTerms *terms, TcTerm input, TcKind kind, uint32_t locals,
                             const TcTerm *values,
                             uint64_t rank, TcTerm *result, uint64_t *remaining) {
    *result = 0;
    if (!*remaining) return TC_DECIDED_INTERRUPTED;
    --*remaining;
    if (kind == TC_UNKNOWN) locals = max_unknown(terms, input);
    Explorer x = {.rule_masks = no_rule_masks, .terms = terms};
    TcDecision status = suggested_in(&x, input, kind, locals, 0, 0, values, rank, result);
    explorer_free(&x);
    return status;
}

static TcDecision firings_ready(Explorer *x, uint32_t rule_idx, const TcStoredRule *r, TcOccurrence *selected,
                                bool premises, uint64_t *count) {
    if (!frame(x, 0, r)) return TC_DECIDED_NO_MEMORY;
    if (x->image && x->terms->spelling && !ensure_pick(x, (size_t)r->takes + r->reads + 1))
        return TC_DECIDED_NO_MEMORY;
    return firings_selection(x, rule_idx, r, selected, 0, premises, count);
}

/* The patterns before the premise had their turn. Say what they met, so that
 * a later refusal and the names of the result see all of them. */
static TcDecision firings_from(Explorer *x, uint32_t rule_idx, const TcStoredRule *r, TcOccurrence *selected,
                               TcFiringPoint from, uint64_t *count) {
    if (from.leg < r->takes || from.leg >= r->takes + r->reads || !from.met) return TC_DECIDED_DECLINED;
    if (!frame(x, 0, r) || !restore_values(x, r, from.value, from.values)) return TC_DECIDED_NO_MEMORY;
    if (x->image && x->terms->spelling && !ensure_pick(x, (size_t)r->takes + r->reads + 1))
        return TC_DECIDED_NO_MEMORY;
    Solver *s = &x->solver;
    for (uint32_t i = 0; i < from.leg; ++i) {
        TcMetAtom met = from.met[i];
        selected[i] = met.at;
        if (x->pick) pick_put(x, i, occurrence(met.atom, 0));
        if (!met.matched) continue;
        if (!tc_push_u32(realloc, &s->asked, &s->asked_len, &s->asked_cap, pattern_at(&x->program, r, i)) ||
            !tc_push_u32(realloc, &s->asked, &s->asked_len, &s->asked_cap, 0) ||
            !tc_push_u32(realloc, &s->asked, &s->asked_len, &s->asked_cap, met.atom) ||
            !tc_push_u32(realloc, &s->asked, &s->asked_len, &s->asked_cap, 0)) return TC_DECIDED_NO_MEMORY;
    }
    return firings_selection(x, rule_idx, r, selected, from.leg, true, count);
}

static TcDecision find_firings(TcTerms *terms, const ProgramView *program, uint32_t rule,
                               const TcInterpretation *how, const TcStoreOps *ops,
                               bool premises, TcFiringPoint from, uint64_t *count, uint64_t *remaining,
                               TcFiringImage *image) {
    if (!count) return TC_DECIDED_DECLINED;
    *count = 0;
    if (!program || !how || !ops || rule >= program->rules ||
        !ops->open || !ops->next || !ops->close || !ops->import || !ops->commit)
        return TC_DECIDED_DECLINED;
    TcInterpretation one = *how;
    one.step = TC_STEP_ONE;
    one.backend = TC_BACKEND_C;
    if (remaining && *remaining < one.budget) one.budget = *remaining;
    Explorer x = {.rule_masks = no_rule_masks, .terms = terms, .program = *program, .how = one,
                  .budget = {.limit = one.budget}, .has_store = true, .image = image,
                  .store_status = TC_STORE_READY, .commit = TC_COMMIT_NO_MEMORY};
    x.store = *ops;
    if (!explorer_start(&x)) { explorer_pop_norms(&x); explorer_free(&x); return TC_DECIDED_NO_MEMORY; }
    TcStoredRule r = rule_at(&x.program, rule);
    if (r.same != rule) { explorer_pop_norms(&x); explorer_free(&x); return TC_DECIDED_DECLINED; }   /* that rule again: its firings are met there */
    size_t total = (size_t)r.takes + r.reads;
    TcOccurrence *selected = calloc(total ? total : 1, sizeof *selected);
    if (!selected) { explorer_pop_norms(&x); explorer_free(&x); return TC_DECIDED_NO_MEMORY; }
    x.terms->decided_len = 0;
    TcDecision result = from.leg ? firings_from(&x, rule, &r, selected, from, count) :
        firings_ready(&x, rule, &r, selected, premises, count);
    if (result == TC_DECIDED_DECLINED && *count) result = TC_DECIDED_ADMITTED;
    if (remaining) *remaining -= x.budget.spent;
    free(selected);
    explorer_pop_norms(&x);
    explorer_free(&x);
    return result;
}

TcDecision tc_find_firings_in_view(TcTerms *terms, const ProgramView *program, uint32_t rule,
                                   const TcInterpretation *how, const TcStoreOps *ops,
                                   bool premises, uint64_t *count, uint64_t *remaining,
                                   TcFiringImage *image) {
    uint32_t value[1] = {0};
    TcMetAtom met[1] = {0};
    TcFiringPoint start = {.value = value, .met = met};
    return find_firings(terms, program, rule, how, ops, premises, start, count, remaining, image);
}

TcDecision tc_continue_firing(TcTerms *terms, const ProgramView *program, uint32_t rule,
                              const TcInterpretation *how, const TcStoreOps *ops, TcFiringPoint from,
                              uint64_t *count, uint64_t *remaining, TcFiringImage *image) {
    return find_firings(terms, program, rule, how, ops, true, from, count, remaining, image);
}

TcDecision tc_find_firings_budgeted(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                                    const TcStoreOps *ops, uint64_t *count, uint64_t *remaining) {
    if (!p) {
        if (count) *count = 0;
        return TC_DECIDED_DECLINED;
    }
    if (how && tc_program_has_normals(p)) {
        TcDecision nst = tc_program_check_normals(p, how->store, NULL, 0);
        if (nst != TC_DECIDED_ADMITTED) { if (count) *count = 0; return nst; }
    }
    ProgramView program = program_view(p);
    return tc_find_firings_in_view(p->terms, &program, rule, how, ops, false, count, remaining, NULL);
}

TcDecision tc_contract_at(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                          TcTerm subject, const uint32_t *ports, size_t depth,
                          TcTerm *result, uint64_t *remaining) {
    if (!p || tc_program_has_normals(p)) return TC_DECIDED_DECLINED;
    ProgramView program = program_view(p);
    return tc_contract_at_in_view(p->terms, &program, rule, how, subject, ports, depth, result, remaining);
}

TcDecision tc_prove(TcProgram *p, const TcInterpretation *how, TcGoal goal,
                    uint64_t *remaining, FILE *out) {
    if (!p || tc_program_has_normals(p)) return TC_DECIDED_DECLINED;
    ProgramView program = program_view(p);
    TcReflection run = {0};
    TcDecision status = tc_reflection_question(&run, p->terms, &program, p->atom, p->atoms, how, remaining);
    if (status == TC_DECIDED_ADMITTED)
        status = tc_prove_in_view(p->terms, &program, how, goal, remaining, out);
    tc_reflection_free(&run);
    return status;
}

TcDecision tc_find_firings(TcProgram *p, uint32_t rule, const TcInterpretation *how,
                           const TcStoreOps *ops, uint64_t *count) {
    uint64_t remaining = how ? how->budget : 0;
    return tc_find_firings_budgeted(p, rule, how, ops, count, &remaining);
}

