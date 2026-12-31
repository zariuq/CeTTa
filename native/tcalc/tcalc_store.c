/* tcalc_store.c - the data the calculus works on, included by tcalc_core.c at
 * its sections 3 and 4: the canonical forms of states, their runs and indexes,
 * the table of states (persistent maps of atoms, tcalc_trie.c), the program's
 * pools and its view of a rule, the one store of a run by delta, and the
 * record an exploration leaves (its outcomes).  The definitions are in
 * tcalc_core.c's section headings; this file is their representation, in the
 * Cesta unit tcalc_core.cesta with the rest. */

#include "../mam/cetta_mam_spine_order.h"
#include "tcalc_formation.h"
#include "tcalc_trie.c"

/* ---- Canonical forms and the table of states (section 3) ------------------ */

typedef struct {
    const TcTerms *terms;
    const TcTerm *shape;   /* per position: the atom with unknowns blanked */
    const TcTerm *atom;
    size_t count;
    bool shaped;
} AtomOrder;

static inline int head_length_order(const TcTerms *t, TcTerm a, TcTerm b) {
    const TcNode *x = node_of(t, a), *y = node_of(t, b);
    uint32_t xh = tc_head_sym_words(x->value, x->start, x->head);
    uint32_t yh = tc_head_sym_words(y->value, y->start, y->head);
    if (xh != yh) return xh < yh ? -1 : 1;
    uint32_t xl = x->kind == TC_EXPRESSION ? x->length : 0;
    uint32_t yl = y->kind == TC_EXPRESSION ? y->length : 0;
    if (xl != yl) return xl < yl ? -1 : 1;
    return 0;
}

static int compare_atoms(const AtomOrder *o, uint32_t a, uint32_t b) {
    int c = head_length_order(o->terms, o->atom[a], o->atom[b]);
    if (c) return c;
    if (o->shaped && o->shape[a] != o->shape[b]) return o->shape[a] < o->shape[b] ? -1 : 1;
    if (o->atom[a] != o->atom[b]) return o->atom[a] < o->atom[b] ? -1 : 1;
    return 0;
}

/* The order of the atoms of a state with no unknowns: compare_atoms without
 * shapes. */
static int ground_order(const TcTerms *t, TcTerm a, TcTerm b) {
    int c = head_length_order(t, a, b);
    return c ? c : a == b ? 0 : a < b ? -1 : 1;
}

/* Sorts positions 0..n-1 by compare_atoms (merge sort, stable). */
static bool sort_positions(const AtomOrder *o, uint32_t *pos, uint32_t n) {
    uint32_t *tmp = malloc((n ? n : 1) * sizeof *tmp);
    if (!tmp) return false;
    for (uint32_t width = 1; width < n; width *= 2) {
        for (uint32_t lo = 0; lo < n; lo += 2 * width) {
            uint32_t mid = lo + width < n ? lo + width : n;
            uint32_t hi = lo + 2 * width < n ? lo + 2 * width : n;
            uint32_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi)
                tmp[k++] = compare_atoms(o, pos[i], pos[j]) <= 0 ? pos[i++] : pos[j++];
            while (i < mid) tmp[k++] = pos[i++];
            while (j < hi) tmp[k++] = pos[j++];
        }
        memcpy(pos, tmp, n * sizeof *pos);
    }
    free(tmp);
    return true;
}
/* The atom with every unknown replaced by `blank`. */
static TcTerm blank_from(TcTerms *t, TcTerm atom, TcTerm blank) {
    const TcNode *n = node_of(t, atom);
    if (n->ground) return atom;
    if (n->kind == TC_UNKNOWN) return blank;
    if (n->kind != TC_EXPRESSION) return atom;
    TcTerm done;
    if (walk_seen(t, atom, &done)) return done;
    uint32_t count = n->length;
    TcTerm *items = malloc((count ? count : 1) * sizeof *items);
    if (!items) return 0;
    for (uint32_t i = 0; i < count; i++)
        if (!(items[i] = blank_from(t, tc_item(t, atom, i), blank))) { free(items); return 0; }
    TcTerm out = tc_expression(t, items, count);
    free(items);
    if (out) walk_record(t, atom, out);
    return out;
}

static TcTerm blank_unknowns(TcTerms *t, TcTerm atom, TcTerm blank) {
    walk_begin(t);
    return blank_from(t, atom, blank);
}

/* Renumbers the variables of one kind (unknowns, or locals) in `term` by `map`
 * (old index -> new index + 1, 0 when not met yet), giving new indices in order
 * of first appearance.  Returns 0 when memory ran out.  A subterm met again has
 * all its variables numbered already, so its record is its renumbering. */
static TcTerm renumber_from(TcTerms *t, TcTerm term, TcKind kind, uint32_t *map, uint32_t *next) {
    const TcNode n = *node_of(t, term);
    if (kind == TC_ISSUED) {
        /* In a closed state the unknown alphabet is free. Give each
         * private atom a distinct variable for the canonical form only.
         * Index the live support, never the (possibly long) ledger. */
        TcTerm known;
        if (walk_seen(t, term, &known)) return known;
        if (n.kind == TC_ISSUED) {
            TcTerm key = tc_unknown(t, (*next)++);
            if (key) walk_record(t, term, key);
            return key;
        }
    } else if (n.ground) return term;
    if (n.kind == kind) {
        if (!map) return 0;
        uint32_t old = (uint32_t)n.value;
        if (!map[old]) map[old] = ++*next;
        return kind == TC_UNKNOWN ? tc_unknown(t, map[old] - 1) : tc_local(t, map[old] - 1);
    }
    if (n.kind != TC_EXPRESSION) return term;
    TcTerm done;
    if (walk_seen(t, term, &done)) return done;
    uint32_t count = n.length;
    TcTerm *items = malloc((count ? count : 1) * sizeof *items);
    if (!items) return 0;
    for (uint32_t i = 0; i < count; i++)
        if (!(items[i] = renumber_from(t, tc_item(t, term, i), kind, map, next))) { free(items); return 0; }
    TcTerm out = tc_expression(t, items, count);
    free(items);
    if (out) walk_record(t, term, out);
    return out;
}

static TcTerm renumber(TcTerms *t, TcTerm term, TcKind kind, uint32_t *map, uint32_t *next) {
    walk_begin(t);
    return renumber_from(t, term, kind, map, next);
}

/* One more than the largest unknown index in atom (0 when it has none). */
static void max_unknown_from(TcTerms *t, TcTerm atom, uint32_t *most) {
    const TcNode *n = node_of(t, atom);
    if (n->ground) return;
    if (n->kind == TC_UNKNOWN) {
        if ((uint32_t)n->value + 1 > *most) *most = (uint32_t)n->value + 1;
        return;
    }
    TcTerm done;
    if (n->kind != TC_EXPRESSION || walk_seen(t, atom, &done)) return;
    uint32_t count = n->length;
    walk_record(t, atom, 0);
    for (uint32_t i = 0; i < count; i++) max_unknown_from(t, tc_item(t, atom, i), most);
}

static uint32_t max_unknown(TcTerms *t, TcTerm atom) {
    uint32_t most = 0;
    walk_begin(t);
    max_unknown_from(t, atom, &most);
    return most;
}

/* Puts atoms[0..*n) (closed terms) in canonical form, in place; with a set store
 * equal atoms collapse.  *ground: whether the atoms mention no unknown; `shapes`
 * (when not null, room for *n) receives each atom's shape in the same order.
 * Returns false when memory ran out. */
static bool canonical_form(TcTerms *t, TcTerm *atoms, uint32_t *n, TcStore store, bool *ground,
                           TcTerm *shapes, TcSpelling *labels) {
    uint32_t count = *n, unknowns = 0;
    for (uint32_t i = 0; i < count; i++) {
        uint32_t m = max_unknown(t, atoms[i]);
        if (m > unknowns) unknowns = m;
    }
    *ground = unknowns == 0;
    uint32_t *pos = malloc((count ? count : 1) * sizeof *pos);
    TcTerm *sorted = malloc((count ? count : 1) * sizeof *sorted);
    if (!pos || !sorted) { free(pos); free(sorted); return false; }
    for (uint32_t i = 0; i < count; i++) pos[i] = i;
    if (!unknowns) {
        AtomOrder order = {t, atoms, atoms, count, false};
        if (!sort_positions(&order, pos, count)) { free(pos); free(sorted); return false; }
        uint32_t out = 0;
        for (uint32_t i = 0; i < count; i++) {
            TcTerm r = atoms[pos[i]];
            if (store == TC_STORE_SET && out > 0 && sorted[out - 1] == r) continue;
            sorted[out++] = r;
        }
        if (out) memcpy(atoms, sorted, out * sizeof *atoms);
        if (shapes && out) memcpy(shapes, sorted, out * sizeof *shapes);   /* a fixed atom is its shape */
        *n = out;
        free(pos); free(sorted);
        return true;
    }
    {
        TcTerm *shape = malloc(count * sizeof *shape);
        uint32_t *map = calloc(unknowns, sizeof *map);
        TcTerm blank = tc_symbol(t, "?", 1);
        if (!shape || !map || !blank) {
            free(pos); free(shape); free(sorted); free(map);
            return false;
        }
        bool ok = true;
        for (uint32_t i = 0; ok && i < count; i++) ok = (shape[i] = blank_unknowns(t, atoms[i], blank)) != 0;
        if (ok) {
            AtomOrder order = {t, shape, atoms, count, true};
            ok = sort_positions(&order, pos, count);
        }
        uint32_t next = 0;
        for (uint32_t i = 0; ok && i < count; i++)
            ok = (sorted[i] = renumber(t, atoms[pos[i]], TC_UNKNOWN, map, &next)) != 0;
        if (ok && labels && *labels) {
            *labels = tc_spell_renumber(t, *labels, atoms, pos, sorted, count);
            if (t->failed) ok = false;
        }
        if (ok) {   /* the renamed atoms in that order, and their shapes with them */
            for (uint32_t i = 0; i < count; i++) atoms[i] = sorted[i];
            for (uint32_t i = 0; i < count; i++) sorted[i] = shape[pos[i]];
            for (uint32_t i = 0; i < count; i++) shape[i] = sorted[i];
            for (uint32_t i = 0; i < count; i++) pos[i] = i;
            AtomOrder order = {t, shape, atoms, count, true};
            ok = sort_positions(&order, pos, count);
        }
        free(map);
        if (!ok) { free(pos); free(shape); free(sorted); return false; }
        uint32_t out = 0;
        for (uint32_t i = 0; i < count; i++) {
            TcTerm r = atoms[pos[i]];
            if (store == TC_STORE_SET && out > 0 && sorted[out - 1] == r) continue;
            if (shapes) shapes[out] = shape[pos[i]];
            sorted[out++] = r;
        }
        if (out) memcpy(atoms, sorted, out * sizeof *atoms);
        *n = out;
        free(pos); free(shape); free(sorted);
    }
    return true;
}

/* ---- Runs, indexes and key nodes ----------------------------------------------
 * A run is the atoms of one head and length, in the order of head_length_order
 * (an atom with no symbol at its head has head 0; an atom that is no expression,
 * length 0).  Within a run the canonical order of atoms of fixed terms is the
 * order of their terms, so a run of a map keyed by (run, atom) is read in
 * canonical order, and every run in the order of (head, length) is every atom
 * in it.  Runs are numbered as an exploration meets them; their order is kept
 * beside.
 *
 * An index is one of the plans' (tcalc_plan.c): it reads one run by the fixed
 * terms at a chain of paths into its atoms (path_key), and serves each search
 * whose paths are a prefix of the chain, at that prefix's level.  Its levels
 * are the prefixes some search reads.  Its keys are a tree of key nodes: its
 * root, and below a node of one level, a node for each key an atom holds at the
 * paths the next level adds (one term, or the tuple of the terms when it adds
 * several), so that a node names the atoms whose keys up to its level are its
 * keys.  A store keeps under each key node the atoms below it, and a search
 * reads the atoms under the node of its keys.  An atom holding no term at a path
 * is keyed 0 there: no probe asks for key 0, which no pattern meets.  An index
 * whose searches all hold one constant at its first path keeps only the atoms
 * holding it there (its split: the run cut at that path by that key).  Key
 * nodes, tuples and splits are numbered as atoms reach them, once for every
 * store of an exploration; indexes are met when a probe first asks for them,
 * and each store keeps its own entries of them (section 3, the table of states;
 * tcalc_delta.c, the one store). */
enum { INDEX_PATHS = 8 };   /* the most paths an index orders */

typedef struct {
    uint32_t *run; size_t runs, run_cap;          /* 4 words a run: head, length, its first
                                                     index of every atom + 1, its first cut
                                                     + 1                                      */
    uint32_t *run_slot; size_t run_slots;         /* hash: run + 1, 0 empty                    */
    uint32_t *order; size_t orders, order_cap;    /* the runs, in order of (head, length)      */
    uint32_t *index; size_t indexes, index_cap;   /* 3 words per index of the plans: its run + 1
                                                     (0: not met yet), the next index of its
                                                     run's (of every atom) or of its split's
                                                     + 1, its root node                       */
    uint32_t *node; size_t nodes, node_cap;       /* 2 words a key node: its parent, its key;
                                                     node 0 is none                           */
    uint32_t *node_slot; size_t node_slots;       /* hash: node, 0 empty                       */
    uint32_t *tuple; size_t tuples, tuple_cap;    /* key tuples: their keys n, then n keys;
                                                     a tuple is its offset + 1                */
    uint32_t *tuple_slot; size_t tuple_slots;     /* hash: tuple, 0 empty                      */
    size_t tuples_held;
    uint32_t *cut; size_t cuts, cut_cap;          /* 2 words a cut: a path a run's indexes split
                                                     at, the run's next cut + 1                */
    uint32_t *split; size_t splits, split_cap;    /* 3 words a split: its cut, the key there,
                                                     its first index + 1                      */
    uint32_t *split_slot; size_t split_slots;     /* hash: split + 1, 0 empty                  */
    uint32_t met;                                 /* the indexes met: those the stores keep    */
} Places;

static size_t place_hash(uint64_t a, uint64_t b) { return hash_mix(hash_mix(0x811c9dc5u, a), b); }

static inline uint32_t run_head(const Places *p, uint32_t run) { return p->run[4 * (size_t)run]; }
static inline uint32_t run_length(const Places *p, uint32_t run) { return p->run[4 * (size_t)run + 1]; }
/* The first index of a run that keeps every atom + 1 (0: none), and the next
 * index of the list an index is in (its run's, or its split's) + 1. */
static inline uint32_t run_indexes(const Places *p, uint32_t run) { return p->run[4 * (size_t)run + 2]; }
static inline uint32_t index_next(const Places *p, uint32_t index) { return p->index[3 * (size_t)index + 1]; }
/* A run's first cut + 1 (0: none); a cut's path and next cut + 1; a split's
 * first index + 1. */
static inline uint32_t run_cuts(const Places *p, uint32_t run) { return p->run[4 * (size_t)run + 3]; }
static inline uint32_t cut_path(const Places *p, uint32_t cut) { return p->cut[2 * (size_t)cut]; }
static inline uint32_t cut_next(const Places *p, uint32_t cut) { return p->cut[2 * (size_t)cut + 1]; }
static inline uint32_t split_indexes(const Places *p, uint32_t split) { return p->split[3 * (size_t)split + 2]; }
/* An index's run (UINT32_MAX: not met yet) and its root node. */
static inline uint32_t index_run(const Places *p, uint32_t index) {
    return 3 * (size_t)index < p->indexes ? p->index[3 * (size_t)index] - 1 : UINT32_MAX;
}
static inline uint32_t index_root(const Places *p, uint32_t index) { return p->index[3 * (size_t)index + 2]; }
static inline uint32_t node_parent(const Places *p, uint32_t node) { return p->node[2 * (size_t)node]; }
static inline uint32_t node_key(const Places *p, uint32_t node) { return p->node[2 * (size_t)node + 1]; }

/* The run of (head, length), UINT32_MAX when there is none. */
static uint32_t place_find(const Places *p, uint32_t head, uint32_t length) {
    size_t mask = p->run_slots ? p->run_slots - 1 : 0;
    for (size_t h = p->run_slots ? place_hash(head, length) & mask : 0; p->run_slots && p->run_slot[h];
         h = (h + 1) & mask) {
        uint32_t r = p->run_slot[h] - 1;
        if (run_head(p, r) == head && run_length(p, r) == length) return r;
    }
    return UINT32_MAX;
}

/* The run of (head, length); with `make`, made when there is none.  UINT32_MAX
 * when there is none, or memory ran out. */
static uint32_t place_run(Places *p, uint32_t head, uint32_t length, bool make) {
    uint32_t found = place_find(p, head, length);
    if (found != UINT32_MAX || !make) return found;
    uint32_t r = (uint32_t)(p->runs / 4);
    if ((r + 1) * 2 > p->run_slots) {   /* the hash rebuilt, twice the size */
        size_t slots = p->run_slots ? p->run_slots * 2 : 64;
        uint32_t *slot = calloc(slots, sizeof *slot);
        if (!slot) return UINT32_MAX;
        for (uint32_t k = 0; k < r; k++) {
            size_t h = place_hash(run_head(p, k), run_length(p, k)) & (slots - 1);
            while (slot[h]) h = (h + 1) & (slots - 1);
            slot[h] = k + 1;
        }
        free(p->run_slot);
        p->run_slot = slot;
        p->run_slots = slots;
    }
    uint32_t words[4] = {head, length, 0, 0};
    for (int k = 0; k < 4; k++)
        if (!tc_push_u32(realloc, &p->run, &p->runs, &p->run_cap, words[k])) return UINT32_MAX;
    if (!tc_push_u32(realloc, &p->order, &p->orders, &p->order_cap, r)) return UINT32_MAX;
    size_t at = p->orders - 1;   /* into the order of (head, length) */
    while (at > 0 && (run_head(p, p->order[at - 1]) > head ||
                      (run_head(p, p->order[at - 1]) == head && run_length(p, p->order[at - 1]) > length))) {
        p->order[at] = p->order[at - 1];
        at--;
    }
    p->order[at] = r;
    size_t h = place_hash(head, length) & (p->run_slots - 1);
    while (p->run_slot[h]) h = (h + 1) & (p->run_slots - 1);
    p->run_slot[h] = r + 1;
    return r;
}

/* The head and length an atom's run is keyed by. */
static void place_of_atom(const TcTerms *t, TcTerm atom, uint32_t *head, uint32_t *length) {
    TcNode n = term_node(t, atom);
    *head = tc_head_sym_words(n.value, n.start, n.head);
    *length = n.kind == TC_EXPRESSION ? n.length : 0;
}

static uint32_t run_of_atom(Places *p, const TcTerms *t, TcTerm atom, bool make) {
    uint32_t head = 0, length = 0;
    place_of_atom(t, atom, &head, &length);
    return place_run(p, head, length, make);
}

/* Whether the atom is of the run, or (with `before`) of a run before it in the
 * order of (head, length). */
static bool in_run(const Places *p, const TcTerms *t, TcTerm atom, uint32_t run, bool before) {
    uint32_t head = 0, length = 0;
    place_of_atom(t, atom, &head, &length);
    if (!before) return head == run_head(p, run) && length == run_length(p, run);
    return head < run_head(p, run) || (head == run_head(p, run) && length < run_length(p, run));
}

/* The key node of `key` below `parent` (parent 0: the root of index key - 1);
 * with `make`, made when there is none.  0 when there is none, or memory ran
 * out. */
static uint32_t key_node(Places *p, uint32_t parent, TcTerm key, bool make) {
    size_t mask = p->node_slots ? p->node_slots - 1 : 0;
    for (size_t h = p->node_slots ? place_hash(parent, key) & mask : 0; p->node_slots && p->node_slot[h];
         h = (h + 1) & mask) {
        uint32_t n = p->node_slot[h];
        if (node_parent(p, n) == parent && node_key(p, n) == key) return n;
    }
    if (!make) return 0;
    if (!p->nodes && (!tc_push_u32(realloc, &p->node, &p->nodes, &p->node_cap, 0) ||
                      !tc_push_u32(realloc, &p->node, &p->nodes, &p->node_cap, 0)))
        return 0;
    uint32_t n = (uint32_t)(p->nodes / 2);
    if ((size_t)(n + 1) * 2 > p->node_slots) {   /* the hash rebuilt, twice the size */
        size_t slots = p->node_slots ? p->node_slots * 2 : 1024;
        uint32_t *slot = calloc(slots, sizeof *slot);
        if (!slot) return 0;
        for (uint32_t k = 1; k < n; k++) {
            size_t h = place_hash(node_parent(p, k), node_key(p, k)) & (slots - 1);
            while (slot[h]) h = (h + 1) & (slots - 1);
            slot[h] = k;
        }
        free(p->node_slot);
        p->node_slot = slot;
        p->node_slots = slots;
    }
    if (!tc_push_u32(realloc, &p->node, &p->nodes, &p->node_cap, parent) ||
        !tc_push_u32(realloc, &p->node, &p->nodes, &p->node_cap, key))
        return 0;
    size_t h = place_hash(parent, key) & (p->node_slots - 1);
    while (p->node_slot[h]) h = (h + 1) & (p->node_slots - 1);
    p->node_slot[h] = n;
    return n;
}

static inline uint32_t tuple_word(const Places *p, size_t at) { return p->tuple[at]; }

static size_t tuple_hash(const TcTerm *keys, uint32_t n) {
    size_t h = place_hash(n, 0);
    for (uint32_t i = 0; i < n; i++) h = place_hash(h, keys[i]);
    return h;
}

/* The hash of the tuple held at offset `at`. */
static size_t tuple_hash_at(const Places *p, size_t at) {
    uint32_t n = tuple_word(p, at);
    size_t h = place_hash(n, 0);
    for (uint32_t i = 0; i < n; i++) h = place_hash(h, tuple_word(p, at + 1 + i));
    return h;
}

/* The tuple of keys[0..n) (n >= 2); with `make`, made when there is none.  0
 * when there is none, or memory ran out. */
static uint32_t key_tuple(Places *p, const TcTerm *keys, uint32_t n, bool make) {
    size_t mask = p->tuple_slots ? p->tuple_slots - 1 : 0;
    for (size_t h = p->tuple_slots ? tuple_hash(keys, n) & mask : 0; p->tuple_slots && p->tuple_slot[h];
         h = (h + 1) & mask) {
        size_t at = p->tuple_slot[h] - 1;
        uint32_t i = 0;
        if (tuple_word(p, at) != n) continue;
        while (i < n && tuple_word(p, at + 1 + i) == keys[i]) i++;
        if (i == n) return p->tuple_slot[h];
    }
    if (!make) return 0;
    if ((p->tuples_held + 1) * 2 > p->tuple_slots) {   /* the hash rebuilt, twice the size */
        size_t slots = p->tuple_slots ? p->tuple_slots * 2 : 1024;
        uint32_t *slot = calloc(slots, sizeof *slot);
        if (!slot) return 0;
        for (size_t k = 0; k < p->tuple_slots; k++) {
            uint32_t tuple = p->tuple_slot[k];
            if (!tuple) continue;
            size_t h = tuple_hash_at(p, tuple - 1) & (slots - 1);
            while (slot[h]) h = (h + 1) & (slots - 1);
            slot[h] = tuple;
        }
        free(p->tuple_slot);
        p->tuple_slot = slot;
        p->tuple_slots = slots;
    }
    uint32_t tuple = (uint32_t)p->tuples + 1;
    if (!tc_push_u32(realloc, &p->tuple, &p->tuples, &p->tuple_cap, n)) return 0;
    for (uint32_t i = 0; i < n; i++)
        if (!tc_push_u32(realloc, &p->tuple, &p->tuples, &p->tuple_cap, keys[i])) return 0;
    size_t h = tuple_hash(keys, n) & (p->tuple_slots - 1);
    while (p->tuple_slot[h]) h = (h + 1) & (p->tuple_slots - 1);
    p->tuple_slot[h] = tuple;
    p->tuples_held++;
    return tuple;
}

/* The cut of `run` at `path` + 1; with `make`, made when there is none (and
 * *made then true).  0 when there is none, or memory ran out. */
static uint32_t place_cut(Places *p, uint32_t run, uint32_t path, bool make, bool *made) {
    *made = false;
    for (uint32_t c = run_cuts(p, run); c; c = cut_next(p, c - 1))
        if (cut_path(p, c - 1) == path) return c;
    if (!make) return 0;
    uint32_t c = (uint32_t)(p->cuts / 2);
    if (!tc_push_u32(realloc, &p->cut, &p->cuts, &p->cut_cap, path) ||
        !tc_push_u32(realloc, &p->cut, &p->cuts, &p->cut_cap, run_cuts(p, run)))
        return 0;
    p->run[4 * (size_t)run + 3] = c + 1;
    *made = true;
    return c + 1;
}

/* The split of cut `cut` (+ 1) by `key` + 1: the atoms holding the key at the
 * cut's path; with `make`, made when there is none.  0 when there is none, or
 * memory ran out. */
static uint32_t place_split(Places *p, uint32_t cut, TcTerm key, bool make) {
    size_t mask = p->split_slots ? p->split_slots - 1 : 0;
    for (size_t h = p->split_slots ? place_hash(cut, key) & mask : 0; p->split_slots && p->split_slot[h];
         h = (h + 1) & mask) {
        uint32_t s = p->split_slot[h] - 1;
        if (p->split[3 * (size_t)s] == cut && p->split[3 * (size_t)s + 1] == key) return s + 1;
    }
    if (!make) return 0;
    uint32_t s = (uint32_t)(p->splits / 3);
    if ((size_t)(s + 1) * 2 > p->split_slots) {   /* the hash rebuilt, twice the size */
        size_t slots = p->split_slots ? p->split_slots * 2 : 64;
        uint32_t *slot = calloc(slots, sizeof *slot);
        if (!slot) return 0;
        for (uint32_t k = 0; k < s; k++) {
            size_t h = place_hash(p->split[3 * (size_t)k], p->split[3 * (size_t)k + 1]) & (slots - 1);
            while (slot[h]) h = (h + 1) & (slots - 1);
            slot[h] = k + 1;
        }
        free(p->split_slot);
        p->split_slot = slot;
        p->split_slots = slots;
    }
    uint32_t words[3] = {cut, key, 0};
    for (int k = 0; k < 3; k++)
        if (!tc_push_u32(realloc, &p->split, &p->splits, &p->split_cap, words[k])) return 0;
    size_t h = place_hash(cut, key) & (p->split_slots - 1);
    while (p->split_slot[h]) h = (h + 1) & (p->split_slots - 1);
    p->split_slot[h] = s + 1;
    return s + 1;
}

/* Meets index `index` of the plans, of the run (head, length), splitting it
 * at `path` by `key` when it keeps only the atoms holding key there (path 0:
 * it keeps every atom): its run and root, made when it is first met, and the
 * index listed with its run's indexes of every atom or with its split's.
 * *cut, the cut it splits at + 1 when that cut is new.  False when memory ran
 * out. */
static bool place_index(Places *p, uint32_t index, uint32_t head, uint32_t length, uint32_t path, TcTerm key,
                        uint32_t *cut) {
    *cut = 0;
    while (p->indexes < 3 * ((size_t)index + 1))
        if (!tc_push_u32(realloc, &p->index, &p->indexes, &p->index_cap, 0)) return false;
    if (p->index[3 * (size_t)index]) return true;
    uint32_t run = place_run(p, head, length, true), root = key_node(p, 0, index + 1u, true);
    if (run == UINT32_MAX || !root) return false;
    p->index[3 * (size_t)index] = run + 1;
    p->index[3 * (size_t)index + 2] = root;
    if (!path) {
        p->index[3 * (size_t)index + 1] = run_indexes(p, run);
        p->run[4 * (size_t)run + 2] = index + 1;
    } else {
        bool made = false;
        uint32_t c = place_cut(p, run, path, true, &made), s = c ? place_split(p, c, key, true) : 0;
        if (!s) return false;
        p->index[3 * (size_t)index + 1] = split_indexes(p, s - 1);
        p->split[3 * (size_t)(s - 1) + 2] = index + 1;
        if (made) *cut = c;
    }
    p->met++;
    return true;
}

static void places_free(Places *p) {
    free(p->run); free(p->run_slot); free(p->order); free(p->index); free(p->node); free(p->node_slot);
    free(p->tuple); free(p->tuple_slot); free(p->cut); free(p->split); free(p->split_slot);
}

/* The fixed term of an atom at a path, false when the atom has none there (its
 * argument is no expression with that item).  A path is an argument, an item
 * of an argument, or an item of that item, packed as position | (item + 1)
 * << 10 | (item + 1) << 20; path 0 is the run itself, its key 0. */
static bool path_key(const TcTerms *t, TcTerm atom, uint32_t path, TcTerm *key) {
    *key = 0;
    if (!path) return true;
    uint32_t at = path & 1023u, i = (path >> 10) & 1023u, j = path >> 20;
    TcNode rn = term_node(t, atom);
    if (rn.kind != TC_EXPRESSION || rn.length <= at) return false;
    TcTerm a = term_item(t, rn.start + at);
    if (i) {
        TcNode an = term_node(t, a);
        if (an.kind != TC_EXPRESSION || an.length < i) return false;
        a = term_item(t, an.start + i - 1);
        if (j) {
            TcNode bn = term_node(t, a);
            if (bn.kind != TC_EXPRESSION || bn.length < j) return false;
            a = term_item(t, bn.start + j - 1);
        }
    }
    *key = a;
    return true;
}

/* ---- Maps of atoms ---------------------------------------------------------------
 * A state's atoms of fixed terms are a map keyed by (run, atom); the value of an
 * atom is its copies (a state is a bag: Core.lean's State, the copies of a term
 * counted), and the entry of term 0 under a run counts the copies in it.  An
 * index's atoms are a map too: each atom under each of its key nodes, with its
 * copies, so that the atoms under a node are one range, in canonical order. */
static inline uint64_t map_key(uint32_t high, TcTerm atom) { return (uint64_t)high << 32 | atom; }

/* Adds `value` to the entry of `atom` under `high` in the map *root, and
 * `copies` to the count under `high`.  False when memory ran out. */
static bool map_change(Trie *tr, uint32_t *root, uint32_t high, TcTerm atom, uint32_t value, uint32_t copies) {
    (void)trie_add(tr, root, map_key(high, atom), value);
    (void)trie_add(tr, root, map_key(high, 0), copies);
    return !tr->failed;
}

/* An index as a store keeps it: its paths; its levels, the l whose first l
 * keys some probe reads it by (bit l - 1; the last, its paths, always one);
 * and its domain, the keys at its first path of the atoms it keeps, sorted
 * (none: every atom of its run; the plans say why, tcalc_plan.c). */
typedef struct {
    const uint32_t *path;
    uint32_t paths, levels;
    const uint32_t *domain;
    uint32_t domains;
} IndexShape;

static inline uint32_t shape_path(const IndexShape *shape, uint32_t l) { return shape->path[l]; }

/* Whether level l of the index is one a probe reads. */
static inline bool shape_level(const IndexShape *shape, uint32_t l) { return shape->levels >> (l - 1) & 1u; }

/* The level kept at or below `level` (0: none, the run itself). */
static inline uint32_t shape_kept(const IndexShape *shape, uint32_t level) {
    while (level && !shape_level(shape, level)) level--;
    return level;
}

/* The levels kept above `level`. */
static inline uint32_t shape_below(const IndexShape *shape, uint32_t level) {
    uint32_t n = 0;
    for (uint32_t l = level + 1; l <= shape->paths; l++) n += shape_level(shape, l) ? 1u : 0u;
    return n;
}

static inline uint32_t domain_at(const IndexShape *shape, uint32_t i) { return shape->domain[i]; }

/* Whether the index keeps the atom: it holds a key of the domain at the first
 * path, or the index keeps every atom. */
static bool index_keeps(const TcTerms *t, const IndexShape *shape, TcTerm atom) {
    if (!shape->domains) return true;
    TcTerm key = 0;
    if (!path_key(t, atom, shape_path(shape, 0), &key)) return false;
    uint32_t lo = 0, hi = shape->domains;
    while (lo < hi) {   /* the domain is sorted */
        uint32_t mid = lo + (hi - lo) / 2, at = domain_at(shape, mid);
        if (at == key) return true;
        if (at < key) lo = mid + 1; else hi = mid;
    }
    return false;
}

/* The key of a kept level: the keys keys[0..n) of the paths it adds, one
 * term, or the tuple of several (made when new, with `make`); 0 when it has
 * none, or memory ran out. */
static TcTerm level_key(Places *p, const TcTerm *keys, uint32_t n, bool make) {
    return n == 1 ? keys[0] : key_tuple(p, keys, n, make);
}

/* The key nodes of an atom in an index of root `root`: node[j] the node of its
 * keys at the j + 1 first kept levels, each below the one before, keyed by
 * the keys of the paths its level adds; made when new.  False when memory
 * ran out. */
static bool nodes_of_atom(Places *p, const TcTerms *t, uint32_t root, const IndexShape *shape, TcTerm atom,
                          uint32_t *node) {
    TcTerm keys[INDEX_PATHS] = {0};
    uint32_t at = root, from = 0, kept = 0;
    for (uint32_t l = 1; l <= shape->paths; l++) {
        TcTerm key = 0;
        if (!path_key(t, atom, shape_path(shape, l - 1), &key)) key = 0;
        keys[l - 1 - from] = key;
        if (!shape_level(shape, l)) continue;
        TcTerm step = level_key(p, keys, l - from, true);
        if ((l - from > 1 && !step) || !(at = key_node(p, at, step, true))) return false;
        node[kept++] = at;
        from = l;
    }
    return true;
}

/* The key node of the keys key[0..level) (level kept) of an index, below its
 * root `root`; 0 when no atom has them. */
static uint32_t keys_node(Places *p, uint32_t root, const IndexShape *shape, const TcTerm *key, uint32_t level) {
    uint32_t at = root, from = 0;
    for (uint32_t l = 1; at && l <= level; l++) {
        if (!shape_level(shape, l)) continue;
        TcTerm step = l - from == 1 ? key[from] : key_tuple(p, key + from, l - from, false);
        at = l - from > 1 && !step ? 0 : key_node(p, at, step, false);
        from = l;
    }
    return at;
}

/* An atom of fixed terms arrives at an index's map with `copies` (UINT32_MAX:
 * a copy leaves), under each of its key nodes node[0..k).  False when memory
 * ran out. */
static bool index_change(Trie *tr, uint32_t *map, const IndexShape *shape, const uint32_t *node, TcTerm atom,
                         uint32_t copies) {
    for (uint32_t j = shape_below(shape, 0); j > 0; j--) (void)trie_add(tr, map, map_key(node[j - 1], atom), copies);
    return !tr->failed;
}

/* An index made from the atoms of its run in a map of atoms: those it keeps.
 * UINT32_MAX when memory ran out. */
static uint32_t index_build(Trie *tr, Places *p, const TcTerms *t, uint32_t atoms, uint32_t index,
                            const IndexShape *shape) {
    uint32_t run = index_run(p, index), root = index_root(p, index), map = 0, node[INDEX_PATHS] = {0};
    TrieCursor c;
    trie_seek(tr, &c, atoms, map_key(run, 1), map_key(run, UINT32_MAX));
    uint64_t key = 0;
    uint32_t value = 0;
    while (trie_next(tr, &c, &key, &value))
        if (index_keeps(t, shape, (TcTerm)key) &&
            (!nodes_of_atom(p, t, root, shape, (TcTerm)key, node) ||
             !index_change(tr, &map, shape, node, (TcTerm)key, value))) {
            trie_release(tr, map);
            return UINT32_MAX;
        }
    return map;
}

/* ---- The table of states -------------------------------------------------------
 * A state is its atoms of fixed terms, a map shared with the states it was
 * made from and to (path copying), and its atoms that mention unknowns, kept
 * apart in canonical form: the canonical names of its unknowns are given by
 * those atoms alone (a fixed atom names none), so the state's canonical form is
 * the two together, and an assignment changes only atoms of the second kind.
 *
 * A state's identity is decided by an incremental multiset hash (Clarke et
 * al. 2003: the sum of 64-bit atom hashes, a copy counted each time), kept as
 * atoms leave and arrive, combined with a hash of its atoms with unknowns; equal
 * hashes are confirmed by equal atoms, the maps compared node by node.  Each
 * state records the state it was made from and the atoms of fixed terms that
 * changed, so that an index it asks for is that state's index changed by
 * those atoms, not made again. */
typedef struct {
    TcState *state; size_t states, state_cap;
    uint32_t *slot; size_t slots;                   /* hash: state + 1, 0 empty                 */
    TcTerm *loose; size_t looses, loose_cap;        /* every state's atoms with unknowns        */
    TcTerm *shape; size_t shapes, shape_cap;        /* each such atom's shape (canonical order) */
    uint32_t *diff; size_t diffs, diff_cap;         /* 2 words a change: an atom of fixed terms,
                                                       the copies added (two's complement)      */
    uint32_t *index; size_t index_slots, index_used;/* 3 words a slot: state + 1 (0 empty),
                                                       index, its map                           */
    uint32_t *chain; size_t chains, chain_cap;      /* scratch: states an index is made for     */
    uint64_t compared;                              /* atoms with unknowns hashed and compared
                                                       deciding identity (work counted)         */
} StateTable;

static inline TcState state_at(const StateTable *st, uint32_t q) { return st->state[q]; }

/* An atom's hash: a 64-bit mix of its term (terms are hash-consed: one term,
 * one id). */
static uint64_t hash_atom(TcTerm atom) {
    uint64_t z = atom + UINT64_C(0x9E3779B97F4A7C15);
    z = (z ^ (z >> 30)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31);
}

/* The identity hash of a state: the sum over its atoms of fixed terms, and its
 * atoms with unknowns in their canonical order. */
static uint64_t state_hash(uint64_t sum, const TcTerm *loose, uint32_t looses) {
    uint64_t h = UINT64_C(1469598103934665603) ^ looses;
    for (uint32_t i = 0; i < looses; i++) { h ^= loose[i]; h *= UINT64_C(1099511628211); }
    return sum + hash_atom((TcTerm)(h ^ (h >> 32)));
}

static bool states_grow(StateTable *st) {
    size_t slots = st->slots ? st->slots * 2 : 1024;
    uint32_t *slot = calloc(slots, sizeof *slot);
    if (!slot) return false;
    for (size_t k = 0; k < st->states; k++) {
        size_t i = st->state[k].hash & (slots - 1);
        while (slot[i]) i = (i + 1) & (slots - 1);
        slot[i] = (uint32_t)k + 1;
    }
    free(st->slot);
    st->slot = slot;
    st->slots = slots;
    return true;
}

/* The state `s` (its atoms map held by the caller, its atoms with unknowns
 * `loose`, their shapes, and its changes from its parent `diff`, outside the
 * table) entered in the table: the state equal to it when there is one (s's
 * hold on its map is then given up), else s, added.  UINT32_MAX when memory
 * ran out. */
static uint32_t state_enter(StateTable *st, Trie *tr, TcState s, const TcTerm *loose, const TcTerm *shape,
                            const uint32_t *diff, uint32_t diffs) {
    s.hash = s.name_key ? state_hash(s.name_key, loose, 0) :
             state_hash(s.sum ^ (s.issued * UINT64_C(0x9E3779B97F4A7C15)), loose, s.looses);
    st->compared += s.looses;
    if ((st->states + 1) * 2 > st->slots && !states_grow(st)) { trie_release(tr, s.atoms); return UINT32_MAX; }
    size_t i = s.hash & (st->slots - 1);
    for (; st->slot[i]; i = (i + 1) & (st->slots - 1)) {
        TcState o = state_at(st, st->slot[i] - 1);
        if (s.name_key || o.name_key) {
            if (s.name_key != o.name_key) continue;
            trie_release(tr, s.atoms);
            return st->slot[i] - 1;
        }
        if (o.hash != s.hash || o.issued != s.issued || o.size != s.size || o.looses != s.looses) continue;
        bool same = true;
        st->compared += s.looses;
        for (uint32_t k = 0; same && k < s.looses; k++) same = st->loose[o.loose + k] == loose[k];
        if (same && trie_equal(tr, o.atoms, s.atoms)) {
            trie_release(tr, s.atoms);
            return st->slot[i] - 1;
        }
    }
    s.loose = (uint32_t)st->looses;
    s.diff = (uint32_t)st->diffs;
    s.diffs = diffs;
    for (uint32_t k = 0; k < s.looses; k++)
        if (!tc_push_u32(realloc, &st->loose, &st->looses, &st->loose_cap, loose[k]) ||
            !tc_push_u32(realloc, &st->shape, &st->shapes, &st->shape_cap, shape[k])) {
            trie_release(tr, s.atoms);
            return UINT32_MAX;
        }
    for (uint32_t k = 0; k < 2 * diffs; k++)
        if (!tc_push_u32(realloc, &st->diff, &st->diffs, &st->diff_cap, diff[k])) {
            trie_release(tr, s.atoms);
            return UINT32_MAX;
        }
    if (!tc_push_state(realloc, &st->state, &st->states, &st->state_cap, s)) {
        trie_release(tr, s.atoms);
        return UINT32_MAX;
    }
    st->slot[i] = (uint32_t)st->states;
    return (uint32_t)st->states - 1;
}

/* The slot of (state, index) in the table of indexes made; with `make`, made
 * when it has none.  SIZE_MAX when it has none, or memory ran out. */
static size_t state_index_slot(StateTable *st, uint32_t q, uint32_t index, bool make) {
    if (make && (st->index_used + 1) * 2 > st->index_slots / 3) {
        size_t n = st->index_slots / 3, cap = n ? n * 2 : 256;
        uint32_t *grown = calloc(3 * cap, sizeof *grown);
        if (!grown) return SIZE_MAX;
        for (size_t k = 0; k < n; k++) {
            if (!st->index[3 * k]) continue;
            size_t h = place_hash(st->index[3 * k], st->index[3 * k + 1]) & (cap - 1);
            while (grown[3 * h]) h = (h + 1) & (cap - 1);
            for (size_t w = 0; w < 3; w++) grown[3 * h + w] = st->index[3 * k + w];
        }
        free(st->index);
        st->index = grown;
        st->index_slots = 3 * cap;
    }
    if (!st->index_slots) return SIZE_MAX;
    size_t mask = st->index_slots / 3 - 1, h = place_hash(q + 1u, index) & mask;
    for (; st->index[3 * h]; h = (h + 1) & mask)
        if (st->index[3 * h] == q + 1u && st->index[3 * h + 1] == index) return 3 * h;
    if (!make) return SIZE_MAX;
    st->index[3 * h] = q + 1u;
    st->index[3 * h + 1] = index;
    st->index[3 * h + 2] = 0;
    st->index_used++;
    return 3 * h;
}

/* The map of `index` (of that shape) at state q: made when first asked, as
 * the index of the state q was made from (made in turn when it has none),
 * changed by q's own changes; a state made from no other (the first, or one
 * entered from its atoms) makes it from its atoms.  False when memory ran
 * out. */
static bool state_index(StateTable *st, Trie *tr, Places *p, const TcTerms *t, uint32_t q, uint32_t index,
                        const IndexShape *shape, uint32_t *map) {
    size_t at = state_index_slot(st, q, index, false);
    if (at != SIZE_MAX) { *map = st->index[at + 2]; return true; }
    st->chains = 0;
    uint32_t from = q;   /* the nearest state with the index, or the first of the line */
    for (;;) {
        if (!tc_push_u32(realloc, &st->chain, &st->chains, &st->chain_cap, from)) return false;
        uint32_t parent = state_at(st, from).parent;
        if (parent == UINT32_MAX) break;
        if (state_index_slot(st, parent, index, false) != SIZE_MAX) { from = parent; break; }
        from = parent;
    }
    size_t k = st->chains;
    uint32_t built = 0;
    if ((at = state_index_slot(st, from, index, false)) != SIZE_MAX) built = st->index[at + 2];
    else {
        built = index_build(tr, p, t, state_at(st, from).atoms, index, shape);
        if (built == UINT32_MAX || (at = state_index_slot(st, from, index, true)) == SIZE_MAX) {
            if (built != UINT32_MAX) trie_release(tr, built);
            return false;
        }
        st->index[at + 2] = built;
        k--;
    }
    uint32_t run = index_run(p, index), root = index_root(p, index), node[INDEX_PATHS] = {0};
    while (k-- > 0) {   /* down the line to q: each state's index, its parent's changed */
        uint32_t s = st->chain[k];
        TcState rec = state_at(st, s);
        uint32_t d = built;
        trie_retain(tr, d);
        for (uint32_t c = 0; c < rec.diffs; c++) {
            TcTerm atom = st->diff[(size_t)rec.diff + 2 * (size_t)c];
            uint32_t copies = st->diff[(size_t)rec.diff + 2 * (size_t)c + 1];
            if (in_run(p, t, atom, run, false) && index_keeps(t, shape, atom) &&
                (!nodes_of_atom(p, t, root, shape, atom, node) || !index_change(tr, &d, shape, node, atom, copies))) {
                trie_release(tr, d);
                return false;
            }
        }
        if ((at = state_index_slot(st, s, index, true)) == SIZE_MAX) { trie_release(tr, d); return false; }
        st->index[at + 2] = d;
        built = d;
    }
    *map = built;
    return true;
}

static void states_free(StateTable *st) {
    free(st->state); free(st->slot); free(st->loose); free(st->shape); free(st->diff); free(st->index);
    free(st->chain);
}

/* The canonical order of an atom of fixed terms g and an atom with unknowns u of
 * one run: by shape (g is its own), then by term.  Whether u is first. */
static inline bool loose_first(TcTerm u, TcTerm shape, TcTerm g) { return shape < g || (shape == g && u < g); }

/* Appends the atoms of a state, each copy, in canonical order, to the list
 * (*out, *n, *cap): its atoms map read run by run, merged with its atoms with
 * unknowns.  False when memory ran out. */
static bool store_atoms(const Trie *tr, const Places *p, const TcTerms *t, uint32_t atoms, const TcTerm *loose,
                        const TcTerm *shape, uint32_t looses, TcTerm **out, size_t *n, size_t *cap) {
    uint32_t u = 0;
    for (size_t o = 0; o < p->orders; o++) {
        uint32_t run = p->order[o];
        for (; u < looses && in_run(p, t, loose[u], run, true); u++)
            if (!tc_push_u32(realloc, out, n, cap, loose[u])) return false;
        TrieCursor c;
        trie_seek(tr, &c, atoms, map_key(run, 1), map_key(run, UINT32_MAX));
        uint64_t key = 0;
        uint32_t value = 0;
        while (trie_next(tr, &c, &key, &value)) {
            TcTerm g = (TcTerm)key;
            for (; u < looses && in_run(p, t, loose[u], run, false) && loose_first(loose[u], shape[u], g); u++)
                if (!tc_push_u32(realloc, out, n, cap, loose[u])) return false;
            for (uint32_t k = 0; k < value; k++)
                if (!tc_push_u32(realloc, out, n, cap, g)) return false;
        }
    }
    for (; u < looses; u++)
        if (!tc_push_u32(realloc, out, n, cap, loose[u])) return false;
    return true;
}

/* ---- Rules and programs (section 4) --------------------------------------- */

TcProgram *tc_program_new(TcTerms *terms) {
    if (!tc_has_item_offsets(terms) || terms->programs == UINT32_MAX) return NULL;
    TcProgram *p = calloc(1, sizeof *p);
    if (!p) return NULL;
    ++terms->programs;
    *p = (TcProgram){.terms = terms};
    return p;
}

/* Releases the program and its pools; its term table is the caller's. */
static void program_release(TcProgram *p) {
    --p->terms->programs;
    free(p->rule); free(p->term); free(p->check); free(p->name); free(p->atom); free(p->halt); free(p->prepared);
    free(p->plan);
    free(p->port);
    free(p->port_slot); free(p->port_link);
    free(p->constructor_slot); free(p->constructor_link);
    free(p->collection);
    free(p->constructor);
    free(p->norm_cancel);
    free(p->norm_carrier);
    free(p->relation);
    free(p->facts.place);
    free(p->facts.page);
    if (p->index.left && p->index.free_left) p->index.free_left(p->index.left);
    free(p->index.open);
    free(p);
}

void tc_program_free(TcProgram *p) { if (p) program_release(p); }

TcTerms *tc_program_terms(TcProgram *p) { return p->terms; }
/* The term arena also holds the syntax of independent judgments.
 * Their binders are not occurrences in a closed state or its rules. */
static bool program_bindings(const TcProgram *p, const TcTerm *atoms, size_t count) {
    if (!p->terms->has_binding) return false;
    if (atoms) {
        for (size_t i = 0; i < count; ++i)
            if (tc_has_binding(p->terms, atoms[i])) return true;
    }
    for (size_t i = 0; i < p->terms_len; ++i)
        if (tc_has_binding(p->terms, p->term[i])) return true;
    for (size_t i = 0; i < p->checks_len; i += 4)
        if (tc_has_binding(p->terms, (TcTerm)p->check[i+1]) ||
            tc_has_binding(p->terms, (TcTerm)p->check[i+2])) return true;
    for (size_t i = 0; i < p->halts; ++i)
        if (tc_has_binding(p->terms, p->halt[i])) return true;
    for (size_t i = 0; i < p->relations; ++i)
        if (tc_has_binding(p->terms, p->relation[i])) return true;
    for (size_t i = 0; i < p->constructors; ++i)
        if (tc_has_binding(p->terms, p->constructor[i].type)) return true;
    for (size_t i = 0; i < p->rules; ++i)
        if (tc_has_binding(p->terms, p->rule[i].sort) ||
            tc_has_binding(p->terms, p->rule[i].target_sort)) return true;
    return false;
}

bool tc_program_has_binding(const TcProgram *p) {
    return program_bindings(p, p->atom, p->atoms);
}

bool tc_program_needs_general_matching(const TcProgram *p) {
    for (size_t i = 0; i < p->rules; ++i)
        if (p->rule[i].selects || p->rule[i].assembles || p->rule[i].tell_choices || p->rule[i].argument_sorts) return true;
    return false;
}

bool tc_program_has_contexts(const TcProgram *p) {
    return p->collections != 0 || tc_program_has_contextual_actions(p);
}

bool tc_program_has_contextual_actions(const TcProgram *p) {
    return p->ports != 0 || p->contextual || p->cancellation.outer != 0 || p->relations != 0;
}

bool tc_program_has_normals(const TcProgram *p) {
    return p->norm_cancels != 0 || p->norm_carriers != 0;
}

/* A positional view of a sorted collection can observe allocation
 * order. Even a variable head can acquire such a constructor later.
 * Check every literal in the program, including data under binders. */
static bool private_literals(TcTerms *terms, TcTerm term) {
    if (!term) return true;
    TcTerm seen;
    if (walk_seen(terms, term, &seen)) return true;
    if (tc_kind(terms, term) == TC_ISSUED || tc_builtin_collection_kind(terms, term)) return false;
    for (uint32_t i = 0; i < tc_length(terms, term); ++i)
        if (!private_literals(terms, tc_item(terms, term, i))) return false;
    walk_record(terms, term, term);
    return true;
}

bool tc_private_issuance(TcProgram *p, const TcInterpretation *how) {
    if (how->observe != TC_OBSERVE_OUTCOMES || how->step != TC_STEP_ONE ||
        how->conditions || p->terms->issued || p->terms->digits ||
        tc_program_has_contexts(p) || tc_program_has_normals(p)) return false;
    bool issues = false;
    for (size_t i = 0; i < p->checks_len; i += 4) {
        if (p->check[i] == TC_CHECK_PROJECT) return false;
        if (p->check[i] == TC_CHECK_ISSUE) issues = true;
    }
    if (!issues) return false;
    for (size_t i = 0; i < p->rules; ++i)
        if (p->rule[i].selects || p->rule[i].assembles || p->rule[i].tell_choices) return false;
    walk_begin(p->terms);
    for (size_t i = 0; i < p->terms_len; ++i)
        if (!private_literals(p->terms, p->term[i])) return false;
    for (size_t i = 0; i < p->checks_len; i += 4)
        if (!private_literals(p->terms, (TcTerm)p->check[i+1]) ||
            !private_literals(p->terms, (TcTerm)p->check[i+2])) return false;
    for (size_t i = 0; i < p->halts; ++i)
        if (!private_literals(p->terms, p->halt[i])) return false;
    return true;
}

bool tc_private_atoms(TcTerms *terms, const TcTerm *atoms, size_t count) {
    if (!atoms) return count == 0;
    walk_begin(terms);
    for (size_t i = 0; i < count; ++i)
        if (!tc_ground(terms, atoms[i]) || !private_literals(terms, atoms[i])) return false;
    return true;
}

TcTerm tc_name_key(TcTerms *terms, TcTerm *scratch, uint32_t count) {
    uint32_t next = 0;
    /* Recording the same name twice as different variables would erase
     * aliasing. Reserve every input slot before the first assignment. */
    if (!walk_reserve(terms, terms->nodes + 1)) return 0;
    walk_begin(terms);
    for (uint32_t i = 0; i < count; ++i) {
        if (!tc_ground(terms, scratch[i])) return 0;
        scratch[i] = renumber_from(terms, scratch[i], TC_ISSUED, NULL, &next);
        if (!scratch[i]) return 0;
    }
    bool ground = false;
    if (!canonical_form(terms, scratch, &count, TC_STORE_MULTISET, &ground, NULL, NULL)) return 0;
    return tc_expression(terms, scratch, count);
}

static bool program_has_norm_head(const TcProgram *p, TcTerm head) {
    for (size_t i = 0; i < p->norm_cancels; ++i)
        if (p->norm_cancel[i].outer == head) return true;
    for (size_t i = 0; i < p->norm_carriers; ++i)
        if (p->norm_carrier[i].head == head) return true;
    return false;
}

/* The ports, laws, constructors and literals decide which terms are formed.
 * With one more of them they get another number, which no program of this
 * table of terms had before, so nothing remembered under the old number is
 * taken for the new ones. */
static void declared(TcProgram *p) {
    p->declarations = p->terms->declarations < UINT32_MAX ? ++p->terms->declarations : 0;
}

static bool norm_word_is(const char *word, const char *text, size_t len) {
    size_t wlen = strlen(word);
    return wlen == len && memcmp(word, text, len) == 0;
}

static bool norm_head_valid(const TcTerms *t, TcTerm head) {
    if (!head || head >= t->nodes) return false;
    TcKind k = tc_kind(t, head);
    if (k != TC_SYMBOL && k != TC_STRING) return false;
    if (tc_builtin_collection_kind(t, head) != TC_NOT_COLLECTION) return false;
    if (t->digits && tc_digits_name(t, head)) return false;
    if (k == TC_SYMBOL) {
        size_t len = 0;
        const char *text = tc_bytes(t, head, &len);
        if (norm_word_is("@apply", text, len) || norm_word_is("@text", text, len) ||
            norm_word_is("lam", text, len) || norm_word_is("arguments", text, len) ||
            norm_word_is("sequent", text, len) || norm_word_is("given", text, len))
            return false;
    }
    return true;
}

TcDecision tc_program_add_norm_cancel(TcProgram *p, TcNormCancel law) {
    if (!p || !law.outer || !law.inner) return TC_DECIDED_DECLINED;
    if (inverse_head(p->terms, law.outer) == law.inner) return TC_DECIDED_ADMITTED;
    if (p->terms->digits || law.outer == p->terms->quote_head || law.outer == p->terms->drop_head ||
        law.inner == p->terms->quote_head || law.inner == p->terms->drop_head) return TC_DECIDED_DECLINED;
    if (!norm_head_valid(p->terms, law.outer) || !norm_head_valid(p->terms, law.inner) || law.outer == law.inner)
        return TC_DECIDED_DECLINED;
    if (program_has_norm_head(p, law.outer)) return TC_DECIDED_DECLINED;
    if (p->norm_cancels == SIZE_MAX / sizeof(*p->norm_cancel)) return TC_DECIDED_NO_MEMORY;
    TcNormCancel *grown = realloc(p->norm_cancel, (p->norm_cancels + 1) * sizeof(*grown));
    if (!grown) return TC_DECIDED_NO_MEMORY;
    p->norm_cancel = grown;
    p->norm_cancel[p->norm_cancels++] = law;
    p->prepared_count = 0;
    p->plan_len = 0;
    declared(p);
    return TC_DECIDED_ADMITTED;
}

TcDecision tc_program_add_norm_carrier(TcProgram *p, TcNormCarrier law) {
    if (!p || p->terms->digits) return TC_DECIDED_DECLINED;
    if (law.head == p->terms->quote_head || law.head == p->terms->drop_head ||
        !norm_head_valid(p->terms, law.head) ||
        (law.kind != TC_BAG && law.kind != TC_SET && law.kind != TC_VECTOR))
        return TC_DECIDED_DECLINED;
    if (law.open && (!law.flatten || law.kind == TC_VECTOR))
        return TC_DECIDED_DECLINED;
    if (program_has_norm_head(p, law.head)) return TC_DECIDED_DECLINED;
    if (law.open) {
        for (size_t i = 0; i < p->norm_carriers; ++i)
            if (p->norm_carrier[i].open) return TC_DECIDED_DECLINED;
    }
    if (p->norm_carriers == SIZE_MAX / sizeof(*p->norm_carrier)) return TC_DECIDED_NO_MEMORY;
    TcNormCarrier *grown = realloc(p->norm_carrier, (p->norm_carriers + 1) * sizeof(*grown));
    if (!grown) return TC_DECIDED_NO_MEMORY;
    p->norm_carrier = grown;
    p->norm_carrier[p->norm_carriers++] = law;
    p->prepared_count = 0;
    p->plan_len = 0;
    declared(p);
    return TC_DECIDED_ADMITTED;
}

static bool port_room(TcProgram *p) {
    if (p->ports < p->port_slots) return true;
    if (p->port_slots > UINT32_MAX / 4) return false;
    size_t slots = p->port_slots ? 2 * p->port_slots : 16;
    uint32_t *link = realloc(p->port_link, slots * sizeof(*link));
    if (!link) return false;
    p->port_link = link;
    uint32_t *slot = calloc(slots, sizeof(*slot));
    if (!slot) return false;
    free(p->port_slot);
    p->port_slot = slot;
    p->port_slots = slots;
    for (size_t i = 0; i < p->ports; ++i) {
        size_t place = tc_head_place(p->port[i].head, slots);
        p->port_link[i] = p->port_slot[place];
        p->port_slot[place] = (uint32_t)i + 1;
    }
    return true;
}
static bool constructor_room(TcProgram *p) {
    if (p->constructors < p->constructor_slots) return true;
    if (p->constructor_slots > UINT32_MAX / 4) return false;
    size_t slots = p->constructor_slots ? 2 * p->constructor_slots : 16;
    uint32_t *link = realloc(p->constructor_link, slots * sizeof(*link));
    if (!link) return false;
    p->constructor_link = link;
    uint32_t *slot = calloc(slots, sizeof(*slot));
    if (!slot) return false;
    free(p->constructor_slot);
    p->constructor_slot = slot;
    p->constructor_slots = slots;
    for (size_t i = 0; i < p->constructors; ++i) {
        size_t place = tc_head_place(p->constructor[i].head, slots);
        p->constructor_link[i] = p->constructor_slot[place];
        p->constructor_slot[place] = (uint32_t)i + 1;
    }
    return true;
}

TcDecision tc_program_add_context_port(TcProgram *p, TcContextPort port) {
    /* The permission concerns the member places of this whole carrier.
     * A numbered port, binder body or congruence cannot grant it. */
    if (port.once && (port.port != UINT32_MAX || port.equational || port.body || port.binder_sort || port.sort))
        return TC_DECIDED_DECLINED;
    for (uint32_t i = p->port_slots ? p->port_slot[tc_head_place(port.head, p->port_slots)] : 0; i; i = p->port_link[i - 1]) {
        TcContextPort known = p->port[i - 1];
        if (known.head != port.head || known.equational != port.equational) continue;
        bool overlapping = known.port == port.port || known.port == UINT32_MAX || port.port == UINT32_MAX;
        if (!overlapping) continue;
        /* Congruence determines formation by head and port, including
         * ports selected by 'each'. A plain context can separately
         * license a descent into the body or into the whole field. */
        if (known.body != port.body && !port.equational) continue;
        if (known.body != port.body || known.once != port.once || known.sort != port.sort ||
            (known.binder_sort != port.binder_sort &&
             (port.equational || (known.binder_sort && port.binder_sort))))
            return TC_DECIDED_DECLINED;
        if (known.port == port.port && known.binder_sort == port.binder_sort)
            return TC_DECIDED_ADMITTED;
    }
    if (p->ports == p->port_cap) {
        if (p->port_cap > SIZE_MAX / 2 / sizeof(*p->port)) return TC_DECIDED_NO_MEMORY;
        size_t capacity = p->port_cap ? 2 * p->port_cap : 8;
        TcContextPort *grown = realloc(p->port, capacity * sizeof(*grown));
        if (!grown) return TC_DECIDED_NO_MEMORY;
        p->port = grown;
        p->port_cap = capacity;
    }
    if (!port_room(p)) return TC_DECIDED_NO_MEMORY;
    size_t place = tc_head_place(port.head, p->port_slots);
    p->port_link[p->ports] = p->port_slot[place];
    p->port_slot[place] = (uint32_t)p->ports + 1;
    p->port[p->ports++] = port;
    declared(p);
    return TC_DECIDED_ADMITTED;
}
TcDecision tc_program_add_collection_law(TcProgram *p, TcCollectionLaw law) {
    for (size_t i = 0; i < p->collections; ++i) {
        TcCollectionLaw known = p->collection[i];
        if (known.head == law.head)
            return known.rest == law.rest && known.unit == law.unit && known.sort == law.sort &&
                   known.kind == law.kind && known.flatten == law.flatten ?
                TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    }
    if (p->collections == SIZE_MAX / sizeof(*p->collection)) return TC_DECIDED_NO_MEMORY;
    TcCollectionLaw *grown = realloc(p->collection, (p->collections + 1) * sizeof(*grown));
    if (!grown) return TC_DECIDED_NO_MEMORY;
    p->collection = grown;
    p->collection[p->collections++] = law;
    declared(p);
    return TC_DECIDED_ADMITTED;
}

/* The place of the constructor with this head, from one, or zero. */
static uint32_t constructor_place(const TcProgram *p, TcTerm head) {
    uint32_t i = p->constructor_slots ? p->constructor_slot[tc_head_place(head, p->constructor_slots)] : 0;
    while (i && p->constructor[i - 1].head != head) i = p->constructor_link[i - 1];
    return i;
}

TcDecision tc_program_extend(TcProgram *p, TcConstructor constructor) {
    if (constructor_place(p, constructor.head)) return TC_DECIDED_DECLINED;
    if (p->constructors == p->constructor_cap) {
        if (p->constructor_cap > SIZE_MAX / 2 / sizeof(*p->constructor)) return TC_DECIDED_NO_MEMORY;
        size_t capacity = p->constructor_cap ? 2 * p->constructor_cap : 8;
        TcConstructor *grown = realloc(p->constructor, capacity * sizeof(*grown));
        if (!grown) return TC_DECIDED_NO_MEMORY;
        p->constructor = grown;
        p->constructor_cap = capacity;
    }
    if (!constructor_room(p)) return TC_DECIDED_NO_MEMORY;
    size_t place = tc_head_place(constructor.head, p->constructor_slots);
    p->constructor_link[p->constructors] = p->constructor_slot[place];
    p->constructor_slot[place] = (uint32_t)p->constructors + 1;
    p->constructor[p->constructors++] = constructor;
    return TC_DECIDED_ADMITTED;
}

void tc_program_withdraw(TcProgram *p) {
    size_t place = tc_head_place(p->constructor[--p->constructors].head, p->constructor_slots);
    p->constructor_slot[place] = p->constructor_link[p->constructors];
    declared(p);
}

TcDecision tc_program_add_constructor(TcProgram *p, TcConstructor constructor) {
    uint32_t known = constructor_place(p, constructor.head);
    if (known) {
        TcConstructor previous = p->constructor[known - 1];
        return previous.type == constructor.type && previous.fields == constructor.fields &&
               previous.dependent == constructor.dependent ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    }
    TcDecision status = tc_program_extend(p, constructor);
    if (status == TC_DECIDED_ADMITTED) declared(p);
    return status;
}

bool tc_program_set_cancellation(TcProgram *p, TcCancellation equation) {
    if (!equation.outer || equation.outer == equation.inner || !equation.inner) return false;
    if (p->cancellation.outer)
        return p->cancellation.outer == equation.outer && p->cancellation.inner == equation.inner;
    p->cancellation = equation;
    p->index.law = equation.outer;
    return true;
}

TcDecision tc_program_check_value_laws(const TcProgram *p) {
    TcTerm erased = p->cancellation.outer;
    for (size_t i = 0; i < p->collections; ++i) {
        TcCollectionLaw law = p->collection[i];
        if (law.head == erased || law.head == p->cancellation.inner) return TC_DECIDED_DECLINED;
        /* Flattening a singleton preserves its sort. A structural
         * collection of T has a different sort from a member of T. */
        if (law.flatten && tc_builtin_collection_kind(p->terms, law.head) &&
            tc_kind(p->terms, law.head) == TC_EXPRESSION) return TC_DECIDED_DECLINED;
        if (law.flatten && law.sort && tc_builtin_collection_kind(p->terms, law.rest) &&
            tc_kind(p->terms, law.rest) == TC_EXPRESSION && tc_item(p->terms, law.rest, 1) != law.sort)
            return TC_DECIDED_DECLINED;
        for (size_t j = 0; law.sort && j < p->constructors; ++j) {
            TcConstructor known = p->constructor[j];
            if (known.head == law.head && (known.dependent || known.type != law.sort))
                return TC_DECIDED_DECLINED;
        }
        if (law.rest == law.head) continue;
        bool raw = tc_builtin_collection_kind(p->terms, law.rest) == law.kind;
        for (size_t j = 0; j < p->collections; ++j) {
            TcCollectionLaw rest = p->collection[j];
            if (rest.head == law.rest)
                raw = rest.kind == law.kind && !rest.flatten && !rest.unit && rest.rest == rest.head;
        }
        if (!raw) return TC_DECIDED_DECLINED;
    }
    /* A transform selects members and splices remainders with the same
     * carrier cursor as a contextual step, including units and groups.
     * An equation with a proof direction still needs its own witnesses. */
    if (!erased) return TC_DECIDED_ADMITTED;
    for (size_t i = 0; i < p->rules; ++i)
        if (!p->rule[i].contextual) return TC_DECIDED_DECLINED;
    for (size_t i = 0; i < p->ports; ++i)
        if (!p->port[i].equational && p->port[i].head == erased) return TC_DECIDED_DECLINED;
    bool *inspects = calloc(p->terms->nodes, sizeof(*inspects));
    if (!inspects) return TC_DECIDED_NO_MEMORY;
    inspects[erased] = true;
    /* A term is interned after its children. Propagate the test once per
     * shared term, including heads that could inspect an arbitrary form. */
    for (size_t i = 1; i < p->terms->nodes; ++i) {
        TcNode node = p->terms->node[i];
        if (node.kind != TC_EXPRESSION || !node.length) continue;
        if (node.ground & TC_NODE_NUMBER) { inspects[i] = tc_digits_name(p->terms, erased); continue; }
        TcKind head = term_node(p->terms, term_item(p->terms, node.start)).kind;
        inspects[i] = head == TC_LOCAL || head == TC_UNKNOWN;
        for (uint32_t j = 0; j < node.length; ++j)
            inspects[i] = inspects[i] || inspects[term_item(p->terms, (size_t)node.start + j)];
    }
    bool accepted = true;
    for (size_t i = 0; accepted && i < p->rules; ++i) {
        const TcStoredRule *rule = &p->rule[i];
        if (rule->direction == TC_REWRITE) accepted = !inspects[p->term[rule->terms]];
    }
    free(inspects);
    return accepted ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
}
uint32_t tc_program_rules(const TcProgram *p) { return (uint32_t)p->rules; }
const TcTerm *tc_program_atoms(const TcProgram *p, size_t *n) {
    *n = p->atoms;
    return p->atoms ? p->atom : no_items;
}
const TcTerm *tc_program_halts(const TcProgram *p, size_t *n) {
    *n = p->halts;
    return p->halts ? p->halt : no_items;
}
const char *tc_program_rule_name(const TcProgram *p, uint32_t r) {
    return p->name + p->rule[r].name;
}

/* Whether every local of t is below `locals` and t mentions no unknown. */
static bool rule_term_ok(const TcTerms *t, TcTerm term, uint32_t locals) {
    if (!term) return false;
    TcNode n = term_node(t, term);
    if (n.ground) return true;
    if (n.kind == TC_LOCAL) return n.value < locals;
    if (n.kind == TC_UNKNOWN) return false;
    for (uint32_t i = 0; i < n.length; i++)
        if (!rule_term_ok(t, tc_item(t, term, i), locals)) return false;
    return true;
}

static bool push_term(TcProgram *p, TcTerm term) {
    return tc_push_u32(realloc, &p->term, &p->terms_len, &p->term_cap, term);
}

/* ---- Guards ----------------------------------------------------------------
 * A check of two terms is an equation or a guard; a guard is /=, < or <=
 * (tcalc_core.h).  The operands of < and <= are integers, a sum written
 * (+ A B) among them. */
static bool check_binary(TcCheckKind k) { return k != TC_CHECK_ISSUE && !tc_check_reads_space(k); }
static bool check_guard(TcCheckKind k) { return k != TC_CHECK_EQUAL && check_binary(k); }
static bool check_has_right(TcCheckKind k) { return check_binary(k) || k == TC_CHECK_PROJECT; }
static bool check_compares(TcCheckKind k) { return k == TC_CHECK_LESS || k == TC_CHECK_LESS_EQUAL; }

/* Whether the term is written (+ A B). */
static bool written_sum(const TcTerms *t, TcTerm term) {
    TcNode n = term_node(t, term);
    if (n.kind != TC_EXPRESSION || n.length != 3) return false;
    TcTerm head = tc_item(t, term, 0);
    if (term_node(t, head).kind != TC_SYMBOL) return false;
    size_t length = 0;
    const char *bytes = tc_bytes(t, head, &length);
    return length == 1 && bytes[0] == '+';
}

/* Marks in `bound` (or, without `mark`, finds unmarked) the locals of a term;
 * the first local not marked in *local.  False when one is unmarked. */
static bool locals_bound(const TcTerms *t, TcTerm term, bool *bound, uint32_t locals, bool mark,
                         uint32_t *local) {
    TcNode n = term_node(t, term);
    if (n.ground) return true;
    if (n.kind == TC_LOCAL) {
        if ((uint64_t)n.value >= locals) return true;   /* refused as ill-formed elsewhere */
        if (mark) bound[n.value] = true;
        if (bound[n.value]) return true;
        *local = (uint32_t)n.value;
        return false;
    }
    if (n.kind != TC_EXPRESSION) return true;
    for (uint32_t i = 0; i < n.length; i++)
        if (!locals_bound(t, tc_item(t, term, i), bound, locals, mark, local) && !mark)
            return false;
    return true;
}

/* The refusal of a guard operand: a summand that is a sum. */
static bool operand_ok(const TcTerms *t, TcCheckKind k, TcTerm operand) {
    if (!check_compares(k) || !written_sum(t, operand)) return true;
    return !written_sum(t, tc_item(t, operand, 1)) && !written_sum(t, tc_item(t, operand, 2));
}

const char *tc_rule_refusal(const TcTerms *t, const TcRule *r, uint32_t *check, uint32_t *local) {
    *check = UINT32_MAX;
    *local = UINT32_MAX;
    if (r->argument_sorts) {
        if (r->contextual || !tc_ground(t, r->argument_sorts) || tc_length(t, r->argument_sorts) != 4 ||
            !tc_length(t, tc_item(t, r->argument_sorts, 2)) || !tc_length(t, tc_item(t, r->argument_sorts, 3)))
            return "a rule needs a closed path and two lists of sorts";
        TcTerm path = tc_item(t, r->argument_sorts, 1);
        if (!tc_length(t, path)) return "the input path needs a port";
        for (uint32_t j = 0; j < tc_length(t, path); ++j) {
            TcTerm index = tc_item(t, path, j);
            if (tc_kind(t, index) != TC_INTEGER || tc_value(t, index) < 0 ||
                tc_value(t, index) > UINT32_MAX)
                return "input positions must be nonnegative integer indices";
        }
        if ((uint64_t)tc_value(t, tc_item(t, path, 0)) >= (uint64_t)r->takes + r->reads)
            return "the input port does not name a take or read pattern";
    }
    bool guards = false, bindings = false;
    for (uint32_t i = 0; i < r->checks; i++) {
        guards |= check_guard(r->check[i].kind);
        bindings |= tc_check_binds(r->check[i].kind);
    }
    if (!guards && !bindings) return NULL;
    bool *bound = calloc(r->locals ? r->locals : 1, sizeof *bound);
    if (!bound) return "out of memory";
    uint32_t unused = 0;
    for (uint32_t i = 0; i < r->takes; i++) (void)locals_bound(t, r->take[i], bound, r->locals, true, &unused);
    for (uint32_t i = 0; i < r->reads; i++) (void)locals_bound(t, r->read[i], bound, r->locals, true, &unused);
    /* A result is a new binding in the continuation. It may not solve
     * a variable of an input, of a tell, or of its own defining query. */
    bool *seen = calloc(bindings && r->locals ? r->locals : 1, sizeof *seen);
    if (!seen) { free(bound); return "out of memory"; }
    for (uint32_t i = 0; bindings && i < 2 * r->tells; ++i)
        (void)locals_bound(t, r->tell[i], seen, r->locals, true, &unused);
    const char *why = NULL;
    for (uint32_t i = 0; !why && i < r->checks; i++) {
        TcCheck c = r->check[i];
        if (bindings && c.kind != TC_CHECK_ISSUE) (void)locals_bound(t, c.left, seen, r->locals, true, &unused);
        if (tc_check_binds(c.kind)) {
            *check = i;
            TcTerm output = c.kind == TC_CHECK_ISSUE ? c.left : c.right;
            uint32_t slot = tc_index(t, output);
            if (tc_kind(t, output) != TC_LOCAL || slot >= r->locals || seen[slot] || bound[slot])
                why = c.kind == TC_CHECK_ISSUE ? "fresh binds a new local for the following clauses" :
                                                "a collection binds a new local for the following clauses";
            else bound[slot] = true;
            continue;
        }
        if (bindings && check_binary(c.kind)) (void)locals_bound(t, c.right, seen, r->locals, true, &unused);
        if (!check_guard(c.kind)) continue;
        *check = i;
        if (!operand_ok(t, c.kind, c.left) || !operand_ok(t, c.kind, c.right))
            why = "a summand of a sum (+ A B) is no sum";
        else if (r->quantified_guards && c.kind == TC_CHECK_DIFFERENT)
            continue; /* trial unification undoes these locals */
        else if (!locals_bound(t, c.left, bound, r->locals, false, local) ||
                 !locals_bound(t, c.right, bound, r->locals, false, local))
            why = "a guard reads a variable that no take or read pattern of its transform binds";
    }
    free(seen);
    free(bound);
    if (!why) *check = UINT32_MAX;
    return why;
}

/* Whether two stored rules are equal up to renaming: their locals are numbered
 * by first appearance, so this is equality of their terms and checks. */
static bool same_rule(const TcProgram *p, const TcStoredRule *a, const TcStoredRule *b) {
    if (a->takes != b->takes || a->reads != b->reads || a->tells != b->tells ||
        a->check_count != b->check_count || a->makes != b->makes || a->locals != b->locals ||
        a->contextual != b->contextual || a->direction != b->direction || a->sort != b->sort ||
        a->target_sort != b->target_sort || a->argument_sorts != b->argument_sorts)
        return false;
    size_t terms = (size_t)a->takes + a->reads + 2 * (size_t)a->tells + a->makes;
    for (size_t i = 0; i < terms; i++)
        if (p->term[a->terms + i] != p->term[b->terms + i]) return false;
    for (size_t i = 0; i < 4 * (size_t)a->check_count; i++)
        if (p->check[4 * (size_t)a->checks + i] != p->check[4 * (size_t)b->checks + i]) return false;
    return true;
}

static uint32_t first_equal_rule(const TcProgram *p, const TcStoredRule *rule, size_t preceding) {
    for (size_t i = 0; i < preceding; ++i)
        if (same_rule(p, &p->rule[i], rule)) return (uint32_t)i;
    return (uint32_t)preceding;
}

uint32_t tc_program_rule_alpha_class(const TcProgram *p, size_t index) {
    if (!p || index >= p->rules) return UINT32_MAX;
    TcStoredRule rule = p->rule[index];
    return first_equal_rule(p, &rule, index);
}

/* Whether a match of the left side can leave a variable of the sort open: one that the left side does not have, or
 * one that may stand only in an argument of an applied variable. */
static bool leaves_sort_open(const TcTerms *t, const TcRule *r) {
    if (!r->contextual || !r->sort || term_node(t, r->sort).ground) return false;
    for (uint32_t i = 0; i < r->takes; ++i)
        if (term_node(t, r->take[i]).binder_flags & TC_INFO_HAS_APPLICATION) return true;
    bool *given = calloc(r->locals ? r->locals : 1, sizeof *given);
    if (!given) return true;
    uint32_t missing = 0;
    for (uint32_t i = 0; i < r->takes; ++i) (void)locals_bound(t, r->take[i], given, r->locals, true, &missing);
    bool open = !locals_bound(t, r->sort, given, r->locals, false, &missing);
    free(given);
    return open;
}

static ProgramView program_view(const TcProgram *p);

static bool store_rule(TcProgram *p, const TcRule *r, bool symmetric) {
    TcTerm target_sort = r->target_sort ? r->target_sort : r->sort;
    if (target_sort != r->sort && (!r->sort || !r->contextual || r->direction != TC_REWRITE)) return false;
    if ((r->takes && !r->take) || (r->reads && !r->read) || (r->tells && !r->tell) ||
        (r->checks && !r->check) || (r->makes && !r->make)) return false;
    const TcTerm *take = r->take ? r->take : no_items;
    const TcTerm *read = r->read ? r->read : no_items;
    const TcTerm *tell = r->tell ? r->tell : no_items;
    const TcCheck *check = r->check ? r->check : no_checks;
    const TcTerm *make = r->make ? r->make : no_items;
    TcTerms *t = p->terms;
    if (r->sort && (!rule_term_ok(t, r->sort, r->locals) || !rule_term_ok(t, target_sort, r->locals)))
        return false;
    for (uint32_t i = 0; i < r->takes; i++) if (!rule_term_ok(t, take[i], r->locals)) return false;
    for (uint32_t i = 0; i < r->reads; i++) if (!rule_term_ok(t, read[i], r->locals)) return false;
    for (uint32_t i = 0; i < 2 * r->tells; i++) if (!rule_term_ok(t, tell[i], r->locals)) return false;
    for (uint32_t i = 0; i < r->makes; i++) if (!rule_term_ok(t, make[i], r->locals)) return false;
    for (uint32_t i = 0; i < r->checks; i++) {
        const TcCheck *c = &check[i];
        if (!rule_term_ok(t, c->left, r->locals)) return false;
        if (check_has_right(c->kind) && !rule_term_ok(t, c->right, r->locals)) return false;
    }
    {
        uint32_t guard = 0, local = 0;
        if (tc_rule_refusal(t, r, &guard, &local)) return false;
    }
    TcStoredRule s = {
        .name = (uint32_t)p->name_len, .terms = (uint32_t)p->terms_len,
        .checks = (uint32_t)(p->checks_len / 4), .takes = r->takes, .reads = r->reads,
        .tells = r->tells, .check_count = r->checks, .makes = r->makes,
        .contextual = r->contextual, .direction = r->direction, .sort = r->sort, .target_sort = target_sort,
        .open_sort = leaves_sort_open(t, r),
        .argument_sorts = r->argument_sorts,
    };
    /* Contexts supply their own selected view. Ordinary transforms can
     * ask for the same choices directly on their take and read ports. */
    if (!r->contextual) {
        ProgramView carriers = program_view(p);
        for (uint32_t i = 0; i < 2 * r->tells && !s.tell_choices; ++i) {
            TcDecision status = tc_collection_pattern(t, &carriers, tell[i]);
            if (status == TC_DECIDED_ADMITTED) s.tell_choices = true;
            else if (status != TC_DECIDED_DECLINED) return false;
        }
        for (uint32_t i = 0; i < r->takes + r->reads + r->makes; ++i) {
            bool input = i < r->takes + r->reads;
            TcTerm term = i < r->takes ? take[i] : input ? read[i - r->takes] : make[i - r->takes - r->reads];
            if (input ? s.selects : s.assembles) continue;
            TcDecision status = tc_collection_pattern(t, &carriers, term);
            if (status == TC_DECIDED_ADMITTED) {
                if (input) s.selects = true;
                else s.assembles = true;
            } else if (status != TC_DECIDED_DECLINED) return false;
        }
    }
    /* the locals renumbered by first appearance, in the order take, read, tell,
     * check, make */
    uint32_t *map = calloc(r->locals ? r->locals : 1, sizeof *map), next = 0;
    if (!map) return false;
    bool ok = true;
    const char *name = r->name ? r->name : "";
    size_t name_length = strlen(name);
    for (size_t i = 0; ok && i <= name_length; i++)
        ok = tc_push_char(realloc, &p->name, &p->name_len, &p->name_cap, name[i]);
    for (uint32_t i = 0; ok && i < r->takes; i++) {
        TcTerm u = symmetric ? renumber(t, take[i], TC_LOCAL, map, &next) : take[i];
        ok = u && push_term(p, u);
    }
    for (uint32_t i = 0; ok && i < r->reads; i++) {
        TcTerm u = symmetric ? renumber(t, read[i], TC_LOCAL, map, &next) : read[i];
        ok = u && push_term(p, u);
    }
    for (uint32_t i = 0; ok && i < 2 * r->tells; i++) {
        TcTerm u = symmetric ? renumber(t, tell[i], TC_LOCAL, map, &next) : tell[i];
        ok = u && push_term(p, u);
    }
    for (uint32_t i = 0; ok && i < r->checks; i++) {
        const TcCheck *c = &check[i];
        TcTerm left = symmetric ? renumber(t, c->left, TC_LOCAL, map, &next) : c->left;
        TcTerm right = 0;
        if (check_has_right(c->kind))
            right = symmetric ? renumber(t, c->right, TC_LOCAL, map, &next) : c->right;
        uint64_t words[4] = {(uint64_t)c->kind, left, right, c->count};
        ok = left && (right || !check_has_right(c->kind));
        for (int k = 0; ok && k < 4; k++)
            ok = tc_push_u64(realloc, &p->check, &p->checks_len, &p->check_cap, words[k]);
    }
    for (uint32_t i = 0; ok && i < r->makes; i++) {
        TcTerm u = symmetric ? renumber(t, make[i], TC_LOCAL, map, &next) : make[i];
        ok = u && push_term(p, u);
    }
    if (ok && symmetric && r->sort) {
        s.sort = renumber(t, r->sort, TC_LOCAL, map, &next);
        s.target_sort = target_sort == r->sort ? s.sort : renumber(t, target_sort, TC_LOCAL, map, &next);
        ok = s.sort && s.target_sort;
    }
    free(map);
    s.locals = symmetric ? next : r->locals;
    /* A contextual proof cites a particular declaration occurrence,
     * even if another declaration has an alpha-equivalent body. */
    s.same = symmetric && ok && !s.contextual
           ? first_equal_rule(p, &s, p->rules) : (uint32_t)p->rules;
    if (ok && tc_push_rule(realloc, &p->rule, &p->rules, &p->rule_cap, s)) {
        p->contextual |= r->contextual;
        p->equations |= r->direction != TC_REWRITE;
        return true;
    }
    p->name_len = s.name;   /* nothing of the refused rule stays */
    p->terms_len = s.terms;
    p->checks_len = 4 * (size_t)s.checks;
    return false;
}

bool tc_program_add_rule(TcProgram *p, const TcRule *r) {
    return store_rule(p, r, true);
}

TcSpelling tc_program_spellings(const TcProgram *program) { return program->spellings; }

void tc_rule_spellings(TcProgram *p, TcSpelling products) {
    if (p->rules) p->rule[p->rules - 1].products = products;
}

void tc_rule_surroundings(TcProgram *p, uint32_t count, TcSpelling products) {
    if (!p->rules) return;
    p->rule[p->rules - 1].products = products;
    p->rule[p->rules - 1].surrounding = count;
}

bool tc_program_add_ordered_rule(TcProgram *p, const TcRule *r) {
    return store_rule(p, r, false);
}

/* Whether t mentions no local (an atom may mention unknowns of the state). */
static bool state_term_ok(const TcTerms *t, TcTerm term) {
    if (!term) return false;
    TcNode n = term_node(t, term);
    if (n.ground || n.kind == TC_UNKNOWN) return true;
    if (n.kind == TC_LOCAL) return false;
    for (uint32_t i = 0; i < n.length; i++)
        if (!state_term_ok(t, tc_item(t, term, i))) return false;
    return true;
}

bool tc_program_add_atom(TcProgram *p, TcTerm atom) {
    if (!state_term_ok(p->terms, atom)) return false;
    return tc_push_u32(realloc, &p->atom, &p->atoms, &p->atom_cap, atom);
}

bool tc_add_occurrence(TcProgram *p, TcTerm term, TcSpelling spelling) {
    if (!tc_program_add_atom(p, term)) return false;
    if (tc_has_binding(p->terms, term))
        p->spellings = tc_spell_cons(p->terms, p->spellings, term, spelling);
    return !p->terms->failed;
}

/* An atom whose presence ends a run: a state that holds it is an outcome. */
bool tc_program_add_halt(TcProgram *p, TcTerm atom) {
    if (!state_term_ok(p->terms, atom) || !term_node(p->terms, atom).ground) return false;
    return tc_push_u32(realloc, &p->halt, &p->halts, &p->halt_cap, atom);
}

/* A program as one exploration reads it: its pools, borrowed.  A rule's terms
 * are consecutive: its take patterns, its read patterns, its tells (two terms
 * an equation), its made atoms. */
static ProgramView program_view(const TcProgram *p) {
    return (ProgramView){.object_signature = p->object_signature, .declarations = p->declarations,
                         .rule = p->rule, .rules = p->rules, .term = p->term, .terms = p->terms_len,
                         .check = p->check, .checks = p->checks_len, .name = p->name,
                         .prepared = p->prepared, .prepared_count = p->prepared_count,
                         .plan = p->plan, .plan_len = p->plan_len, .halt = p->halt, .halts = p->halts,
                         .port = p->port, .ports = p->ports,
                         .port_slot = p->port_slot, .port_link = p->port_link, .port_slots = p->port_slots,
                         .constructor_slot = p->constructor_slot, .constructor_link = p->constructor_link,
                         .constructor_slots = p->constructor_slots, .collection = p->collection,
                         .collections = p->collections, .constructor = p->constructor, .constructors = p->constructors,
                         .norm_cancel = p->norm_cancel, .norm_cancels = p->norm_cancels,
                         .norm_carrier = p->norm_carrier, .norm_carriers = p->norm_carriers,
                         .cancellation = p->cancellation, .contextual = p->contextual, .equations = p->equations,
                         .relation = p->relation, .relations = p->relations, .facts = &p->facts,
                         .index = &p->index};
}

ProgramView tc_program_view(const TcProgram *p) { return program_view(p); }

bool tc_program_declare_objects(TcProgram *p, TcTerm signature) {
    if (p->object_signature || !signature) return false;
    p->object_signature = signature;
    declared(p);
    return true;
}

TcDecision tc_program_add_relation_table(TcProgram *p, TcTerm table) {
    TcTerms *terms = p->terms;
    if (tc_length(terms, table) < 3 || !tc_ground(terms, table)) return TC_DECIDED_DECLINED;
    TcTerm name = tc_item(terms, table, 1), sorts = tc_item(terms, table, 2);
    for (size_t i = 0; i < p->relations; ++i) {
        TcTerm known = p->relation[i];
        if (name == tc_item(terms, known, 1) && tc_same_signature(terms, sorts, tc_item(terms, known, 2)))
            return known == table ? TC_DECIDED_ADMITTED : TC_DECIDED_DECLINED;
    }
    return tc_push_u32(realloc, &p->relation, &p->relations, &p->relation_cap, table) ?
        TC_DECIDED_ADMITTED : TC_DECIDED_NO_MEMORY;
}

TcDecision tc_program_check_relation_tables(TcProgram *p) {
    ProgramView program = program_view(p);
    uint64_t remaining = UINT64_MAX;
    for (size_t i = 0; i < program.relations; ++i) {
        TcDecision status = tc_check_relation_definition(p->terms, &program, program.relation[i], &remaining);
        if (status != TC_DECIDED_ADMITTED) return status;
    }
    return TC_DECIDED_ADMITTED;
}

static inline TcStoredRule rule_at(const ProgramView *v, uint32_t rule) { return v->rule[rule]; }
/* Pattern k: the takes, then the reads. */
static inline TcTerm pattern_at(const ProgramView *v, const TcStoredRule *r, uint32_t k) {
    return v->term[r->terms + k];
}
static inline TcTerm tell_at(const ProgramView *v, const TcStoredRule *r, uint32_t i) {
    return v->term[r->terms + r->takes + r->reads + i];
}
static inline TcTerm make_at(const ProgramView *v, const TcStoredRule *r, uint32_t k) {
    return v->term[r->terms + r->takes + r->reads + 2 * r->tells + k];
}
static inline TcCheck check_at(const ProgramView *v, const TcStoredRule *r, uint32_t i) {
    const uint64_t *w = v->check + 4 * ((size_t)r->checks + i);
    return (TcCheck){(TcCheckKind)w[0], (TcTerm)w[1], (TcTerm)w[2], w[3]};
}

/* ---- One store, grown by delta (section 7, tcalc_delta.c) ------------------
 * A run by delta has a line of versions, each holding the one before: the
 * store is kept as a log of its atoms in the order they arrive, and a version
 * is a length of the log.  A run's list and each key node of an index list
 * their atoms the latest first, so that the atoms of an earlier version are
 * those below its length. */
typedef struct {
    TcTerm *atom; size_t atoms, atom_cap;         /* the store, in arrival order          */
    uint32_t *member; size_t member_cap;          /* the atoms as a set: term ids, 0 empty */
    uint32_t *list; size_t lists, list_cap;       /* 2 words a run: 1 when its list is kept,
                                                     its latest entry + 1                 */
    uint32_t *filled; size_t filleds, filled_cap; /* per index (tcalc_store.c, runs and
                                                     indexes): 1 when its atoms are kept  */
    uint32_t *node; size_t node_words, node_cap;  /* per key node (tcalc_store.c): its
                                                     latest entry + 1                     */
    uint32_t *entry; size_t entries, entry_cap;   /* 2 words an entry: the atom's position,
                                                     the entry before + 1 (0 none)        */
    uint32_t *post; size_t posts, post_cap;       /* per split (tcalc_store.c): the latest
                                                     entry of its postings + 1           */
    uint32_t *place; size_t place_cap, places;    /* (head, length, path, key) -> the last
                                                     join there + 1: 5 words a slot, head 0
                                                     empty (tcalc_delta.c, joins)          */
    uint32_t *join; size_t joins, join_cap;       /* 3 words a join: rule, pattern, the
                                                     place's join before + 1               */
    uint32_t *stamp; size_t stamps, stamp_cap;    /* per join: the last step it was met     */
    uint32_t *wild; size_t wilds, wild_cap;       /* 2 words: rule, pattern of no fixed
                                                     head                                  */
    uint32_t *todo; size_t todos, todo_cap;       /* the joins a step meets                */
    uint32_t step;                                /* the steps after the first, counted    */
} DeltaStore;

/* A cursor over the atoms of the one store a probe meets (tcalc_delta.c), at
 * positions lo .. hi-1, the latest first: a run's list or a key node's, or
 * every position. */
typedef struct {
    uint32_t lo, hi;    /* the window                                     */
    bool scan;          /* every position                                 */
    uint32_t at;        /* scan: the next position + 1                    */
    uint32_t entry;     /* the list's next entry + 1, 0 when none is left */
} DeltaCursor;

static void delta_free(DeltaStore *s) {
    free(s->atom); free(s->member); free(s->list); free(s->filled); free(s->node); free(s->entry); free(s->post);
    free(s->place); free(s->join); free(s->stamp); free(s->wild); free(s->todo);
}

/* ---- What an exploration leaves (section 7) ------------------------------- */

struct TcOutcomes {
    TcSpelling spellings;
    TcTerm steps;
    bool invalid_steps;
    TcTerm *atom; size_t atoms, atom_cap;        /* the atoms of every listed state */
    TcRunEdit *edit; size_t edits;               /* optional changes between states */
    uint32_t *start; size_t starts, start_cap;  /* outcome i: atoms start[i] .. */
    uint32_t *size;  size_t sizes, size_cap;
    uint32_t *amb_start; size_t ambs, amb_cap;  /* ambiguous states            */
    uint32_t *amb_size;  size_t amb_sizes, amb_size_cap;
    uint64_t *amb_matches; size_t amb_match_len, amb_match_cap;
    size_t outcomes;
    bool finished, memory_ok, cyclic, decider_failed, disagreed;
    uint64_t states, work;
    uint64_t unifications, atoms_met, matches, atoms_stored, patterns_tried, identity_work,
             indexes;   /* work counted */
    uint64_t view_probes, own_probes;   /* the probes each store answered */
    uint64_t shortcuts_agreed[TC_SHORTCUT_POINTS], shortcuts_disagreements[TC_SHORTCUT_POINTS],
             shortcuts_uncovered[TC_SHORTCUT_POINTS];   /* the comparisons of shortcuts */
};

/* Lists a state's atoms (an outcome, a state of a run, or an ambiguous one),
 * in canonical order (store_atoms). */
static bool list_state(TcOutcomes *o, const Trie *tr, const Places *p, const TcTerms *t, uint32_t atoms,
                       const TcTerm *loose, const TcTerm *shape, uint32_t looses, bool ambiguous,
                       uint64_t matches) {
    uint32_t start = (uint32_t)o->atoms;
    if (!store_atoms(tr, p, t, atoms, loose, shape, looses, &o->atom, &o->atoms, &o->atom_cap)) return false;
    uint32_t size = (uint32_t)(o->atoms - start);
    /* counted once it is stored whole: memory may run out in between */
    if (ambiguous)
        return tc_push_u32(realloc, &o->amb_size, &o->amb_sizes, &o->amb_size_cap, size) &&
               tc_push_u64(realloc, &o->amb_matches, &o->amb_match_len, &o->amb_match_cap, matches) &&
               tc_push_u32(realloc, &o->amb_start, &o->ambs, &o->amb_cap, start);
    if (!tc_push_u32(realloc, &o->start, &o->starts, &o->start_cap, start) ||
        !tc_push_u32(realloc, &o->size, &o->sizes, &o->size_cap, size)) return false;
    o->outcomes++;
    return true;
}

/* A structural order on terms: by kind, then by value, bytes or items, never
 * by term id, so that it does not depend on the order terms were made in. */
static int term_order(const TcTerms *t, TcTerm a, TcTerm b) {
    if (a == b) return 0;
    const TcNode *x = node_of(t, a), *y = node_of(t, b);
    if (x->kind == TC_BIG_INTEGER || y->kind == TC_BIG_INTEGER) {
        TcKind left = x->kind == TC_BIG_INTEGER ? TC_INTEGER : (TcKind)x->kind;
        TcKind right = y->kind == TC_BIG_INTEGER ? TC_INTEGER : (TcKind)y->kind;
        if (left != right) return left < right ? -1 : 1;
        return integer_order(t, a, 0, b, 0);
    }
    if (x->kind != y->kind) return x->kind < y->kind ? -1 : 1;
    if (x->kind == TC_SYMBOL || x->kind == TC_STRING) {
        size_t la = 0, lb = 0;
        const char *ba = tc_bytes(t, a, &la), *bb = tc_bytes(t, b, &lb);
        size_t n = la < lb ? la : lb;
        int c = n ? memcmp(ba, bb, n) : 0;
        if (c) return c < 0 ? -1 : 1;
    } else if (x->kind == TC_EXPRESSION) {
        if (x->ground & y->ground & TC_NODE_NUMBER) return tc_digits_order(t, a, b);
        uint32_t n = x->length < y->length ? x->length : y->length;
        for (uint32_t i = 0; i < n; i++) {
            int c = term_order(t, tc_item(t, a, i), tc_item(t, b, i));
            if (c) return c;
        }
    } else if (x->value != y->value) {   /* integer, local, unknown */
        return x->value < y->value ? -1 : 1;
    }
    return x->length < y->length ? -1 : x->length > y->length;
}

int tc_term_order(const TcTerms *terms, TcTerm a, TcTerm b) { return term_order(terms, a, b); }

/* Ordinary expression wrappers are ordered by their children. A
 * packed numeral has its own comparison and must stay intact. */
typedef struct { const TcTerms *terms; } CollectionTerms;

static uint64_t collection_frame(const void *view, uint32_t id, uint32_t *child) {
    const CollectionTerms *collection = view;
    const TcTerms *terms = collection->terms;
    const TcNode *node = node_of(terms, id);
    if (node->kind != TC_EXPRESSION || (node->ground & TC_NODE_NUMBER)) return 0;
    if (node->length == 1) {
        *child = tc_item(terms, id, 0);
        return 1;
    }
    if (node->length != 2) return 0;
    *child = tc_item(terms, id, 1);
    return UINT64_C(2) + tc_item(terms, id, 0);
}

static int collection_order(const TcTerms *terms, CettaMamSpines *memo, TcTerm a, TcTerm b) {
    CollectionTerms view = {terms};
    cetta_mam_cancel_spines(memo, &view, collection_frame, &a, &b);
    return term_order(terms, a, b);
}

/* Sorts terms by term_order (merge sort, stable); false when memory ran out. */
bool tc_sort_terms(const TcTerms *t, TcTerm *items, uint32_t n) {
    TcTerm *tmp = malloc((n ? n : 1) * sizeof *tmp);
    if (!tmp) return false;
    CettaMamSpines memo = {.count = n};
    for (size_t width = 1; width < n; width *= 2) {
        for (size_t lo = 0; lo < n; lo += 2 * width) {
            size_t mid = lo + width < n ? lo + width : n;
            size_t hi = lo + 2 * width < n ? lo + 2 * width : n;
            size_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi)
                tmp[k++] = collection_order(t, &memo, items[i], items[j]) <= 0 ? items[i++] : items[j++];
            while (i < mid) tmp[k++] = items[i++];
            while (j < hi) tmp[k++] = items[j++];
        }
        memcpy(items, tmp, n * sizeof *items);
    }
    free(memo.slots);
    free(tmp);
    return true;
}

/* ---- Construction-time normalization laws (a) + (b) ----------------------- */

static bool tc_terms_activate_norms(TcTerms *t, const TcNormCancel *cancels, size_t ncancels,
                                    const TcNormCarrier *carriers, size_t ncarriers) {
    size_t total = ncancels + ncarriers;
    if (!total) {
        if (t->norm_count) {
            t->norm_count = 0;
            t->norm_open_idx = UINT32_MAX;
            tc_terms_reset_binder(t);
        }
        return true;
    }
    if (total > UINT32_MAX) { t->failed = true; return false; }
    if (total > TC_NORM_INLINE) {
        size_t need = total - TC_NORM_INLINE;
        if (need > t->norm_extra_cap) {
            TcNormEntry *grown = realloc(t->norm_extra, need * sizeof *grown);
            if (!grown) { t->failed = true; return false; }
            t->norm_extra = grown;
            t->norm_extra_cap = need;
        }
    }
    tc_terms_reset_binder(t);
    uint32_t idx = 0;
    uint32_t open_idx = UINT32_MAX;
    for (size_t i = 0; cancels && i < ncancels; ++i) {
        TcNormEntry e = {
            .head = cancels[i].outer,
            .aux = cancels[i].inner,
            .norm_kind = TC_NORM_CANCEL,
        };
        if (idx < TC_NORM_INLINE) t->norm_inline[idx] = e;
        else if (t->norm_extra) t->norm_extra[idx - TC_NORM_INLINE] = e;
        ++idx;
    }
    for (size_t i = 0; carriers && i < ncarriers; ++i) {
        TcNormEntry e = {
            .head = carriers[i].head,
            .aux = carriers[i].unit,
            .norm_kind = TC_NORM_CARRIER,
            .coll_kind = (uint8_t)carriers[i].kind,
            .flatten = carriers[i].flatten,
            .open = carriers[i].open,
        };
        if (carriers[i].open) open_idx = idx;
        if (idx < TC_NORM_INLINE) t->norm_inline[idx] = e;
        else if (t->norm_extra) t->norm_extra[idx - TC_NORM_INLINE] = e;
        ++idx;
    }
    t->norm_count = idx;
    t->norm_open_idx = open_idx;
    return true;
}

static bool tc_terms_push_norms(TcTerms *t, TcNormSnapshot *saved,
                                const TcNormCancel *cancels, size_t ncancels,
                                const TcNormCarrier *carriers, size_t ncarriers) {
    uint32_t old_count = t->norm_count;
    uint32_t old_open = t->norm_open_idx;
    TcNormEntry old_inline[TC_NORM_INLINE];
    uint32_t inl = old_count < TC_NORM_INLINE ? old_count : TC_NORM_INLINE;
    for (uint32_t i = 0; i < inl; ++i) old_inline[i] = t->norm_inline[i];
    if (old_count <= TC_NORM_INLINE) {
        if (!tc_terms_activate_norms(t, cancels, ncancels, carriers, ncarriers)) return false;
        saved->count = old_count;
        saved->open_idx = old_open;
        for (uint32_t i = 0; i < inl; ++i) saved->inline_entries[i] = old_inline[i];
        saved->extra_len = 0;
        return true;
    }
    size_t extra_n = (size_t)(old_count - TC_NORM_INLINE);
    TcNormEntry *copy = malloc(extra_n * sizeof *copy);
    if (!copy) { t->failed = true; return false; }
    if (t->norm_extra) memcpy(copy, t->norm_extra, extra_n * sizeof *copy);
    if (!tc_terms_activate_norms(t, cancels, ncancels, carriers, ncarriers)) {
        free(copy);
        return false;
    }
    saved->count = old_count;
    saved->open_idx = old_open;
    for (uint32_t i = 0; i < inl; ++i) saved->inline_entries[i] = old_inline[i];
    free(saved->extra);
    saved->extra = copy;
    saved->extra_len = extra_n;
    return true;
}

static void tc_terms_pop_norms(TcTerms *t, const TcNormSnapshot *saved) {
    bool changed = t->norm_count != saved->count || t->norm_open_idx != saved->open_idx || t->norm_count != 0;
    t->norm_count = saved->count;
    t->norm_open_idx = saved->open_idx;
    uint32_t inl = saved->count < TC_NORM_INLINE ? saved->count : TC_NORM_INLINE;
    for (uint32_t i = 0; i < inl; ++i) t->norm_inline[i] = saved->inline_entries[i];
    if (saved->extra_len && saved->extra && t->norm_extra && saved->extra_len <= t->norm_extra_cap)
        memcpy(t->norm_extra, saved->extra, saved->extra_len * sizeof *saved->extra);
    if (changed) tc_terms_reset_binder(t);
}

static bool find_norm_entry(const TcTerms *t, TcTerm head, TcNormEntry *out) {
    for (uint32_t i = 0; i < t->norm_count; ++i) {
        TcNormEntry e = tc_norm_entry_at(t, i);
        if (e.head == head) { *out = e; return true; }
    }
    return false;
}

static bool sort_terms_with_spellings(const TcTerms *t, TcTerm *items, TcSpelling *sps, uint32_t n) {
    if (n <= 1) return true;
    if (n <= 16) {
        for (uint32_t i = 1; i < n; ++i) {
            TcTerm v = items[i];
            TcSpelling sv = sps ? sps[i] : 0;
            uint32_t j = i;
            while (j > 0 && term_order(t, items[j - 1], v) > 0) {
                items[j] = items[j - 1];
                if (sps) sps[j] = sps[j - 1];
                --j;
            }
            items[j] = v;
            if (sps) sps[j] = sv;
        }
        return true;
    }
    if (!sps) return tc_sort_terms(t, items, n);
    TcTerm *tmp_t = malloc(n * sizeof *tmp_t);
    TcSpelling *tmp_s = malloc(n * sizeof *tmp_s);
    if (!tmp_t || !tmp_s) { free(tmp_t); free(tmp_s); return false; }
    for (uint32_t width = 1; width < n; width *= 2) {
        for (uint32_t lo = 0; lo < n; lo += 2 * width) {
            uint32_t mid = lo + width < n ? lo + width : n;
            uint32_t hi = lo + 2 * width < n ? lo + 2 * width : n;
            uint32_t i = lo, j = mid, k = lo;
            while (i < mid && j < hi) {
                if (term_order(t, items[i], items[j]) <= 0) {
                    tmp_t[k] = items[i]; tmp_s[k] = sps[i]; ++i; ++k;
                } else {
                    tmp_t[k] = items[j]; tmp_s[k] = sps[j]; ++j; ++k;
                }
            }
            while (i < mid) { tmp_t[k] = items[i]; tmp_s[k] = sps[i]; ++i; ++k; }
            while (j < hi) { tmp_t[k] = items[j]; tmp_s[k] = sps[j]; ++j; ++k; }
        }
        memcpy(items, tmp_t, n * sizeof *items);
        memcpy(sps, tmp_s, n * sizeof *sps);
    }
    free(tmp_t);
    free(tmp_s);
    return true;
}

static TcTerm finish_carrier(TcTerms *t, TcNormEntry e, TcTerm *buf, uint32_t m) {
    if (m == 0) return e.aux ? e.aux : expression(t, &e.head, 1);
    if (m == 1 && e.flatten) return buf[1];
    if ((e.coll_kind == TC_BAG || e.coll_kind == TC_SET) && m > 1) {
        if (!sort_terms_with_spellings(t, buf + 1, NULL, m)) {
            t->failed = true;
            return 0;
        }
    }
    if (e.coll_kind == TC_SET && m > 1) {
        uint32_t uniq = 1;
        for (uint32_t i = 2; i <= m; ++i)
            if (buf[i] != buf[uniq]) buf[++uniq] = buf[i];
        m = uniq;
        if (m == 1 && e.flatten) return buf[1];
    }
    buf[0] = e.head;
    return expression(t, buf, m + 1);
}

static TcTerm normalize_carrier_expr(TcTerms *t, TcNormEntry e, const TcTerm *items, uint32_t count) {
    size_t total = 0;
    for (uint32_t i = 1; i < count; ++i) {
        TcTerm child = items[i];
        if (e.flatten) {
            const TcNode *cn = node_of(t, child);
            if (cn->kind == TC_EXPRESSION && cn->length >= 1 && tc_read_item(t, cn->start) == e.head) {
                for (uint32_t j = 1; j < cn->length; ++j) {
                    TcTerm sub = tc_read_item(t, cn->start + j);
                    if (e.aux && sub == e.aux) continue;
                    ++total;
                }
                continue;
            }
        }
        if (e.aux && child == e.aux) continue;
        ++total;
    }
    if (total > UINT32_MAX - 1) { t->failed = true; return 0; }
    if (total == 0) return e.aux ? e.aux : expression(t, &e.head, 1);
    if (total <= 63) {
        TcTerm buf[64] = {0};
        uint32_t m = 0;
        for (uint32_t i = 1; i < count; ++i) {
            TcTerm child = items[i];
            if (e.flatten) {
                const TcNode *cn = node_of(t, child);
                if (cn->kind == TC_EXPRESSION && cn->length >= 1 && tc_read_item(t, cn->start) == e.head) {
                    for (uint32_t j = 1; j < cn->length; ++j) {
                        TcTerm sub = tc_read_item(t, cn->start + j);
                        if (e.aux && sub == e.aux) continue;
                        buf[++m] = sub;
                    }
                    continue;
                }
            }
            if (e.aux && child == e.aux) continue;
            buf[++m] = child;
        }
        return finish_carrier(t, e, buf, m);
    }
    TcTerm *heap = malloc((total + 1) * sizeof *heap);
    if (!heap) { t->failed = true; return 0; }
    uint32_t m = 0;
    for (uint32_t i = 1; i < count; ++i) {
        TcTerm child = items[i];
        if (e.flatten) {
            const TcNode *cn = node_of(t, child);
            if (cn->kind == TC_EXPRESSION && cn->length >= 1 && tc_read_item(t, cn->start) == e.head) {
                for (uint32_t j = 1; j < cn->length; ++j) {
                    TcTerm sub = tc_read_item(t, cn->start + j);
                    if (e.aux && sub == e.aux) continue;
                    heap[++m] = sub;
                }
                continue;
            }
        }
        if (e.aux && child == e.aux) continue;
        heap[++m] = child;
    }
    TcTerm out = finish_carrier(t, e, heap, m);
    free(heap);
    return out;
}

static TcTerm normalize_expression(TcTerms *t, const TcTerm *items, uint32_t count) {
    if (t->failed) return 0;
    for (uint32_t i = 0; i < count; ++i) if (!items[i]) return 0;
    TcNormEntry e = {0};
    if (!find_norm_entry(t, items[0], &e)) {
        if (count == 3) return expression(t, items, 3);
        if (count == 2) return expression(t, items, 2);
        return expression(t, items, count);
    }
    if (e.norm_kind == TC_NORM_CANCEL) {
        if (count == 2) {
            const TcNode *an = node_of(t, items[1]);
            if (an->kind == TC_EXPRESSION && an->length == 2 && tc_read_item(t, an->start) == e.aux)
                return tc_read_item(t, an->start + 1);
        }
        return expression(t, items, count);
    }
    return normalize_carrier_expr(t, e, items, count);
}

/* Iterative bottom-up normalization preserving display spellings. */
static TcTerm tc_normalize_term(TcTerms *t, TcTerm root, TcSpelling *sp_io) {
    if (!root || !t->norm_count) return root;
    bool want_sp = sp_io != NULL && t->spelling != NULL;
    walk_begin(t);
    uint32_t *b_frame = malloc(16 * sizeof *b_frame);
    uint32_t *b_out = malloc(16 * sizeof *b_out);
    uint32_t *b_out_sp = malloc(16 * sizeof *b_out_sp);
    uint32_t *b_tmp_t = malloc(16 * sizeof *b_tmp_t);
    uint32_t *b_tmp_s = malloc(16 * sizeof *b_tmp_s);
    if (!b_frame || !b_out || !b_out_sp || !b_tmp_t || !b_tmp_s) {
        free(b_frame); free(b_out); free(b_out_sp); free(b_tmp_t); free(b_tmp_s);
        t->failed = true;
        return 0;
    }
    OpenLists frame = {.place = b_frame, .capacity = 16};
    OpenLists out = {.place = b_out, .capacity = 16};
    OpenLists out_sp = {.place = b_out_sp, .capacity = 16};
    OpenLists tmp_t = {.place = b_tmp_t, .capacity = 16};
    OpenLists tmp_s = {.place = b_tmp_s, .capacity = 16};
    TcTerm cur = root, res = 0;
    TcSpelling cur_sp = (sp_io && t->spelling) ? *sp_io : 0, res_sp = 0;
    bool ok = true;
    for (;;) {
        if (cur) {
            TcNode n = term_node(t, cur);
            bool memo_ok = !want_sp || !tc_has_binding(t, cur);
            TcTerm done = 0;
            if (n.kind != TC_EXPRESSION || n.length == 0 || (n.ground & TC_NODE_NUMBER)) {
                res = cur;
                res_sp = want_sp && tc_has_binding(t, cur) ? cur_sp : 0;
            } else if (memo_ok && walk_seen(t, cur, &done)) {
                res = done;
                res_sp = 0;
            } else {
                uint32_t words[6] = {cur, cur_sp, 0, n.length, (uint32_t)out.count, 0};
                for (int k = 0; ok && k < 6; ++k)
                    ok = tc_push_u32(realloc, &frame.place, &frame.count, &frame.capacity, words[k]);
                if (!ok) { t->failed = true; break; }
                cur = tc_read_item(t, n.start);
                cur_sp = want_sp ? tc_spell_child(t, cur_sp, 0) : 0;
                continue;
            }
        }
        if (!frame.count) break;
        size_t f = frame.count - 6;
        if (!frame.place) { ok = false; t->failed = true; break; }
        TcTerm orig = frame.place[f];
        TcSpelling orig_sp = frame.place[f + 1];
        uint32_t next = frame.place[f + 2];
        uint32_t len = frame.place[f + 3];
        uint32_t base = frame.place[f + 4];
        uint32_t changed = frame.place[f + 5];
        ok = tc_push_u32(realloc, &out.place, &out.count, &out.capacity, res) &&
             (!want_sp || tc_push_u32(realloc, &out_sp.place, &out_sp.count, &out_sp.capacity, res_sp));
        if (!ok) { t->failed = true; break; }
        TcNode on = term_node(t, orig);
        if (res != tc_read_item(t, on.start + next)) { changed = 1; frame.place[f + 5] = 1; }
        ++next;
        frame.place[f + 2] = next;
        if (next < len) {
            cur = tc_read_item(t, on.start + next);
            cur_sp = want_sp ? tc_spell_child(t, orig_sp, next) : 0;
            continue;
        }
        frame.count = f;
        if (!out.place || (want_sp && !out_sp.place)) { ok = false; t->failed = true; break; }
        TcTerm head = out.place[base];
        TcNormEntry e = {0};
        if (!find_norm_entry(t, head, &e)) {
            res = changed ? tc_expression(t, out.place + base, len) : orig;
            if (!res) { ok = false; break; }
            res_sp = want_sp && out_sp.place && tc_has_binding(t, res) ?
                tc_spell_like(t, res, orig_sp, out_sp.place + base, len) : 0;
        } else if (e.norm_kind == TC_NORM_CANCEL) {
            bool cancelled = false;
            if (len == 2) {
                TcTerm arg = out.place[base + 1];
                const TcNode *an = node_of(t, arg);
                if (an->kind == TC_EXPRESSION && an->length == 2 && tc_read_item(t, an->start) == e.aux) {
                    res = tc_read_item(t, an->start + 1);
                    res_sp = want_sp && out_sp.place && tc_has_binding(t, res) ?
                        tc_spell_child(t, out_sp.place[base + 1], 1) : 0;
                    cancelled = true;
                }
            }
            if (!cancelled) {
                res = changed ? expression(t, out.place + base, len) : orig;
                if (!res) { ok = false; break; }
                res_sp = want_sp && out_sp.place && tc_has_binding(t, res) ?
                    tc_spell_like(t, res, orig_sp, out_sp.place + base, len) : 0;
            }
        } else {
            tmp_t.count = 0;
            tmp_s.count = 0;
            ok = tc_push_u32(realloc, &tmp_t.place, &tmp_t.count, &tmp_t.capacity, e.head) &&
                 (!want_sp || tc_push_u32(realloc, &tmp_s.place, &tmp_s.count, &tmp_s.capacity, 0));
            for (uint32_t j = 1; ok && j < len; ++j) {
                TcTerm ch = out.place[base + j];
                TcSpelling csp = want_sp && out_sp.place ? out_sp.place[base + j] : 0;
                if (e.flatten) {
                    const TcNode *cn = node_of(t, ch);
                    if (cn->kind == TC_EXPRESSION && cn->length >= 1 && tc_read_item(t, cn->start) == e.head) {
                        for (uint32_t k = 1; ok && k < cn->length; ++k) {
                            TcTerm sub = tc_read_item(t, cn->start + k);
                            if (e.aux && sub == e.aux) continue;
                            TcSpelling ssp = want_sp ? tc_spell_child(t, csp, k) : 0;
                            ok = tc_push_u32(realloc, &tmp_t.place, &tmp_t.count, &tmp_t.capacity, sub) &&
                                 (!want_sp || tc_push_u32(realloc, &tmp_s.place, &tmp_s.count, &tmp_s.capacity, ssp));
                        }
                        continue;
                    }
                }
                if (e.aux && ch == e.aux) continue;
                ok = tc_push_u32(realloc, &tmp_t.place, &tmp_t.count, &tmp_t.capacity, ch) &&
                     (!want_sp || tc_push_u32(realloc, &tmp_s.place, &tmp_s.count, &tmp_s.capacity, csp));
            }
            if (!ok || !tmp_t.place || (want_sp && !tmp_s.place)) { ok = false; t->failed = true; break; }
            uint32_t m = (uint32_t)(tmp_t.count - 1);
            if (m == 0) {
                res = e.aux ? e.aux : expression(t, &e.head, 1);
                res_sp = 0;
            } else if (m == 1 && e.flatten) {
                res = tmp_t.place[1];
                res_sp = want_sp && tmp_s.place && tc_has_binding(t, res) ? tmp_s.place[1] : 0;
            } else {
                if ((e.coll_kind == TC_BAG || e.coll_kind == TC_SET) && m > 1) {
                    bool sorted = want_sp && tmp_s.place ?
                        sort_terms_with_spellings(t, tmp_t.place + 1, tmp_s.place + 1, m) :
                        sort_terms_with_spellings(t, tmp_t.place + 1, NULL, m);
                    if (!sorted) {
                        ok = false; t->failed = true; break;
                    }
                }
                if (e.coll_kind == TC_SET && m > 1) {
                    uint32_t uniq = 1;
                    for (uint32_t j = 2; j <= m; ++j)
                        if (tmp_t.place[j] != tmp_t.place[uniq]) {
                            ++uniq;
                            tmp_t.place[uniq] = tmp_t.place[j];
                            if (want_sp && tmp_s.place) tmp_s.place[uniq] = tmp_s.place[j];
                        }
                    m = uniq;
                }
                if (m == 1 && e.flatten) {
                    res = tmp_t.place[1];
                    res_sp = want_sp && tmp_s.place && tc_has_binding(t, res) ? tmp_s.place[1] : 0;
                } else {
                    res = expression(t, tmp_t.place, m + 1);
                    res_sp = want_sp && tmp_s.place && res && tc_has_binding(t, res) ?
                        tc_spell_like(t, res, 0, tmp_s.place, m + 1) : 0;
                }
            }
            if (!res) { ok = false; break; }
        }
        if (t->failed) { ok = false; break; }
        if (!want_sp || !tc_has_binding(t, orig)) walk_record(t, orig, res);
        out.count = base;
        if (want_sp) out_sp.count = base;
        cur = 0;
    }
    free(frame.place); free(out.place); free(out_sp.place); free(tmp_t.place); free(tmp_s.place);
    if (!ok || t->failed) return 0;
    if (sp_io) *sp_io = res_sp;
    return res;
}

static void norm_why_text(char *why, size_t why_size, const char *msg) {
    if (why && why_size) snprintf(why, why_size, "%s", msg);
}

static void norm_why_head(const TcTerms *t, TcTerm head, char *why, size_t why_size, const char *prefix) {
    if (!why || !why_size) return;
    if (head && tc_kind_has_bytes(tc_kind(t, head))) {
        size_t len = 0;
        const char *bytes = tc_bytes(t, head, &len);
        snprintf(why, why_size, "%s '%.*s'", prefix, (int)(len > 64 ? 64 : len), bytes);
    } else {
        snprintf(why, why_size, "%s", prefix);
    }
}

/* Iterative check over a term's subterms: refuses any expression headed by a
 * constructor with a normalization law (and, if check_var_head, any dynamic
 * variable head TC_LOCAL / TC_UNKNOWN). */
static TcDecision norm_check_subterms(const TcProgram *p, TcTerm root, bool check_var_head,
                                      bool forbid_bare_law_head, char *why, size_t why_size) {
    const TcTerms *t = p->terms;
    uint32_t *buf = malloc(16 * sizeof *buf);
    if (!buf) return TC_DECIDED_NO_MEMORY;
    OpenLists stack = {.place = buf, .capacity = 16};
    if (!tc_push_u32(realloc, &stack.place, &stack.count, &stack.capacity, root)) {
        free(stack.place);
        return TC_DECIDED_NO_MEMORY;
    }
    TcDecision status = TC_DECIDED_ADMITTED;
    while (stack.count && status == TC_DECIDED_ADMITTED) {
        if (!stack.place) { status = TC_DECIDED_NO_MEMORY; break; }
        TcTerm cur = stack.place[--stack.count];
        TcNode n = term_node(t, cur);
        if (forbid_bare_law_head && (n.kind == TC_SYMBOL || n.kind == TC_STRING) &&
            program_has_norm_head(p, cur)) {
            norm_why_head(t, cur, why, why_size, "normal-carrier unit must not use constructor with a law");
            status = TC_DECIDED_DECLINED;
            break;
        }
        if (n.kind != TC_EXPRESSION || n.length == 0 || (n.ground & TC_NODE_NUMBER)) continue;
        TcTerm head = tc_read_item(t, n.start);
        TcKind hk = tc_kind(t, head);
        /* A variable reads the head that survived cancellation. A
         * carrier can change arity and split one occurrence into many. */
        if (check_var_head && p->norm_carriers && (hk == TC_LOCAL || hk == TC_UNKNOWN)) {
            norm_why_text(why, why_size, "transform pattern must not have a dynamic variable head with a normal carrier");
            status = TC_DECIDED_DECLINED;
            break;
        }
        /* Disjoint unary cancellations leave collection selection to the
         * ordinary member cursor. An open carrier can also split atoms. */
        if (check_var_head && p->norm_carriers && tc_builtin_collection_kind(t, head) != TC_NOT_COLLECTION) {
            norm_why_head(t, head, why, why_size, "transform pattern must not contain a builtin collection with a normal carrier");
            status = TC_DECIDED_DECLINED;
            break;
        }
        if (program_has_norm_head(p, head)) {
            norm_why_head(t, head, why, why_size, check_var_head ?
                "transform pattern contains constructor with a normalization law" :
                "normal-carrier unit must not contain constructor with a normalization law");
            status = TC_DECIDED_DECLINED;
            break;
        }
        for (uint32_t i = 0; i < n.length; ++i) {
            if (!tc_push_u32(realloc, &stack.place, &stack.count, &stack.capacity, tc_read_item(t, (size_t)n.start + i))) {
                status = TC_DECIDED_NO_MEMORY;
                break;
            }
        }
    }
    free(stack.place);
    return status;
}

TcDecision tc_program_check_query_pattern(const TcProgram *p, TcTerm pattern, char *why, size_t why_size) {
    if (why && why_size) why[0] = 0;
    if (!p || !pattern) return TC_DECIDED_DECLINED;
    if (!p->norm_cancels && !p->norm_carriers) return TC_DECIDED_ADMITTED;
    for (size_t i = 0; i < p->norm_carriers; ++i) {
        if (p->norm_carrier[i].open && p->norm_carrier[i].unit && pattern == p->norm_carrier[i].unit) {
            norm_why_text(why, why_size, "query pattern must not match the unit of an open normal-carrier");
            return TC_DECIDED_DECLINED;
        }
    }
    return norm_check_subterms(p, pattern, true, false, why, why_size);
}

TcDecision tc_program_check_normals(TcProgram *p, TcStore store, char *why, size_t why_size) {
    if (why && why_size) why[0] = 0;
    if (!p) return TC_DECIDED_DECLINED;
    if (!p->norm_cancels && !p->norm_carriers) return TC_DECIDED_ADMITTED;
    /* 4. No mixing with contextual laws/rewrites or binary-digits. */
    if (p->terms->digits) {
        norm_why_text(why, why_size, "normalization laws cannot be combined with binary-digits");
        return TC_DECIDED_DECLINED;
    }
    if (p->contextual || (p->collections && p->norm_carriers) ||
        p->cancellation.outer || p->ports || p->relations) {
        norm_why_text(why, why_size, "normalization laws cannot be combined with contextual rewrites, collections, equations or ports");
        return TC_DECIDED_DECLINED;
    }
    /* 1. One law per constructor, valid non-reserved heads, distinct outer/inner, at most one open carrier. */
    size_t open_idx = SIZE_MAX;
    for (size_t i = 0; i < p->norm_cancels; ++i) {
        TcNormCancel a = p->norm_cancel[i];
        for (size_t j = 0; j < p->collections; ++j) {
            TcCollectionLaw carrier = p->collection[j];
            TcTerm unit = carrier.unit && tc_length(p->terms, carrier.unit) ?
                tc_item(p->terms, carrier.unit, 0) : carrier.unit;
            if (carrier.head == a.outer || carrier.head == a.inner ||
                carrier.rest == a.outer || carrier.rest == a.inner ||
                unit == a.outer || unit == a.inner) {
                norm_why_text(why, why_size, "a cancellation cannot erase a collection constructor or its unit");
                return TC_DECIDED_DECLINED;
            }
        }
        if (!norm_head_valid(p->terms, a.outer) || !norm_head_valid(p->terms, a.inner) || a.outer == a.inner) {
            norm_why_text(why, why_size, "a normal cancellation requires distinct non-reserved outer and inner constructors");
            return TC_DECIDED_DECLINED;
        }
        for (size_t j = i + 1; j < p->norm_cancels; ++j) {
            if (p->norm_cancel[j].outer == a.outer) {
                norm_why_head(p->terms, a.outer, why, why_size, "duplicate normalization law on constructor");
                return TC_DECIDED_DECLINED;
            }
        }
    }
    for (size_t i = 0; i < p->norm_carriers; ++i) {
        TcNormCarrier c = p->norm_carrier[i];
        if (!norm_head_valid(p->terms, c.head) || (c.kind != TC_BAG && c.kind != TC_SET && c.kind != TC_VECTOR)) {
            norm_why_text(why, why_size, "invalid normal-carrier declaration");
            return TC_DECIDED_DECLINED;
        }
        for (size_t j = 0; j < p->norm_cancels; ++j) {
            if (p->norm_cancel[j].outer == c.head || p->norm_cancel[j].inner == c.head) {
                norm_why_head(p->terms, c.head, why, why_size, "normal-carrier head conflicts with normal cancellation constructor");
                return TC_DECIDED_DECLINED;
            }
        }
        for (size_t j = i + 1; j < p->norm_carriers; ++j) {
            if (p->norm_carrier[j].head == c.head) {
                norm_why_head(p->terms, c.head, why, why_size, "duplicate normalization law on constructor");
                return TC_DECIDED_DECLINED;
            }
        }
        if (c.open) {
            if (open_idx != SIZE_MAX) {
                norm_why_text(why, why_size, "at most one open normal-carrier may be declared");
                return TC_DECIDED_DECLINED;
            }
            if (!c.flatten) {
                norm_why_text(why, why_size, "an open normal-carrier requires flatten");
                return TC_DECIDED_DECLINED;
            }
            if (c.kind == TC_VECTOR) {
                norm_why_text(why, why_size, "an open normal-carrier must be bag or set, not vec");
                return TC_DECIDED_DECLINED;
            }
            if ((c.kind == TC_BAG && store != TC_STORE_MULTISET) ||
                (c.kind == TC_SET && store != TC_STORE_SET)) {
                norm_why_text(why, why_size, "open normal-carrier kind does not match store (bag requires multiset, set requires set)");
                return TC_DECIDED_DECLINED;
            }
            open_idx = i;
        }
    }
    /* The two reductions of a three-constructor overlap must agree. */
    for (size_t i = 0; i < p->norm_cancels; ++i) {
        TcNormCancel a = p->norm_cancel[i];
        for (size_t j = 0; j < p->norm_cancels; ++j) {
            TcNormCancel b = p->norm_cancel[j];
            if (a.inner == b.outer && a.outer != b.inner) {
                norm_why_head(p->terms, a.inner, why, why_size, "constructor both cancels and is cancelled");
                return TC_DECIDED_DECLINED;
            }
        }
    }
    /* 2. Carrier unit termination / closed ground / no law heads / not cancel inner. */
    for (size_t i = 0; i < p->norm_carriers; ++i) {
        TcTerm unit = p->norm_carrier[i].unit;
        if (!unit) continue;
        if (!tc_ground(p->terms, unit) || tc_has_binding(p->terms, unit)) {
            norm_why_text(why, why_size, "normal-carrier unit must be a closed ground term without binders");
            return TC_DECIDED_DECLINED;
        }
        TcDecision st = norm_check_subterms(p, unit, false, true, why, why_size);
        if (st != TC_DECIDED_ADMITTED) return st;
        if (tc_kind(p->terms, unit) == TC_EXPRESSION && tc_length(p->terms, unit) == 2) {
            TcTerm uhead = tc_item(p->terms, unit, 0);
            for (size_t j = 0; j < p->norm_cancels; ++j) {
                if (p->norm_cancel[j].inner == uhead) {
                    norm_why_head(p->terms, uhead, why, why_size, "normal-carrier unit must not be headed by cancellation inner constructor");
                    return TC_DECIDED_DECLINED;
                }
            }
        }
    }
    TcNormCarrier open_c = open_idx != SIZE_MAX ? p->norm_carrier[open_idx] : (TcNormCarrier){0};
    /* 5 & 6. Rule pattern checks, no tells, bound locals in make & equality checks. */
    for (size_t ri = 0; ri < p->rules; ++ri) {
        TcStoredRule r = p->rule[ri];
        if (r.tells > 0) {
            norm_why_text(why, why_size, "transforms with tell are not allowed when normalization laws are active");
            return TC_DECIDED_DECLINED;
        }
        bool *bound = calloc(r.locals ? r.locals : 1, sizeof *bound);
        if (!bound) return TC_DECIDED_NO_MEMORY;
        uint32_t unused = 0;
        TcDecision st = TC_DECIDED_ADMITTED;
        for (uint32_t k = 0; st == TC_DECIDED_ADMITTED && k < r.takes + r.reads; ++k) {
            TcTerm pat = p->term[r.terms + k];
            if (open_c.open && open_c.unit && pat == open_c.unit) {
                norm_why_text(why, why_size, "transform pattern must not match the unit of an open normal-carrier");
                st = TC_DECIDED_DECLINED;
                break;
            }
            st = norm_check_subterms(p, pat, true, false, why, why_size);
            if (st == TC_DECIDED_ADMITTED)
                (void)locals_bound(p->terms, pat, bound, r.locals, true, &unused);
        }
        for (uint32_t k = 0; st == TC_DECIDED_ADMITTED && k < r.check_count; ++k) {
            const uint64_t *w = p->check + 4 * ((size_t)r.checks + k);
            TcCheck c = {(TcCheckKind)w[0], (TcTerm)w[1], (TcTerm)w[2], w[3]};
            if (tc_check_binds(c.kind))
                (void)locals_bound(p->terms, c.kind == TC_CHECK_PROJECT ? c.right : c.left, bound, r.locals, true, &unused);
            if (tc_check_reads_space(c.kind)) {
                if (open_c.open && open_c.unit && c.left == open_c.unit) {
                    norm_why_text(why, why_size, "check pattern must not match the unit of an open normal-carrier");
                    st = TC_DECIDED_DECLINED;
                    break;
                }
                st = norm_check_subterms(p, c.left, true, false, why, why_size);
            } else if (c.kind == TC_CHECK_EQUAL) {
                uint32_t missing = 0;
                if (!locals_bound(p->terms, c.left, bound, r.locals, false, &missing) ||
                    !locals_bound(p->terms, c.right, bound, r.locals, false, &missing)) {
                    norm_why_text(why, why_size, "equality check mentions a variable not bound by take or read when normalization laws are active");
                    st = TC_DECIDED_DECLINED;
                }
            }
        }
        for (uint32_t k = 0; st == TC_DECIDED_ADMITTED && k < r.makes; ++k) {
            TcTerm made = p->term[r.terms + r.takes + r.reads + 2 * r.tells + k];
            uint32_t missing = 0;
            if (!locals_bound(p->terms, made, bound, r.locals, false, &missing)) {
                norm_why_text(why, why_size, "made term mentions a variable not bound by take or read when normalization laws are active");
                st = TC_DECIDED_DECLINED;
            }
        }
        free(bound);
        if (st != TC_DECIDED_ADMITTED) return st;
    }
    /* 6. Initial atoms must be ground. */
    for (size_t i = 0; i < p->atoms; ++i) {
        if (!tc_ground(p->terms, p->atom[i])) {
            norm_why_text(why, why_size, "initial atoms must be ground when normalization laws are active");
            return TC_DECIDED_DECLINED;
        }
    }
    /* 7. Halt atoms under open carrier: normalized form cannot be open unit or open carrier. */
    if (open_c.open && p->halts > 0) {
        TcNormSnapshot saved = {0};
        if (!tc_terms_push_norms(p->terms, &saved, p->norm_cancel, p->norm_cancels, p->norm_carrier, p->norm_carriers)) {
            free(saved.extra);
            return TC_DECIDED_NO_MEMORY;
        }
        TcDecision st = TC_DECIDED_ADMITTED;
        for (size_t i = 0; st == TC_DECIDED_ADMITTED && i < p->halts; ++i) {
            TcTerm norm = tc_normalize_term(p->terms, p->halt[i], NULL);
            if (!norm) { st = TC_DECIDED_NO_MEMORY; break; }
            if ((open_c.unit && norm == open_c.unit) ||
                (tc_kind(p->terms, norm) == TC_EXPRESSION && tc_length(p->terms, norm) >= 1 && tc_item(p->terms, norm, 0) == open_c.head)) {
                norm_why_text(why, why_size, "halt atom normalizes to the open normal-carrier or its unit");
                st = TC_DECIDED_DECLINED;
            }
        }
        tc_terms_pop_norms(p->terms, &saved);
        free(saved.extra);
        if (st != TC_DECIDED_ADMITTED) return st;
    }
    return TC_DECIDED_ADMITTED;
}

/* The structural order of two lists of atoms, atoms[0 .. na) and the nb after
 * them: each sorted by term_order (in place), then compared in turn, the
 * shorter first when one is the other's prefix.  -2 when memory ran out. */
static int atoms_order(const TcTerms *t, TcTerm *atoms, uint32_t na, uint32_t nb) {
    if (!tc_sort_terms(t, atoms, na) || !tc_sort_terms(t, atoms + na, nb)) return -2;
    int verdict = 0;
    for (uint32_t i = 0; verdict == 0 && i < na && i < nb; i++) verdict = term_order(t, atoms[i], atoms[na + i]);
    if (verdict == 0 && na != nb) verdict = na < nb ? -1 : 1;
    return verdict;
}

static void outcomes_clear(TcOutcomes *o) {
    free(o->atom); free(o->start); free(o->size); free(o->edit);
    free(o->amb_start); free(o->amb_size); free(o->amb_matches);
}

static void outcomes_release(TcOutcomes *o) {
    outcomes_clear(o);
    free(o);
}

void tc_outcomes_free(TcOutcomes *o) { if (o) outcomes_release(o); }

TcSpelling tc_listed_spellings(const TcTerms *terms, const TcOutcomes *o, size_t i, bool ambiguous) {
    uint32_t start = ambiguous ? o->amb_start[i] : o->start[i];
    return tc_spell_get(terms, o->spellings, start, 0, 0);
}

size_t tc_outcomes_count(const TcOutcomes *o) { return o->outcomes; }
TcTerm tc_outcomes_steps(const TcOutcomes *o) { return o->steps; }
bool tc_outcomes_invalid_steps(const TcOutcomes *o) { return o->invalid_steps; }
/* (Atoms of states that are all empty are never stored: the list may be null,
 * and an empty state's atoms are then the empty list.) */
const TcTerm *tc_outcome_atoms(const TcOutcomes *o, size_t i, size_t *atoms) {
    *atoms = o->size[i];
    return o->atom ? o->atom + o->start[i] : no_items;
}
const TcRunEdit *tc_outcome_edits(const TcOutcomes *o, size_t *count) {
    *count = o->edits;
    return o->edit;
}
size_t tc_outcomes_ambiguous(const TcOutcomes *o) { return o->ambs; }
const TcTerm *tc_ambiguous_atoms(const TcOutcomes *o, size_t i, size_t *atoms, size_t *matches) {
    *atoms = o->amb_size[i];
    *matches = (size_t)o->amb_matches[i];
    return o->atom ? o->atom + o->amb_start[i] : no_items;
}
bool tc_outcomes_finished(const TcOutcomes *o) { return o->finished; }
uint64_t tc_outcomes_states(const TcOutcomes *o) { return o->states; }
uint64_t tc_outcomes_work(const TcOutcomes *o) { return o->work; }
uint64_t tc_outcomes_unifications(const TcOutcomes *o) { return o->unifications; }
uint64_t tc_outcomes_atoms_met(const TcOutcomes *o) { return o->atoms_met; }
uint64_t tc_outcomes_matches(const TcOutcomes *o) { return o->matches; }
uint64_t tc_outcomes_atoms_stored(const TcOutcomes *o) { return o->atoms_stored; }
uint64_t tc_outcomes_patterns_tried(const TcOutcomes *o) { return o->patterns_tried; }
uint64_t tc_outcomes_identity_work(const TcOutcomes *o) { return o->identity_work; }
uint64_t tc_outcomes_indexes(const TcOutcomes *o) { return o->indexes; }
uint64_t tc_outcomes_view_probes(const TcOutcomes *o) { return o->view_probes; }
uint64_t tc_outcomes_own_probes(const TcOutcomes *o) { return o->own_probes; }
bool tc_outcomes_complete_memory(const TcOutcomes *o) { return o->memory_ok; }
bool tc_outcomes_cyclic(const TcOutcomes *o) { return o->cyclic; }
bool tc_outcomes_decider_failed(const TcOutcomes *o) { return o->decider_failed; }
bool tc_outcomes_shortcuts_disagreed(const TcOutcomes *o) { return o->disagreed; }
uint64_t tc_outcomes_shortcuts_agreed(const TcOutcomes *o, TcShortcutPoint p) {
    return p < TC_SHORTCUT_POINTS ? o->shortcuts_agreed[p] : 0;
}
uint64_t tc_outcomes_shortcuts_disagreements(const TcOutcomes *o, TcShortcutPoint p) {
    return p < TC_SHORTCUT_POINTS ? o->shortcuts_disagreements[p] : 0;
}
uint64_t tc_outcomes_shortcuts_uncovered(const TcOutcomes *o, TcShortcutPoint p) {
    return p < TC_SHORTCUT_POINTS ? o->shortcuts_uncovered[p] : 0;
}
