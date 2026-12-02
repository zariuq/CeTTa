/* rc_table.c - id tables of a sort declared (rep SORT array-table TABLE LEAF NODE NONE): the
 * module's TABLE next trie, a binary trie (LEAF; NODE cell t0 t1) keyed by the id's digits least
 * significant first, with the cell NONE where nothing is stored, represented by arrays updated in
 * place; the table operations (get, put, set, next, empty) answered on them.  Generic: the
 * constructor ids are parameters (rc_table_init).  See rc_table.h for the contract.
 *
 * A Table value is an immediate, version << 20 | id.  Id 0 is the empty table (no array; it never
 * changes).  Id k > 0 names array k of the current run, and only the array's current version is
 * accepted.  The rules treat tables as values; the arrays refine them when no table value is used
 * after an update made from it, since the update changes the cells that value would read.  An
 * operation on an older version stops the run as a refinement violation, never a silent difference.
 * The module's rules thread every table through the replay state and replace it at each update.
 *
 * Cells: cell[i] is the cell last stored at id i, or NULL where none was stored (it reads as
 * c-none).  The trie the rules build is fixed by the set of ids stored at least once and their
 * cells: its nodes are the union of those ids' digit paths (least significant digit first); a stored
 * id's own node holds its cell, every other node c-none.  The read-back builds exactly that trie.
 * A value in module form ("table" next trie, built by the rules) is read in the other direction
 * into a new array, so every operation accepts both forms.
 *
 * The cells are roots of the copying collector: a young collection evacuates the slots written
 * since the last collection, an old collection every slot.  The arrays are freed when the run's
 * native store is replaced.  The read-back needs naturals represented as immediates.
 */
#include "../rule_runtime/rc_rt.h"
#include "rc_table.h"

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint16_t C_table, C_leaf, C_node, C_none;
void rc_table_init(uint16_t table, uint16_t leaf, uint16_t node, uint16_t none) { C_table = table; C_leaf = leaf; C_node = node; C_none = none; }
uint16_t rc_table_ctor(void) { return C_table; }

typedef struct {
    T **cell;
    uint64_t len, cap;       /* slots [0, len) may hold a cell; slots [len, cap) are NULL */
    uint64_t next;
    uint64_t version;
    uint64_t *dirty;         /* slots written since the last collection */
    size_t ndirty, dirty_cap;
} RcTable;

static RcTable *tabs;
static size_t ntabs, tabs_cap;

#define TAB_ID_BITS 20
#define TAB_ID_MASK ((UINT64_C(1) << TAB_ID_BITS) - 1)
#define TAB_MAX_VERSION (UINT64_C(1) << 41)   /* (version << 20 | id) stays an immediate */
#define NAT_MAX (UINT64_MAX >> 3)             /* the naturals' immediate range (nat-inc) */
#define NUL(c) ((T *)&rc_nul[(c)])

static inline T *tab_value(uint64_t id, uint64_t version) { return RC_IMM((version << TAB_ID_BITS) | id); }
static inline unsigned bitlen(uint64_t x) { return x ? 64u - (unsigned)__builtin_clzll(x) : 0u; }

void rc_table_reset(void) {
    for (size_t i = 0; i < ntabs; i++) { free(tabs[i].cell); free(tabs[i].dirty); }
    free(tabs);
    tabs = NULL;
    ntabs = tabs_cap = 0;
}

static uint64_t tab_new(void) {
    if (ntabs + 1 > TAB_ID_MASK) rc_refinement_fail("a table id");
    if (ntabs == tabs_cap) {
        size_t cap = tabs_cap ? 2 * tabs_cap : 8;
        RcTable *n = realloc(tabs, cap * sizeof *n);
        if (!n) rc_refinement_fail("memory");
        tabs = n;
        tabs_cap = cap;
    }
    memset(&tabs[ntabs], 0, sizeof *tabs);
    return ++ntabs;
}

static void tab_grow_cell(RcTable *t, uint64_t i) {
    if (i >= NAT_MAX) rc_refinement_fail("a table id beyond the immediate range");
    uint64_t cap = t->cap ? 2 * t->cap : 64;
    if (cap <= i) cap = i + 1;
    T **n = realloc(t->cell, cap * sizeof *n);
    if (!n) rc_refinement_fail("memory");
    memset(n + t->cap, 0, (cap - t->cap) * sizeof *n);
    t->cell = n;
    t->cap = cap;
}
static void tab_grow_dirty(RcTable *t) {
    size_t cap = t->dirty_cap ? 2 * t->dirty_cap : 64;
    uint64_t *n = realloc(t->dirty, cap * sizeof *n);
    if (!n) rc_refinement_fail("memory");
    t->dirty = n;
    t->dirty_cap = cap;
}
static inline void tab_store(uint64_t id, uint64_t i, T *c) {
    RcTable *t = &tabs[id - 1];
    if (__builtin_expect(i >= t->cap, 0)) tab_grow_cell(t, i);
    if (i >= t->len) t->len = i + 1;
    t->cell[i] = c;
    if (RC_IS_HEAP(c) && c->space == RC_SPACE_YOUNG) {
        if (__builtin_expect(t->ndirty == t->dirty_cap, 0)) tab_grow_dirty(t);
        t->dirty[t->ndirty++] = i;
    }
}

static inline T *tab_bump(uint64_t id) {
    RcTable *t = &tabs[id - 1];
    if (__builtin_expect(++t->version >= TAB_MAX_VERSION, 0)) rc_refinement_fail("a table version");
    return tab_value(id, t->version);
}

/* ---- module form to array: the node at path p (d digits) ---- */
static void tab_fill(uint64_t id, T *t, uint64_t p, unsigned d) {
    if (t->tag == C_leaf) return;
    if (t->tag != C_node) rc_refinement_fail("a trie");
    if (d > 61) rc_refinement_fail("a table id beyond the immediate range");
    T *cell = t->k[0], *t0 = t->k[1], *t1 = t->k[2];
    bool none = cell->tag == C_none;
    if (bitlen(p) == d) {
        /* p's own node: stored when it holds a cell, or when no stored id lies below it */
        if (!none || (t0->tag == C_leaf && t1->tag == C_leaf)) tab_store(id, p, cell);
    } else if (!none) {
        rc_refinement_fail("a table cell at no id");   /* a node whose path ends in digit 0 */
    }
    tab_fill(id, t0, p, d + 1);
    tab_fill(id, t1, p | (UINT64_C(1) << d), d + 1);
}

static uint64_t tab_from_module(T *x) {
    if (x->tag != C_table) rc_refinement_fail("a table");
    uint64_t id = tab_new();
    tab_fill(id, x->k[1], 0, 0);
    RcTable *t = &tabs[id - 1];
    t->next = RC_IMM_VAL(x->k[0]);
    t->version = 1;
    return id;
}

/* the array of a table value (NULL for the empty table); *id_out gets its id */
static inline RcTable *tab_of(T *x, uint64_t *id_out) {
    if (__builtin_expect(RC_IS_HEAP(x), 0)) {
        uint64_t id = tab_from_module(x);
        *id_out = id;
        return &tabs[id - 1];
    }
    uint64_t v = RC_IMM_VAL(x), id = v & TAB_ID_MASK, ver = v >> TAB_ID_BITS;
    *id_out = id;
    if (__builtin_expect(id == 0, 0)) return NULL;
    if (__builtin_expect(id > ntabs, 0)) rc_refinement_fail("a table of another run");
    RcTable *t = &tabs[id - 1];
    if (__builtin_expect(t->version != ver, 0)) rc_refinement_fail("a table used after its update");
    return t;
}

/* ---- array to module form ---- */
/* is a cell stored at some id n with n = p (mod 2^d) whose digit path has at least d digits? */
static bool tab_any(const RcTable *t, uint64_t p, unsigned d) {
    uint64_t step = UINT64_C(1) << d, n = p;
    if (bitlen(n) < d) n += step;   /* p itself ends above depth d; the next candidates go deeper */
    for (; n < t->len; n += step)
        if (t->cell[n]) return true;
    return false;
}
static T *tab_trie(const RcTable *t, uint64_t p, unsigned d) {
    if (d > 62 || !tab_any(t, p, d)) return NUL(C_leaf);
    T *cell = bitlen(p) == d && p < t->len && t->cell[p] ? t->cell[p] : NUL(C_none);
    T *t0 = tab_trie(t, p, d + 1);
    T *t1 = tab_trie(t, p | (UINT64_C(1) << d), d + 1);
    return rc_mk3(C_node, cell, t0, t1);
}

/* the view of a native table: next, and the trie of its cells */
T *rc_table_kid(T *x, int i) {
    uint64_t id;
    RcTable *t = tab_of(x, &id);
    if (i == 0) return RC_IMM(t ? t->next : 0);
    return t ? tab_trie(t, 0, 0) : NUL(C_leaf);
}
/* a table as module data */
T *rc_table_readback(T *x) {
    if (RC_IS_HEAP(x)) return x;
    return rc_mk2(C_table, rc_table_kid(x, 0), rc_table_kid(x, 1));
}

/* ---- the blocks ---- */
T *rc_table_empty(void) { return tab_value(0, 0); }

T *rc_table_next(T *tb) {
    uint64_t id;
    RcTable *t = tab_of(tb, &id);
    return RC_IMM(t ? t->next : 0);
}

T *rc_table_get(T *tb, T *n) {
    uint64_t id;
    RcTable *t = tab_of(tb, &id);
    uint64_t i = RC_IMM_VAL(n);
#ifdef RC_FAULT_TABLE_GET
    /* planted fault: the lookup of id 5 reads id 6 */
    if (i == 5) i = 6;
#endif
    if (!t || i >= t->len || !t->cell[i]) return NUL(C_none);
    return t->cell[i];
}

T *rc_table_put(T *tb, T *c) {
    uint64_t id;
    RcTable *t = tab_of(tb, &id);
    if (!t) id = tab_new();
    uint64_t at = tabs[id - 1].next;
    if (at >= NAT_MAX) rc_refinement_fail("nat-inc beyond the immediate range");
    tab_store(id, at, c);
    tabs[id - 1].next = at + 1;
    return tab_bump(id);
}

T *rc_table_set(T *tb, T *n, T *c) {
    uint64_t id;
    RcTable *t = tab_of(tb, &id);
    if (!t) id = tab_new();
    tab_store(id, RC_IMM_VAL(n), c);
    return tab_bump(id);
}

/* ---- the collector ---- */
void rc_table_roots(int major, T *(*evac)(T *x)) {
    for (size_t k = 0; k < ntabs; k++) {
        RcTable *t = &tabs[k];
        if (major) {
            for (uint64_t i = 0; i < t->len; i++)
                if (t->cell[i]) t->cell[i] = evac(t->cell[i]);
        } else {
            for (size_t d = 0; d < t->ndirty; d++) {
                uint64_t i = t->dirty[d];
                t->cell[i] = evac(t->cell[i]);
            }
        }
        t->ndirty = 0;
    }
}

/* number of arrays and stored cells (a run's statistics) */
void rc_table_stats(uint64_t *arrays, uint64_t *cells) {
    uint64_t c = 0;
    for (size_t k = 0; k < ntabs; k++) c += tabs[k].len;
    *arrays = ntabs;
    *cells = c;
}
