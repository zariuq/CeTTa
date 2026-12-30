#include "space_alias.h"
#include "../native/smt/euf_cc_v1.h"
#include "ordered_partition.h"
#include "petta_semantics.h"
#include "rule_binding.h"
#include "space_match_scan.h"

#include <stdlib.h>
#include <string.h>

/* ── Internal Hash Maps & Table Representation ──────────────────────────── */

typedef struct {
    SymbolId key;
    AtomId rep;
} SymAliasSlot;

typedef struct {
    AtomId key;
    AtomId rep;
} AtomAliasSlot;

typedef struct {
    SymbolId key;
    uint32_t offset;
    uint32_t count;
} SymClassSlot;

typedef struct {
    SymbolId key;
    uint8_t state; /* 0 = empty, 1 = unaffected, 2 = affected */
} HeadAffectedSlot;

/* A member's class: its slice of `class_members`. */
typedef struct {
    AtomId key;
    uint32_t offset;
    uint32_t count;
} ClassSlot;

typedef struct {
    uint32_t offset;
    uint32_t count;
} SymClassRange;

typedef struct SpaceAliasTable {
    uint64_t built_global_equational_epoch;
    uint64_t built_equational_revision;
    uint64_t built_overlay_equational_epoch;
    uint64_t built_position_epoch;
    uint64_t built_module_dep_epoch;
    uint64_t built_universe_instance;
    uint64_t built_universe_storage_epoch;
    size_t active_edge_count;
    bool has_non_symbol_leaf_alias;
    /* Every edge joins two atoms (symbols or grounded leaves): the quotient
     * is the free term algebra over the classes of atoms, so two terms are
     * equal exactly when one is the other with members swapped for members
     * of their classes. */
    bool atomic_only;
    bool symbol_only;

    /* Set of all SymbolIds appearing anywhere in non-reflexive `=e` edges. */
    SymbolId *carrier_syms;
    uint32_t carrier_sym_cap;
    /* The other leaves of those edges (numbers, strings, the empty
     * expression), found by value. */
    AtomId *carrier_values;
    uint32_t carrier_value_cap;

    /* Direct SymbolId -> canonical representative AtomId (for aliased symbols). */
    SymAliasSlot *sym_alias;
    uint32_t sym_alias_cap;

    /* Full ground AtomId -> canonical representative AtomId. */
    AtomAliasSlot *atom_alias;
    uint32_t atom_alias_cap;
    uint32_t *value_slots;

    /* Equivalence classes of symbols (for aliased rule heads). */
    SymClassSlot *sym_class_slots;
    uint32_t sym_class_cap;
    SymbolId *sym_class_members;
    uint32_t sym_class_members_len;
    SymClassRange *sym_class_ranges;
    uint32_t sym_class_range_len;

    /* Lazy cache for space_alias_head_affected(). */
    uint64_t head_cache_eq_rev;
    uint64_t head_cache_overlay_dep;
    HeadAffectedSlot *head_affected;
    uint32_t head_affected_cap;
    uint32_t head_affected_used;

    /* Every class of two or more members: the printed member first, then the
     * others by structural size and the standard order of terms.  Any
     * member's AtomId finds its class's slice. */
    ClassSlot *class_slots;
    uint32_t class_cap;
    AtomId *class_members;
    uint32_t class_members_len;

    /* Suffix-tracked inputs to the alias index. */
    SpaceTheoryEquationCache equation_cache;
} SpaceAliasTable;

static inline uint32_t alias_mix_u32(uint32_t x) {
    x ^= x >> 16;
    x *= 0x7feb352du;
    x ^= x >> 15;
    x *= 0x846ca68bu;
    x ^= x >> 16;
    return x;
}

static inline uint32_t alias_mix_u64(uint64_t x) {
    x ^= x >> 30;
    x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27;
    x *= UINT64_C(0x94d049bb133111eb);
    x ^= x >> 31;
    return (uint32_t)x;
}

static uint32_t next_pow2_u32(size_t need) {
    uint32_t cap = 16u;
    while (cap < need * 2u && cap < (1u << 30))
        cap <<= 1u;
    return cap;
}

static void *alias_calloc(size_t count, size_t elem_size) {
    size_t bytes = count * elem_size;
    void *ptr = cetta_malloc(bytes ? bytes : 1u);
    if (ptr && bytes)
        memset(ptr, 0, bytes);
    return ptr;
}

static void space_alias_clear_head_cache(SpaceAliasTable *t) {
    free(t->head_affected);
    t->head_affected = NULL;
    t->head_affected_cap = 0u;
    t->head_affected_used = 0u;
}

static void space_alias_clear_maps(SpaceAliasTable *t) {
    free(t->carrier_syms);
    free(t->carrier_values);
    t->carrier_values = NULL;
    t->carrier_value_cap = 0u;
    free(t->sym_alias);
    free(t->atom_alias);
    free(t->value_slots);
    t->value_slots = NULL;
    free(t->sym_class_slots);
    free(t->sym_class_members);
    free(t->sym_class_ranges);
    free(t->class_slots);
    free(t->class_members);
    t->class_slots = NULL;
    t->class_cap = 0u;
    t->class_members = NULL;
    t->class_members_len = 0u;
    t->atomic_only = false;
    t->symbol_only = false;
    t->carrier_syms = NULL;
    t->carrier_sym_cap = 0u;
    t->sym_alias = NULL;
    t->sym_alias_cap = 0u;
    t->atom_alias = NULL;
    t->atom_alias_cap = 0u;
    t->sym_class_slots = NULL;
    t->sym_class_cap = 0u;
    t->sym_class_members = NULL;
    t->sym_class_members_len = 0u;
    t->sym_class_ranges = NULL;
    t->sym_class_range_len = 0u;
    t->active_edge_count = 0u;
    t->has_non_symbol_leaf_alias = false;
    space_alias_clear_head_cache(t);
}

void space_alias_table_free(SpaceAliasTable *table) {
    if (!table)
        return;
    space_alias_clear_maps(table);
    space_theory_equation_cache_free(&table->equation_cache);
    free(table);
}

/* Compute an overlay-and-dependency equational stamp so overlays detect `=e`
 * changes in any base layer or imported module. */
static uint64_t space_alias_overlay_equational_stamp(const Space *s) {
    if (!s || (!s->overlay_base && s->dep_count == 0u))
        return 0u;
    uint64_t h = UINT64_C(0x9e3779b97f4a7c15);
    const Space *slow = s->overlay_base;
    const Space *fast = slow;
    while (fast && fast->overlay_base) {
        slow = slow->overlay_base;
        fast = fast->overlay_base->overlay_base;
        if (slow == fast)
            return UINT64_MAX;
    }
    for (const Space *layer = s->overlay_base; layer; layer = layer->overlay_base) {
        h ^= space_equational_revision(layer) + UINT64_C(0x9e3779b97f4a7c15) +
             (h << 6) + (h >> 2);
        h ^= space_module_dependency_epoch(layer) + UINT64_C(0x517cc1b727220a95) +
             (h << 6) + (h >> 2);
        if (layer->module_own_view)
            break;
    }
    uint32_t dep_count = space_dependency_count(s);
    for (uint32_t d = 0u; d < dep_count; d++) {
        const Space *dep = space_dependency_at(s, d);
        if (dep) {
            h ^= space_equational_revision(dep) + UINT64_C(0x9e3779b97f4a7c15) +
                 (h << 6) + (h >> 2);
        }
    }
    return h;
}

/* ── Carrier & Map Lookups ──────────────────────────────────────────────── */

static bool carrier_sym_contains(const SpaceAliasTable *t, SymbolId sym) {
    if (!t || !t->carrier_syms || sym == SYMBOL_ID_NONE)
        return false;
    uint32_t mask = t->carrier_sym_cap - 1u;
    for (uint32_t slot = alias_mix_u32(sym) & mask;; slot = (slot + 1u) & mask) {
        SymbolId cur = t->carrier_syms[slot];
        if (cur == sym)
            return true;
        if (cur == SYMBOL_ID_NONE)
            return false;
    }
}

static void carrier_sym_insert(SymbolId *slots, uint32_t cap, SymbolId sym) {
    if (sym == SYMBOL_ID_NONE)
        return;
    uint32_t mask = cap - 1u;
    for (uint32_t slot = alias_mix_u32(sym) & mask;; slot = (slot + 1u) & mask) {
        if (slots[slot] == sym)
            return;
        if (slots[slot] == SYMBOL_ID_NONE) {
            slots[slot] = sym;
            return;
        }
    }
}

/* Where LEAF stands among the carrier's values, or the empty slot it would
 * take. */
static uint32_t carrier_value_slot(TermUniverse *u, const SpaceAliasTable *t,
                                   Atom *leaf) {
    uint32_t mask = t->carrier_value_cap - 1u;
    uint32_t slot = alias_mix_u32(atom_lane_hash(leaf)) & mask;
    while (t->carrier_values[slot] != CETTA_ATOM_ID_NONE &&
           !atom_eq(leaf, term_universe_get_atom(u, t->carrier_values[slot])))
        slot = (slot + 1u) & mask;
    return slot;
}

static AtomId sym_alias_find(const SpaceAliasTable *t, SymbolId sym) {
    if (!t || !t->sym_alias || sym == SYMBOL_ID_NONE)
        return CETTA_ATOM_ID_NONE;
    uint32_t mask = t->sym_alias_cap - 1u;
    for (uint32_t slot = alias_mix_u32(sym) & mask;; slot = (slot + 1u) & mask) {
        if (t->sym_alias[slot].key == sym)
            return t->sym_alias[slot].rep;
        if (t->sym_alias[slot].key == SYMBOL_ID_NONE)
            return CETTA_ATOM_ID_NONE;
    }
}

static void sym_alias_insert(SymAliasSlot *slots, uint32_t cap,
                             SymbolId sym, AtomId rep) {
    uint32_t mask = cap - 1u;
    for (uint32_t slot = alias_mix_u32(sym) & mask;; slot = (slot + 1u) & mask) {
        if (slots[slot].key == sym || slots[slot].key == SYMBOL_ID_NONE) {
            slots[slot].key = sym;
            slots[slot].rep = rep;
            return;
        }
    }
}

static AtomId atom_alias_find(const SpaceAliasTable *t, AtomId id) {
    if (!t || !t->atom_alias || id == CETTA_ATOM_ID_NONE)
        return CETTA_ATOM_ID_NONE;
    uint32_t mask = t->atom_alias_cap - 1u;
    for (uint32_t slot = alias_mix_u64(id) & mask;; slot = (slot + 1u) & mask) {
        if (t->atom_alias[slot].key == id)
            return t->atom_alias[slot].rep;
        if (t->atom_alias[slot].key == CETTA_ATOM_ID_NONE)
            return CETTA_ATOM_ID_NONE;
    }
}

static void atom_alias_insert(AtomAliasSlot *slots, uint32_t cap,
                              AtomId key, AtomId rep) {
    if (key == CETTA_ATOM_ID_NONE)
        return;
    uint32_t mask = cap - 1u;
    for (uint32_t slot = alias_mix_u64(key) & mask;; slot = (slot + 1u) & mask) {
        if (slots[slot].key == key || slots[slot].key == CETTA_ATOM_ID_NONE) {
            slots[slot].key = key;
            slots[slot].rep = rep;
            return;
        }
    }
}

static const SymClassSlot *sym_class_find(const SpaceAliasTable *t,
                                          SymbolId sym) {
    if (!t || !t->sym_class_slots || sym == SYMBOL_ID_NONE)
        return NULL;
    uint32_t mask = t->sym_class_cap - 1u;
    for (uint32_t slot = alias_mix_u32(sym) & mask;; slot = (slot + 1u) & mask) {
        if (t->sym_class_slots[slot].key == sym)
            return &t->sym_class_slots[slot];
        if (t->sym_class_slots[slot].key == SYMBOL_ID_NONE)
            return NULL;
    }
}

static const ClassSlot *class_find(const SpaceAliasTable *t, AtomId id) {
    if (!t || !t->class_slots || id == CETTA_ATOM_ID_NONE)
        return NULL;
    uint32_t mask = t->class_cap - 1u;
    for (uint32_t slot = alias_mix_u64(id) & mask;; slot = (slot + 1u) & mask) {
        if (t->class_slots[slot].key == id)
            return &t->class_slots[slot];
        if (t->class_slots[slot].key == CETTA_ATOM_ID_NONE)
            return NULL;
    }
}

/* ── Union-Find & Congruence Closure Builder ────────────────────────────── */

typedef struct {
    AtomId id;
    uint32_t parent;
    uint64_t size;       /* structural node count for size-minimizing rep */
    uint32_t arity;      /* 0 for leaf, expr.len for ATOM_EXPR */
    uint32_t *children;  /* node indices of expr children */
    SymbolId sym;        /* SYMBOL_ID_NONE unless ATOM_SYMBOL */
    uint32_t next;       /* next member after closure */
} AliasNode;

typedef struct {
    AtomId key;
    uint32_t node_idx; /* +1 encoded so 0 means empty */
} BuildNodeMapSlot;

typedef struct {
    TermUniverse *universe;
    AliasNode *nodes;
    uint32_t node_len;
    uint32_t node_cap;
    BuildNodeMapSlot *map;
    uint32_t map_cap;
} AliasBuilder;

static void alias_builder_free(AliasBuilder *b) {
    for (uint32_t i = 0u; i < b->node_len; i++)
        free(b->nodes[i].children);
    free(b->nodes);
    free(b->map);
}

static CettaOrderedPartition alias_classes(AliasNode *nodes) {
    return (CettaOrderedPartition){.records = nodes, .stride = sizeof(*nodes),
                                    .offset = offsetof(AliasNode, parent)};
}

static uint32_t alias_uf_find(AliasNode *nodes, uint32_t x) {
    return cetta_class_first(alias_classes(nodes), x);
}

static bool alias_uf_union(AliasNode *nodes, uint32_t a, uint32_t b) {
    return cetta_classes_join(alias_classes(nodes), a, b);
}

static bool alias_builder_map_grow(AliasBuilder *b) {
    uint32_t next_cap = b->map_cap ? b->map_cap * 2u : 64u;
    if (next_cap <= b->map_cap) return false;
    BuildNodeMapSlot *next = alias_calloc(next_cap, sizeof(*next));
    if (!next)
        return false;
    uint32_t mask = next_cap - 1u;
    for (uint32_t i = 0u; i < b->map_cap; i++) {
        if (b->map[i].node_idx == 0u)
            continue;
        for (uint32_t slot = alias_mix_u64(b->map[i].key) & mask;;
             slot = (slot + 1u) & mask) {
            if (next[slot].node_idx == 0u) {
                next[slot] = b->map[i];
                break;
            }
        }
    }
    free(b->map);
    b->map = next;
    b->map_cap = next_cap;
    return true;
}

static uint32_t alias_builder_find_id(const AliasBuilder *b, AtomId id) {
    if (!b->map || id == CETTA_ATOM_ID_NONE)
        return UINT32_MAX;
    uint32_t mask = b->map_cap - 1u;
    for (uint32_t slot = alias_mix_u64(id) & mask;; slot = (slot + 1u) & mask) {
        if (b->map[slot].node_idx == 0u)
            return UINT32_MAX;
        if (b->map[slot].key == id)
            return b->map[slot].node_idx - 1u;
    }
}

static uint32_t alias_node_add(AliasBuilder *b, AtomId id, uint32_t arity,
                               uint32_t *children) {
    if (b->node_len == b->node_cap) {
        uint32_t cap = b->node_cap ? b->node_cap * 2u : 32u;
        if (cap <= b->node_cap) return UINT32_MAX;
        AliasNode *nodes = cetta_realloc(b->nodes, sizeof(*nodes) * (size_t)cap);
        if (!nodes) return UINT32_MAX;
        b->nodes = nodes;
        b->node_cap = cap;
    }
    if (b->node_len + 1u >= b->map_cap / 2u && !alias_builder_map_grow(b))
        return UINT32_MAX;
    uint64_t size = 1u;
    for (uint32_t i = 0; i < arity; ++i) {
        uint64_t part = b->nodes[children[i]].size;
        size = part > UINT64_MAX - size ? UINT64_MAX : size + part;
    }
    uint32_t idx = b->node_len++;
    b->nodes[idx] = (AliasNode){
        .id = id, .parent = idx, .size = size, .arity = arity, .children = children,
        .sym = tu_kind(b->universe, id) == ATOM_SYMBOL
            ? tu_sym(b->universe, id) : SYMBOL_ID_NONE,
    };
    uint32_t mask = b->map_cap - 1u;
    uint32_t slot = alias_mix_u64(id) & mask;
    while (b->map[slot].node_idx)
        slot = (slot + 1u) & mask;
    b->map[slot] = (BuildNodeMapSlot){id, idx + 1u};
    return idx;
}

/* TERM with its names read again. A name the symbol table does not number
 * keeps the term that holds it out of the structural index; one numbered
 * since TERM was made is found by its number. */
static Atom *alias_current_names(Arena *arena, Atom *term) {
    return term && (term->structural_facts & ATOM_STRUCTURAL_HAS_SPELLED_SYMBOL)
        ? atom_deep_copy(arena, term) : term;
}

/* An equation numbers the names it holds, as a definition numbers its head:
 * equal terms are then one stored term. */
static AtomId alias_store_term(TermUniverse *universe, Atom *term) {
    if (!(term->structural_facts & ATOM_STRUCTURAL_HAS_SPELLED_SYMBOL))
        return term_universe_store_atom_id(universe, NULL, term);
    atom_pin_syntax_symbols(term);
    Arena scratch;
    arena_init(&scratch);
    AtomId id = term_universe_store_atom_id(
        universe, NULL, alias_current_names(&scratch, term));
    arena_free(&scratch);
    return id;
}

/* Intern the subterm DAG in postorder. The same coordinates also serve
 * the SMT congruence engine and bottom-up normalization. */
static uint32_t alias_builder_intern_term(AliasBuilder *b, Atom *term) {
    AtomId id = alias_store_term(b->universe, term);
    if (id == CETTA_ATOM_ID_NONE)
        return UINT32_MAX;
    typedef struct {
        AtomId id;
        uint32_t arity, used, *children;
    } Frame;
    Frame local[16], *path = local;
    size_t depth = 0u, capacity = sizeof(local) / sizeof(*local);
    for (;;) {
        uint32_t node = alias_builder_find_id(b, id);
        if (node == UINT32_MAX) {
            uint32_t n = tu_arity(b->universe, id);
            if (n) {
                if (depth == capacity) {
                    capacity *= 2u;
                    Frame *more = cetta_malloc(capacity * sizeof(*more));
                    if (!more) goto failed;
                    memcpy(more, path, depth * sizeof(*path));
                    if (path != local) free(path);
                    path = more;
                }
                uint32_t *children = cetta_malloc((size_t)n * sizeof(*children));
                if (!children) goto failed;
                path[depth++] = (Frame){id, n, 0u, children};
                id = tu_child(b->universe, id, 0u);
                continue;
            }
            node = alias_node_add(b, id, 0u, NULL);
            if (node == UINT32_MAX) goto failed;
        }
        for (;;) {
            if (!depth) {
                if (path != local) free(path);
                return node;
            }
            Frame *f = &path[depth - 1u];
            f->children[f->used++] = node;
            if (f->used < f->arity) {
                id = tu_child(b->universe, f->id, f->used);
                break;
            }
            node = alias_node_add(b, f->id, f->arity, f->children);
            if (node == UINT32_MAX) goto failed;
            --depth;
        }
    }
failed:
    while (depth) free(path[--depth].children);
    if (path != local) free(path);
    return UINT32_MAX;
}

/* Every expression uses a common application symbol. Its head is an
 * argument too, since an alias can equate two function symbols. Leaves
 * have distinct names supplied by the interned coordinates. */
static EufCC *alias_congruence(const AliasBuilder *b) {
    EufCC *cc = euf_new();
    if (!cc) return NULL;
    for (uint32_t i = 0; i < b->node_len; ++i) {
        const AliasNode *n = &b->nodes[i];
        if (euf_term(cc, n->arity ? 0u : i, n->children, n->arity) != i) {
            euf_free(cc);
            return NULL;
        }
    }
    return cc;
}

/* AtomIds distinguish numeric representations that the current dialect
 * can identify. Treat equal numeric leaves as reflexive inputs, including
 * below function applications. A storage ID alone is insufficient here. */
static bool alias_link_numbers(AliasBuilder *b, bool *has_numbers) {
    uint32_t count = 0u;
    for (uint32_t i = 0; i < b->node_len; ++i) {
        AliasNode *p = &b->nodes[i];
        if (p->arity || p->sym != SYMBOL_ID_NONE) continue;
        Atom *x = term_universe_get_atom(b->universe, p->id);
        if (!x) return false;
        if (atom_is_number(x)) ++count;
    }
    *has_numbers = count != 0u;
    if (count < 2u) return true;
    uint32_t cap = next_pow2_u32(count), mask = cap - 1u;
    uint32_t *numbers = alias_calloc(cap, sizeof(*numbers));
    if (!numbers) return false;
    for (uint32_t i = 0; i < b->node_len; ++i) {
        AliasNode *p = &b->nodes[i];
        if (p->arity || p->sym != SYMBOL_ID_NONE) continue;
        Atom *x = term_universe_get_atom(b->universe, p->id);
        if (!x) goto failed;
        if (!atom_is_number(x)) continue;
        uint32_t k = alias_mix_u32(atom_lane_hash(x)) & mask;
        while (numbers[k]) {
            uint32_t j = numbers[k] - 1u;
            Atom *other = term_universe_get_atom(b->universe, b->nodes[j].id);
            if (!other) goto failed;
            if (atom_eq(x, other)) {
                alias_uf_union(b->nodes, i, j);
                break;
            }
            k = (k + 1u) & mask;
        }
        if (!numbers[k]) numbers[k] = i + 1u;
    }
    free(numbers);
    return true;
failed:
    free(numbers);
    return false;
}

static bool alias_close(AliasBuilder *b) {
    for (uint32_t i = 0; i < b->node_len; ++i) {
        if (!b->nodes[i].arity) continue;
        EufCC *cc = alias_congruence(b);
        if (!cc) return false;
        for (uint32_t j = 0; j < b->node_len; ++j) {
            uint32_t parent = b->nodes[j].parent;
            if (parent != j && !euf_merge(cc, j, parent, j)) {
                euf_free(cc);
                return false;
            }
        }
        for (uint32_t j = 0; j < b->node_len; ++j)
            alias_uf_union(b->nodes, j, euf_representative(cc, j));
        euf_free(cc);
        break;
    }
    return true;
}

/* One equation between neighbours of an alias atom.  PREFER says which side a
 * preference edge points to: none for `=e`, the right for `=e>`, the left
 * for `=e<`. */
typedef enum {
    ALIAS_PREFER_NONE = 0,
    ALIAS_PREFER_RIGHT,
    ALIAS_PREFER_LEFT,
} AliasPrefer;

typedef struct {
    Atom *lhs;
    Atom *rhs;
    AliasPrefer prefer;
} AliasEdgePair;

/* Order two members for printing: the smaller first, then by the standard
 * order of terms; never by AtomId, which follows interning order. */
static int alias_member_order(TermUniverse *u, const AliasNode *a,
                              const AliasNode *b) {
    if (a->size != b->size)
        return a->size < b->size ? -1 : 1;
    Atom *x = term_universe_get_atom(u, a->id);
    Atom *y = term_universe_get_atom(u, b->id);
    int ordering = 0;
    if (x && y && petta_semantics_term_compare(x, y, &ordering))
        return ordering < 0 ? -1 : ordering > 0 ? 1 : 0;
    return 0;
}

typedef struct {
    TermUniverse *universe;
    const AliasNode *node;
} AliasMember;

static int alias_compare_members(const void *pa, const void *pb) {
    const AliasMember *a = pa, *b = pb;
    return alias_member_order(a->universe, a->node, b->node);
}

/* The members of the sink components of the preference edges: the members no
 * other member is preferred over without being preferred back.  Iterative
 * Tarjan over the nodes; marks SINK[i] for every such member. */
static bool alias_preference_sinks(uint32_t n, const uint32_t *from,
                                   const uint32_t *to, size_t m, bool *sink) {
    if (!m) {
        for (uint32_t i = 0u; i < n; i++) sink[i] = true;
        return true;
    }
    uint32_t *start = alias_calloc((size_t)n + 1u, sizeof(*start));
    uint32_t *adj = cetta_malloc(sizeof(*adj) * m);
    uint32_t *fill = cetta_malloc(sizeof(*fill) * n);
    if (!start || !adj || !fill) {
        free(start);
        free(adj);
        free(fill);
        return false;
    }
    for (size_t e = 0u; e < m; e++)
        start[from[e] + 1u]++;
    for (uint32_t i = 0u; i < n; i++)
        start[i + 1u] += start[i];
    for (uint32_t i = 0u; i < n; i++)
        fill[i] = start[i];
    for (size_t e = 0u; e < m; e++)
        adj[fill[from[e]]++] = to[e];
    free(fill);

    uint32_t *index = cetta_malloc(sizeof(*index) * (n ? n : 1u));
    uint32_t *low = cetta_malloc(sizeof(*low) * (n ? n : 1u));
    uint32_t *comp = cetta_malloc(sizeof(*comp) * (n ? n : 1u));
    bool *on_stack = alias_calloc(n ? n : 1u, sizeof(*on_stack));
    uint32_t *stack = cetta_malloc(sizeof(*stack) * (n ? n : 1u));
    uint32_t *call = cetta_malloc(sizeof(*call) * (n ? n : 1u));
    uint32_t *edge_at = cetta_malloc(sizeof(*edge_at) * (n ? n : 1u));
    bool ok = false;
    if (!index || !low || !comp || !on_stack || !stack || !call || !edge_at)
        goto done;
    for (uint32_t i = 0u; i < n; i++)
        index[i] = UINT32_MAX;
    uint32_t next_index = 0u, sp = 0u, comps = 0u;
    for (uint32_t root = 0u; root < n; root++) {
        if (index[root] != UINT32_MAX)
            continue;
        uint32_t depth = 0u;
        call[depth++] = root;
        index[root] = low[root] = next_index++;
        edge_at[root] = start[root];
        stack[sp++] = root;
        on_stack[root] = true;
        while (depth) {
            uint32_t v = call[depth - 1u];
            if (edge_at[v] < start[v + 1u]) {
                uint32_t w = adj[edge_at[v]++];
                if (index[w] == UINT32_MAX) {
                    index[w] = low[w] = next_index++;
                    edge_at[w] = start[w];
                    stack[sp++] = w;
                    on_stack[w] = true;
                    call[depth++] = w;
                } else if (on_stack[w] && index[w] < low[v]) {
                    low[v] = index[w];
                }
                continue;
            }
            if (low[v] == index[v]) {
                uint32_t w;
                do {
                    w = stack[--sp];
                    on_stack[w] = false;
                    comp[w] = comps;
                } while (w != v);
                comps++;
            }
            depth--;
            if (depth && low[v] < low[call[depth - 1u]])
                low[call[depth - 1u]] = low[v];
        }
    }
    bool *leaves = alias_calloc(comps ? comps : 1u, sizeof(*leaves));
    if (!leaves) goto done;
    for (size_t e = 0u; e < m; e++)
        if (comp[from[e]] != comp[to[e]])
            leaves[comp[from[e]]] = true;
    for (uint32_t i = 0u; i < n; i++)
        sink[i] = !leaves[comp[i]];
    free(leaves);
    ok = true;
done:
    free(edge_at);
    free(call);
    free(stack);
    free(on_stack);
    free(comp);
    free(low);
    free(index);
    free(adj);
    free(start);
    return ok;
}

static bool alias_equation(const Atom *atom) {
    return atom && atom->kind == ATOM_EXPR && atom->expr.len >= 3u &&
           atom->expr.elems[0] && atom->expr.elems[0]->kind == ATOM_SYMBOL &&
           space_theory_classify_head_arity(atom_head_symbol_id(atom),
                                           atom->expr.len) == SPACE_THEORY_ATOM_EQUATION;
}

static bool space_alias_append_equation_edges(Atom *atom, AliasEdgePair **edges,
                                              size_t *edge_len, size_t *edge_cap) {
    if (!alias_equation(atom)) return true;
    SymbolId form = atom_head_symbol_id(atom);
    AliasPrefer prefer = form == g_builtin_syms.equals_e_right
        ? ALIAS_PREFER_RIGHT
        : form == g_builtin_syms.equals_e_left ? ALIAS_PREFER_LEFT
                                               : ALIAS_PREFER_NONE;
    /* (=e a1 ... an) equates each member with its right neighbour. */
    for (CettaExprIndex k = 1u; k + 1u < atom->expr.len; k++) {
        Atom *lhs = atom->expr.elems[k];
        Atom *rhs = atom->expr.elems[k + 1u];
        if (!lhs || !rhs || atom_has_vars(lhs) || atom_has_vars(rhs) ||
            atom_eq(lhs, rhs))
            continue;
        if (*edge_len == *edge_cap) {
            size_t next = *edge_cap ? *edge_cap * 2u : 8u;
            if (next <= *edge_cap || next > SIZE_MAX / sizeof(**edges)) return false;
            AliasEdgePair *grown = cetta_realloc(*edges, sizeof(**edges) * next);
            if (!grown) return false;
            *edges = grown;
            *edge_cap = next;
        }
        (*edges)[(*edge_len)++] = (AliasEdgePair){lhs, rhs, prefer};
    }
    return true;
}

static bool space_alias_rebuild_locked(Space *s, SpaceAliasTable *t,
                                       uint64_t global_eq_epoch,
                                       uint64_t eq_rev, uint64_t overlay_stamp,
                                       uint64_t mod_dep_epoch) {
    space_alias_clear_maps(t);
    t->built_global_equational_epoch = global_eq_epoch;
    t->built_equational_revision = eq_rev;
    t->built_overlay_equational_epoch = overlay_stamp;
    t->built_module_dep_epoch = mod_dep_epoch;
    uint64_t u_inst = s->native.universe ? s->native.universe->instance_id : 0u;
    uint64_t u_epoch = s->native.universe ? s->native.universe->storage_epoch : 0u;
    t->built_universe_instance = u_inst;
    t->built_universe_storage_epoch = u_epoch;

    if (!s->native.universe)
        return true;

    AliasEdgePair *edges = NULL;
    size_t edge_len = 0u, edge_cap = 0u;

    /* Collect active alias atoms (preserving
     * O(delta) suffix catch-up on plain native spaces). */
    Atom **equation_atoms = NULL;
    size_t equation_count = 0u;
    if (!space_collect_aliases(s, &t->equation_cache, &equation_atoms, &equation_count))
        return false;
    for (size_t i = 0u; i < equation_count; i++) {
        if (!space_alias_append_equation_edges(equation_atoms[i], &edges,
                                               &edge_len, &edge_cap)) {
            free(equation_atoms);
            free(edges);
            return false;
        }
    }
    free(equation_atoms);

    if (edge_len == 0u) {
        /* When no active equations remain, the table stays inactive even when
         * equational_revision > 0. */
        free(edges);
        return true;
    }

    AliasBuilder builder = {.universe = s->native.universe};

    uint32_t *pref_from = cetta_malloc(sizeof(*pref_from) * edge_len);
    uint32_t *pref_to = cetta_malloc(sizeof(*pref_to) * edge_len);
    bool *sink = NULL;
    uint32_t *class_rep = NULL, *class_count = NULL, *first = NULL;
    bool ok = false;
    if (!pref_from || !pref_to) goto done;
    size_t pref_len = 0u;
    for (size_t i = 0u; i < edge_len; i++) {
        uint32_t l_idx = alias_builder_intern_term(&builder, edges[i].lhs);
        uint32_t r_idx = alias_builder_intern_term(&builder, edges[i].rhs);
        if (l_idx == UINT32_MAX || r_idx == UINT32_MAX)
            goto done;
        if (edges[i].prefer == ALIAS_PREFER_RIGHT) {
            pref_from[pref_len] = l_idx;
            pref_to[pref_len++] = r_idx;
        } else if (edges[i].prefer == ALIAS_PREFER_LEFT) {
            pref_from[pref_len] = r_idx;
            pref_to[pref_len++] = l_idx;
        }
        alias_uf_union(builder.nodes, l_idx, r_idx);
    }
    free(edges);
    edges = NULL;
    bool numbers;
    if (!alias_link_numbers(&builder, &numbers) || !alias_close(&builder)) goto done;

    /* The printed member of each class: among the members of the sink
     * components of the preference edges, the smallest, then the first in
     * the standard order of terms.  Without preference edges every member is
     * its own sink.  Nothing depends on AtomIds, atom order or unrelated atoms. */
    sink = cetta_malloc(sizeof(*sink) * builder.node_len);
    if (!sink || !alias_preference_sinks(builder.node_len, pref_from, pref_to, pref_len, sink))
        goto done;
    free(pref_from);
    free(pref_to);
    pref_from = pref_to = NULL;
    class_rep = cetta_malloc(sizeof(*class_rep) * builder.node_len);
    class_count = alias_calloc(builder.node_len, sizeof(*class_count));
    if (!class_rep || !class_count) goto done;
    for (uint32_t i = 0u; i < builder.node_len; i++)
        class_rep[i] = UINT32_MAX;
    bool atomic_only = true, symbol_only = true;
    uint32_t symbol_count = 0u, value_count = 0u;
    for (uint32_t i = 0u; i < builder.node_len; i++) {
        uint32_t root = alias_uf_find(builder.nodes, i);
        class_count[root]++;
        if (builder.nodes[i].arity != 0u)
            atomic_only = false;
        if (builder.nodes[i].sym != SYMBOL_ID_NONE)
            ++symbol_count;
        else {
            symbol_only = false;
            if (!builder.nodes[i].arity) {
                t->has_non_symbol_leaf_alias = true;
                ++value_count;
            }
        }
        if (!sink[i])
            continue;
        uint32_t best = class_rep[root];
        if (best == UINT32_MAX ||
            alias_member_order(builder.universe, &builder.nodes[i],
                               &builder.nodes[best]) < 0) {
            class_rep[root] = i;
        }
    }
    free(sink);
    sink = NULL;

    /* Count non-trivial class members. */
    size_t nontrivial_members = 0u;
    size_t sym_alias_count = 0u;
    for (uint32_t i = 0u; i < builder.node_len; i++) {
        uint32_t root = alias_uf_find(builder.nodes, i);
        if (class_count[root] < 2u)
            continue;
        nontrivial_members++;
        if (builder.nodes[i].sym != SYMBOL_ID_NONE)
            sym_alias_count++;
    }

    if (nontrivial_members == 0u) {
        ok = true;
        goto done;
    }

    t->active_edge_count = edge_len;
    t->atomic_only = atomic_only;
    t->symbol_only = symbol_only;

    if (symbol_count) {
        t->carrier_sym_cap = next_pow2_u32(symbol_count);
        t->carrier_syms = alias_calloc(t->carrier_sym_cap, sizeof(SymbolId));
        if (!t->carrier_syms) goto done;
        for (uint32_t i = 0; i < builder.node_len; ++i)
            if (builder.nodes[i].sym != SYMBOL_ID_NONE)
                carrier_sym_insert(t->carrier_syms, t->carrier_sym_cap, builder.nodes[i].sym);
    }
    if (value_count) {
        t->carrier_value_cap = next_pow2_u32(value_count);
        t->carrier_values = cetta_malloc(sizeof(AtomId) * t->carrier_value_cap);
        if (!t->carrier_values) goto done;
        for (uint32_t i = 0u; i < t->carrier_value_cap; i++)
            t->carrier_values[i] = CETTA_ATOM_ID_NONE;
        for (uint32_t i = 0u; i < builder.node_len; i++) {
            if (builder.nodes[i].arity || builder.nodes[i].sym != SYMBOL_ID_NONE)
                continue;
            AtomId id = builder.nodes[i].id;
            t->carrier_values[carrier_value_slot(builder.universe, t,
                term_universe_get_atom(builder.universe, id))] = id;
        }
    }

    /* Populate sym_alias and atom_alias maps. */
    if (sym_alias_count > 0u) {
        t->sym_alias_cap = next_pow2_u32(sym_alias_count);
        t->sym_alias = alias_calloc(t->sym_alias_cap, sizeof(*t->sym_alias));
        if (!t->sym_alias) goto done;
    }
    /* Each member has at most one additional child-normalized key. */
    t->atom_alias_cap = next_pow2_u32(nontrivial_members * (atomic_only ? 1u : 2u));
    t->atom_alias = alias_calloc(t->atom_alias_cap, sizeof(*t->atom_alias));
    if (!t->atom_alias) goto done;
    for (uint32_t i = 0u; i < t->atom_alias_cap; i++)
        t->atom_alias[i].key = CETTA_ATOM_ID_NONE;

    for (uint32_t i = 0u; i < builder.node_len; i++) {
        uint32_t root = alias_uf_find(builder.nodes, i);
        if (class_count[root] < 2u)
            continue;
        AtomId rep_id = builder.nodes[class_rep[root]].id;
        atom_alias_insert(t->atom_alias, t->atom_alias_cap,
                          builder.nodes[i].id, rep_id);
        if (builder.nodes[i].sym != SYMBOL_ID_NONE) {
            sym_alias_insert(t->sym_alias, t->sym_alias_cap,
                             builder.nodes[i].sym, rep_id);
        }
    }

    /* A singleton between an alias and a changed leaf must carry the
     * normalized children upwards too. Nodes follow their children.
     * Returning a class's chosen member directly also handles a preference
     * for a compound containing a member of its own class. */
    if (!atomic_only) {
        AtomId *normalized = cetta_malloc(sizeof(*normalized) * builder.node_len);
        if (!normalized) goto done;
        AtomId *args = NULL;
        uint32_t capacity = 0u;
        for (uint32_t i = 0; i < builder.node_len; ++i) {
            AliasNode *node = &builder.nodes[i];
            uint32_t root = alias_uf_find(builder.nodes, i);
            AtomId key = node->id;
            if (node->arity > capacity) {
                capacity = node->arity;
                AtomId *more = cetta_realloc(args, sizeof(*args) * capacity);
                if (!more) {
                    free(args);
                    free(normalized);
                    goto done;
                }
                args = more;
            }
            bool changed = false;
            for (uint32_t k = 0; k < node->arity; ++k) {
                uint32_t child = node->children[k];
                args[k] = normalized[child];
                changed |= args[k] != builder.nodes[child].id;
            }
            if (changed)
                key = tu_expr_from_ids(builder.universe, args, node->arity);
            if (key == CETTA_ATOM_ID_NONE) {
                free(args);
                free(normalized);
                goto done;
            }
            if (class_count[root] > 1u) {
                AtomId rep = builder.nodes[class_rep[root]].id;
                if (changed)
                    atom_alias_insert(t->atom_alias, t->atom_alias_cap, key, rep);
                normalized[i] = rep;
            } else {
                normalized[i] = key;
            }
        }
        free(args);
        free(normalized);
    }

    if (numbers) {
        t->value_slots = alias_calloc(t->atom_alias_cap, sizeof(*t->value_slots));
        if (!t->value_slots) goto done;
        uint32_t mask = t->atom_alias_cap - 1u;
        for (uint32_t i = 0; i < t->atom_alias_cap; ++i) {
            AtomId key = t->atom_alias[i].key;
            if (key == CETTA_ATOM_ID_NONE) continue;
            Atom *value = term_universe_get_atom(builder.universe, key);
            if (!value) goto done;
            uint32_t k = alias_mix_u32(atom_lane_hash(value)) & mask;
            while (t->value_slots[k]) k = (k + 1u) & mask;
            t->value_slots[k] = i + 1u;
        }
    }

    /* Gather each class once, in term order of first appearance. */
    first = cetta_malloc(sizeof(*first) * builder.node_len);
    if (!first) goto done;
    for (uint32_t i = 0u; i < builder.node_len; ++i) first[i] = UINT32_MAX;
    for (uint32_t i = builder.node_len; i-- > 0u;) {
        uint32_t root = alias_uf_find(builder.nodes, i);
        builder.nodes[i].next = first[root];
        first[root] = i;
    }

    /* Build symbol equivalence classes for aliased rule heads (e.g. (=e Pet Companion)). */
    if (sym_alias_count > 0u) {
        t->sym_class_members = cetta_malloc(sizeof(SymbolId) * sym_alias_count);
        t->sym_class_ranges = cetta_malloc(sizeof(*t->sym_class_ranges) *
                                           sym_alias_count);
        t->sym_class_cap = next_pow2_u32(sym_alias_count);
        t->sym_class_slots = alias_calloc(t->sym_class_cap,
                                          sizeof(*t->sym_class_slots));
        if (!t->sym_class_members || !t->sym_class_ranges || !t->sym_class_slots)
            goto done;
        uint32_t cursor = 0u;
        uint32_t range_len = 0u;
        for (uint32_t root = 0u; root < builder.node_len; root++) {
            if (class_count[root] < 2u ||
                alias_uf_find(builder.nodes, root) != root)
                continue;
            uint32_t start = cursor;
            for (uint32_t i = first[root]; i != UINT32_MAX; i = builder.nodes[i].next) {
                if (builder.nodes[i].sym != SYMBOL_ID_NONE) {
                    t->sym_class_members[cursor++] = builder.nodes[i].sym;
                }
            }
            uint32_t count = cursor - start;
            if (count >= 2u) {
                t->sym_class_ranges[range_len++] = (SymClassRange){
                    .offset = start,
                    .count = count,
                };
                uint32_t mask = t->sym_class_cap - 1u;
                for (uint32_t m = start; m < cursor; m++) {
                    SymbolId sym = t->sym_class_members[m];
                    for (uint32_t slot = alias_mix_u32(sym) & mask;;
                         slot = (slot + 1u) & mask) {
                        if (t->sym_class_slots[slot].key == SYMBOL_ID_NONE ||
                            t->sym_class_slots[slot].key == sym) {
                            t->sym_class_slots[slot] = (SymClassSlot){
                                .key = sym,
                                .offset = start,
                                .count = count,
                            };
                            break;
                        }
                    }
                }
            } else {
                cursor = start;
            }
        }
        t->sym_class_members_len = cursor;
        t->sym_class_range_len = range_len;
    }

    /* Every class's members: the printed member first, then the others by
     * size and the standard order of terms (eq:class lists them so). */
    t->class_members = cetta_malloc(sizeof(AtomId) * nontrivial_members);
    t->class_cap = next_pow2_u32(nontrivial_members * 2u + 2u);
    t->class_slots = alias_calloc(t->class_cap, sizeof(*t->class_slots));
    if (!t->class_members || !t->class_slots) goto done;
    for (uint32_t i = 0u; i < t->class_cap; i++)
        t->class_slots[i].key = CETTA_ATOM_ID_NONE;
    {
        uint32_t cursor = 0u;
        AliasMember *order = cetta_malloc(sizeof(*order) * builder.node_len);
        if (!order) goto done;
        for (uint32_t root = 0u; root < builder.node_len; root++) {
            if (class_count[root] < 2u ||
                alias_uf_find(builder.nodes, root) != root)
                continue;
            uint32_t len = 0u;
            for (uint32_t i = first[root]; i != UINT32_MAX; i = builder.nodes[i].next)
                if (i != class_rep[root])
                    order[len++] = (AliasMember){builder.universe, &builder.nodes[i]};
            if (len > 1u)
                qsort(order, len, sizeof(*order), alias_compare_members);
            uint32_t start = cursor;
            t->class_members[cursor++] = builder.nodes[class_rep[root]].id;
            for (uint32_t i = 0u; i < len; i++)
                t->class_members[cursor++] = order[i].node->id;
            uint32_t mask = t->class_cap - 1u;
            for (uint32_t m = start; m < cursor; m++) {
                AtomId id = t->class_members[m];
                for (uint32_t slot = alias_mix_u64(id) & mask;;
                     slot = (slot + 1u) & mask) {
                    if (t->class_slots[slot].key == CETTA_ATOM_ID_NONE ||
                        t->class_slots[slot].key == id) {
                        t->class_slots[slot] = (ClassSlot){
                            .key = id, .offset = start, .count = cursor - start};
                        break;
                    }
                }
            }
        }
        free(order);
        t->class_members_len = cursor;
    }

    ok = true;
done:
    free(edges);
    free(pref_from);
    free(pref_to);
    free(sink);
    free(first);
    free(class_rep);
    free(class_count);
    alias_builder_free(&builder);
    return ok;
}

/* A mask addresses backing positions, not just equation occurrences.
 * The existing prefix/module generations are globally increasing. */
static uint64_t space_alias_position_epoch(const Space *s) {
    uint64_t newest = s->overlay_base ? space_overlay_dependency_epoch(s) : 0u;
    uint32_t count = space_dependency_count(s);
    for (uint32_t d = 0u; d < count; ++d) {
        const Space *dep = space_dependency_at(s, d);
        if (dep && dep->overlay_base) {
            uint64_t backing = space_overlay_dependency_epoch(dep);
            if (newest < backing)
                newest = backing;
        }
    }
    return newest;
}

static SpaceAliasTable *space_alias_ensure_locked(Space *s) {
    if (!s || !space_may_have_equational_aliases(s))
        return NULL;
    uint64_t global_eq_epoch = atomic_load_explicit(
        &cetta_space_global_equational_epoch, memory_order_acquire);
    uint64_t mod_dep_epoch = space_module_dependency_epoch(s);
    uint64_t u_inst = s->native.universe ? s->native.universe->instance_id : 0u;
    uint64_t u_epoch = s->native.universe ? s->native.universe->storage_epoch : 0u;
    SpaceAliasTable *t = s->alias_table;
    uint64_t positions = (s->overlay_base || s->dep_count)
        ? space_alias_position_epoch(s) : 0u;
    if (positions == UINT64_MAX)
        return NULL;
    if (t &&
        t->built_position_epoch == positions &&
        t->built_global_equational_epoch == global_eq_epoch &&
        t->built_module_dep_epoch == mod_dep_epoch &&
        t->built_universe_instance == u_inst &&
        t->built_universe_storage_epoch == u_epoch &&
        (!s->overlay_base ||
         t->built_overlay_equational_epoch ==
             space_alias_overlay_equational_stamp(s))) {
        return t;
    }
    uint64_t eq_rev = space_equational_revision(s);
    uint64_t overlay_stamp = space_alias_overlay_equational_stamp(s);
    if (t &&
        t->built_position_epoch == positions &&
        t->built_equational_revision == eq_rev &&
        t->built_overlay_equational_epoch == overlay_stamp &&
        t->built_module_dep_epoch == mod_dep_epoch &&
        t->built_universe_instance == u_inst &&
        t->built_universe_storage_epoch == u_epoch) {
        t->built_global_equational_epoch = global_eq_epoch;
        return t;
    }
    if (!t) {
        t = alias_calloc(1u, sizeof(*t));
        if (!t)
            return NULL;
        s->alias_table = t;
    }
    t->built_position_epoch = positions;
    if (!space_alias_rebuild_locked(s, t, global_eq_epoch, eq_rev, overlay_stamp,
                                    mod_dep_epoch)) {
        /* An incomplete index must never satisfy either freshness check. */
        space_alias_clear_maps(t);
        t->built_position_epoch = UINT64_MAX;
        return NULL;
    }
    return t;
}

bool space_has_active_equations_slow(Space *s) {
    if (!s)
        return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
    SPACE_MAINTAIN(maint, s);
    SpaceAliasTable *t = space_alias_ensure_locked(s);
    return t && t->active_edge_count > 0u;
}

/* ── Carrier & Normalization Queries ────────────────────────────────────── */

typedef struct {
    const Space *space;
    const SpaceAliasTable *table;
    uint64_t count;
} AliasRead;

/* Only a table mentioning numbers needs this secondary lookup. Keep
 * unchanged terms in their original representation on a miss. */
static AtomId alias_lookup(const Space *s, const SpaceAliasTable *t, Atom *term) {
    TermUniverse *u = s->native.universe;
    AtomId rep = atom_alias_find(t, term_universe_lookup_atom_id(u, term));
    if (rep != CETTA_ATOM_ID_NONE || !t->value_slots) return rep;
    uint32_t mask = t->atom_alias_cap - 1u;
    for (uint32_t k = alias_mix_u32(atom_lane_hash(term)) & mask; t->value_slots[k];
         k = (k + 1u) & mask) {
        AtomAliasSlot slot = t->atom_alias[t->value_slots[k] - 1u];
        if (atom_eq(term, term_universe_get_atom(u, slot.key))) return slot.rep;
    }
    return CETTA_ATOM_ID_NONE;
}

/* Whether TERM is a leaf that occurs in an edge. */
static bool carrier_leaf(const Atom *term, void *ctx) {
    const AliasRead *read = ctx;
    const SpaceAliasTable *t = read->table;
    if (term->kind == ATOM_SYMBOL)
        return carrier_sym_contains(t, atom_head_symbol_id(term));
    if (!t->has_non_symbol_leaf_alias ||
        (term->kind != ATOM_GROUNDED && !(term->kind == ATOM_EXPR && !term->expr.len)))
        return false;
    return t->carrier_values[carrier_value_slot(
        read->space->native.universe, t, (Atom *)term)] != CETTA_ATOM_ID_NONE;
}

static bool term_touches_carrier_locked(const Space *s, const SpaceAliasTable *t,
                                        const Atom *term) {
    AliasRead read = {s, t, 0u};
    return term && t && t->active_edge_count && atom_tree_any(term, carrier_leaf, &read);
}

static const ClassSlot *alias_atom_class(const Space *s, const SpaceAliasTable *t,
                                         const Atom *term) {
    if (term->kind == ATOM_VAR || (term->kind == ATOM_EXPR && term->expr.len))
        return NULL;
    if (term->kind == ATOM_SYMBOL ? !carrier_sym_contains(t, atom_head_symbol_id(term))
                                  : !t->has_non_symbol_leaf_alias)
        return NULL;
    AtomId id = term_universe_lookup_atom_id(s->native.universe, (Atom *)term);
    const ClassSlot *slot = class_find(t, id);
    if (!slot && t->value_slots) slot = class_find(t, alias_lookup(s, t, (Atom *)term));
    return slot && slot->count >= 2u ? slot : NULL;
}

static Atom *alias_representative(const Space *s, const SpaceAliasTable *t,
                                  Atom *term) {
    if (!term || term->kind == ATOM_VAR || atom_has_vars(term)) return term;
    AtomId rep;
    if (term->kind == ATOM_SYMBOL)
        rep = sym_alias_find(t, atom_head_symbol_id(term));
    else {
        if (term->kind == ATOM_GROUNDED && !t->has_non_symbol_leaf_alias) return term;
        rep = alias_lookup(s, t, term);
    }
    if (rep == CETTA_ATOM_ID_NONE) return term;
    Atom *member = term_universe_get_atom(s->native.universe, rep);
    return member ? member : term;
}

typedef enum { ALIAS_NORMALIZE, ALIAS_GENERALIZE, ALIAS_EXPAND } AliasMapping;

/* Walk every occurrence, including the head. Allocate a draft only on
 * the first change. A choice is a mixed-radix index in leaf order.
 * Generalization only selects candidates, never a final binding. */
static Atom *alias_map(const Space *s, const SpaceAliasTable *t, Arena *arena,
                       Atom *term, AliasMapping mode, uint64_t choice) {
    typedef struct { Atom *source, *draft; CettaExprIndex pos; } Frame;
    Frame local[24], *frames = local;
    size_t depth = 0u, capacity = sizeof(local) / sizeof(*local);
    AliasRead read = {s, t, 0u};
    Atom *value = alias_current_names(arena, term);
    while (value) {
        bool compound = value->kind == ATOM_EXPR && value->expr.len;
        if (mode == ALIAS_GENERALIZE && !t->atomic_only && compound &&
            (value->expr.elems[0]->kind != ATOM_SYMBOL ||
             carrier_sym_contains(t, atom_head_symbol_id(value)))) {
            value = atom_var_with_id(arena, "eq", fresh_var_id());
        } else if (compound) {
            if (depth == capacity) {
                capacity *= 2u;
                Frame *more = cetta_malloc(capacity * sizeof(*more));
                memcpy(more, frames, depth * sizeof(*frames));
                if (frames != local) free(frames);
                frames = more;
            }
            frames[depth++] = (Frame){value, NULL, 0u};
            value = value->expr.elems[0];
            continue;
        } else if (mode == ALIAS_NORMALIZE) {
            value = alias_representative(s, t, value);
        } else if (mode == ALIAS_GENERALIZE) {
            /* A value that is only part of what an edge relates equals
             * nothing but itself. */
            if (carrier_leaf(value, &read) &&
                (value->kind == ATOM_SYMBOL ||
                 alias_lookup(s, t, value) != CETTA_ATOM_ID_NONE))
                value = atom_var_with_id(arena, "eq", fresh_var_id());
        } else {
            const ClassSlot *slot = alias_atom_class(s, t, value);
            if (slot) {
                AtomId id = t->class_members[slot->offset + choice % slot->count];
                choice /= slot->count;
                value = term_universe_get_atom(s->native.universe, id);
            }
        }
        while (value && depth) {
            Frame *f = &frames[depth - 1u];
            CettaExprLen len = f->source->expr.len;
            if (!f->draft && value != f->source->expr.elems[f->pos]) {
                f->draft = atom_expr_builder_begin(arena, len);
                if (!f->draft) { value = NULL; break; }
                memcpy(f->draft->expr.elems, f->source->expr.elems,
                       f->pos * sizeof(*f->source->expr.elems));
            }
            if (f->draft) f->draft->expr.elems[f->pos] = value;
            if (++f->pos < len) {
                value = f->source->expr.elems[f->pos];
                break;
            }
            value = f->draft ? atom_expr_builder_finish(arena, f->draft) : f->source;
            if (mode == ALIAS_NORMALIZE)
                value = alias_representative(s, t, value);
            --depth;
        }
        if (!depth) break;
    }
    if (frames != local) free(frames);
    return value;
}

bool space_alias_head_in_carrier_slow(Space *s, SymbolId head) {
    if (!space_may_have_equational_aliases(s) || head == SYMBOL_ID_NONE)
        return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
    SPACE_MAINTAIN(maint, s);
    SpaceAliasTable *t = space_alias_ensure_locked(s);
    return t && t->active_edge_count > 0u && carrier_sym_contains(t, head);
}

bool space_alias_term_touches_carrier_slow(Space *s, const Atom *term) {
    if (!space_may_have_equational_aliases(s) || !term)
        return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
    SPACE_MAINTAIN(maint, s);
    SpaceAliasTable *t = space_alias_ensure_locked(s);
    if (!t || t->active_edge_count == 0u)
        return false;
    return term_touches_carrier_locked(s, t, term);
}

bool space_alias_has_non_symbol_carrier(Space *s) {
    if (!space_may_have_equational_aliases(s))
        return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
    SPACE_MAINTAIN(maint, s);
    SpaceAliasTable *t = space_alias_ensure_locked(s);
    return t && t->active_edge_count > 0u && t->has_non_symbol_leaf_alias;
}

Atom *space_alias_normalize_atom(Space *s, Arena *arena, Atom *term) {
    if (!space_may_have_equational_aliases(s) || !arena || !term)
        return term;
    CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
    SPACE_MAINTAIN(maint, s);
    SpaceAliasTable *t = space_alias_ensure_locked(s);
    if (!t || t->active_edge_count == 0u ||
        !term_touches_carrier_locked(s, t, term))
        return term;
    return alias_map(s, t, arena, term, ALIAS_NORMALIZE, 0u);
}

bool space_alias_same(Space *s, Arena *arena, Atom *left, Atom *right) {
    if (!left || !right)
        return left == right;
    if (atom_eq(left, right))
        return true;
    if (!space_may_have_equational_aliases(s) || !arena)
        return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
    SPACE_MAINTAIN(maint, s);
    SpaceAliasTable *t = space_alias_ensure_locked(s);
    if (!t || t->active_edge_count == 0u)
        return false;
    Atom *nl = term_touches_carrier_locked(s, t, left)
        ? alias_map(s, t, arena, left, ALIAS_NORMALIZE, 0u) : left;
    Atom *nr = term_touches_carrier_locked(s, t, right)
        ? alias_map(s, t, arena, right, ALIAS_NORMALIZE, 0u) : right;
    return atom_eq(nl, nr);
}

/* ── Affected-Head Cache ────────────────────────────────────────────────── */

static uint8_t head_affected_lookup(const SpaceAliasTable *t, SymbolId head) {
    if (!t || !t->head_affected || head == SYMBOL_ID_NONE)
        return 0u;
    uint32_t mask = t->head_affected_cap - 1u;
    for (uint32_t slot = alias_mix_u32(head) & mask;; slot = (slot + 1u) & mask) {
        if (t->head_affected[slot].key == head)
            return t->head_affected[slot].state;
        if (t->head_affected[slot].key == SYMBOL_ID_NONE)
            return 0u;
    }
}

static void head_affected_store(SpaceAliasTable *t, SymbolId head,
                                uint8_t state) {
    if ((t->head_affected_used + 1u) * 2u >= t->head_affected_cap) {
        uint32_t next_cap = t->head_affected_cap ? t->head_affected_cap * 2u : 32u;
        if (next_cap <= t->head_affected_cap) return;
        HeadAffectedSlot *next = alias_calloc(next_cap, sizeof(*next));
        if (!next) return;
        uint32_t mask = next_cap - 1u;
        for (uint32_t i = 0u; i < t->head_affected_cap; i++) {
            if (t->head_affected[i].key == SYMBOL_ID_NONE)
                continue;
            for (uint32_t slot = alias_mix_u32(t->head_affected[i].key) & mask;;
                 slot = (slot + 1u) & mask) {
                if (next[slot].key == SYMBOL_ID_NONE) {
                    next[slot] = t->head_affected[i];
                    break;
                }
            }
        }
        free(t->head_affected);
        t->head_affected = next;
        t->head_affected_cap = next_cap;
    }
    uint32_t mask = t->head_affected_cap - 1u;
    for (uint32_t slot = alias_mix_u32(head) & mask;; slot = (slot + 1u) & mask) {
        if (t->head_affected[slot].key == SYMBOL_ID_NONE) {
            t->head_affected[slot] = (HeadAffectedSlot){head, state};
            t->head_affected_used++;
            return;
        }
        if (t->head_affected[slot].key == head) {
            t->head_affected[slot].state = state;
            return;
        }
    }
}

bool space_alias_head_affected_slow(Space *s, SymbolId head) {
    if (!space_may_have_equational_aliases(s) || head == SYMBOL_ID_NONE)
        return false;
    CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
    {
        SPACE_MAINTAIN(maint, s);
        SpaceAliasTable *t = space_alias_ensure_locked(s);
        if (!t || t->active_edge_count == 0u)
            return false;
        if (carrier_sym_contains(t, head))
            return true;
        uint64_t eq_rev = space_equation_revision(s);
        uint64_t ov_dep = s->overlay_base ? space_overlay_dependency_epoch(s) : 0u;
        if (t->head_cache_eq_rev != eq_rev ||
            t->head_cache_overlay_dep != ov_dep) {
            space_alias_clear_head_cache(t);
            t->head_cache_eq_rev = eq_rev;
            t->head_cache_overlay_dep = ov_dep;
        } else {
            uint8_t cached = head_affected_lookup(t, head);
            if (cached != 0u)
                return cached == 2u;
        }
    }

    /* Inspect equations of `head` outside the maintenance lock (cursor takes
     * its own index maintenance if needed). */
    bool affected = false;
    SpaceEquationCursor cursor;
    unsigned forms = CETTA_RULE_SYNTAX_ORDINARY | CETTA_RULE_SYNTAX_DIRECTIONAL;
    if (space_rule_cursor_init(s, head, forms, &cursor)) {
        for (;;) {
            SpaceEquationOccurrenceId id;
            SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
            if (step == SPACE_EQUATION_CURSOR_END)
                break;
            SpaceEquationOccurrence occ = {0};
            if (step != SPACE_EQUATION_CURSOR_ITEM ||
                !space_rule_occurrence_resolve(id, forms, &occ)) {
                affected = true;
                break;
            }
            if (occ.lhs && space_alias_term_touches_carrier(s, occ.lhs)) {
                affected = true;
                break;
            }
        }
    }

    {
        SPACE_MAINTAIN(maint, s);
        SpaceAliasTable *t = space_alias_ensure_locked(s);
        if (t && t->active_edge_count > 0u) {
            uint64_t eq_rev = space_equation_revision(s);
            uint64_t ov_dep =
                s->overlay_base ? space_overlay_dependency_epoch(s) : 0u;
            if (t->head_cache_eq_rev == eq_rev &&
                t->head_cache_overlay_dep == ov_dep) {
                head_affected_store(t, head, affected ? 2u : 1u);
            }
        }
    }
    return affected;
}

bool space_alias_collect_symbol_class(Space *s, SymbolId head,
                                      SymbolId **out_syms, size_t *out_count) {
    if (out_syms)
        *out_syms = NULL;
    if (out_count)
        *out_count = 0u;
    if (!s || head == SYMBOL_ID_NONE || !out_syms || !out_count ||
        !space_may_have_equational_aliases(s))
        return true;
    CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
    SPACE_MAINTAIN(maint, s);
    SpaceAliasTable *t = space_alias_ensure_locked(s);
    const SymClassSlot *cls =
        (t && t->active_edge_count > 0u) ? sym_class_find(t, head) : NULL;
    if (!cls || cls->count < 2u)
        return true;
    SymbolId *copy = cetta_malloc(sizeof(*copy) * (size_t)cls->count);
    memcpy(copy, t->sym_class_members + cls->offset,
           sizeof(*copy) * (size_t)cls->count);
    *out_syms = copy;
    *out_count = cls->count;
    return true;
}

uint32_t space_alias_symbol_head_dependencies(
        Space *s, SymbolId head, SymbolId *out, uint32_t capacity) {
    if (!space_may_have_equational_aliases(s) || head == SYMBOL_ID_NONE ||
        !out || capacity == 0u)
        return 0u;
    CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
    SPACE_MAINTAIN(maint, s);
    SpaceAliasTable *t = space_alias_ensure_locked(s);
    /* With symbol-only representatives, equality of normalized heads
     * is exactly membership in the symbol class. A compound or numeric
     * representative may require comparing representations instead. */
    if (!t || !t->symbol_only || !carrier_sym_contains(t, head))
        return 0u;
    const SymClassSlot *cls = sym_class_find(t, head);
    if (!cls) {
        out[0] = head;
        return 1u;
    }
    if (cls->count > capacity)
        return 0u;
    memcpy(out, t->sym_class_members + cls->offset, sizeof(*out) * cls->count);
    return cls->count;
}

bool space_alias_visit_symbol_classes(Space *s,
                                      SpaceAliasSymbolClassVisitor visitor,
                                      void *ctx) {
    if (!s || !visitor || !space_may_have_equational_aliases(s))
        return true;
    SymbolId *members = NULL;
    SymClassRange *ranges = NULL;
    uint32_t member_len = 0u;
    uint32_t range_len = 0u;
    {
        CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
        SPACE_MAINTAIN(maint, s);
        SpaceAliasTable *t = space_alias_ensure_locked(s);
        if (!t || t->active_edge_count == 0u || t->sym_class_range_len == 0u)
            return true;
        member_len = t->sym_class_members_len;
        range_len = t->sym_class_range_len;
        members = cetta_malloc(sizeof(*members) * (size_t)member_len);
        ranges = cetta_malloc(sizeof(*ranges) * (size_t)range_len);
        memcpy(members, t->sym_class_members,
               sizeof(*members) * (size_t)member_len);
        memcpy(ranges, t->sym_class_ranges,
               sizeof(*ranges) * (size_t)range_len);
    }
    bool ok = true;
    for (uint32_t i = 0u; i < range_len; i++) {
        if (!visitor(members + ranges[i].offset, ranges[i].count, ctx)) {
            ok = false;
            break;
        }
    }
    free(ranges);
    free(members);
    return ok;
}

bool space_alias_head_has_rules(Space *s, SymbolId head,
                                unsigned admitted_forms) {
    if (!s || head == SYMBOL_ID_NONE)
        return false;
    unsigned base_forms = admitted_forms & ~CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS;
    if (space_rules_may_match_known_head(s, head, base_forms))
        return true;
    if (!(admitted_forms & CETTA_RULE_SYNTAX_EQUATIONAL_ALIAS) ||
        !space_may_have_equational_aliases(s))
        return false;

    SymbolId inline_members[16];
    SymbolId *members = NULL;
    uint32_t count = 0u;
    CETTA_SCOPED_SPACE_DEFINITIONS(alias_obs, s);
    {
        SPACE_MAINTAIN(maint, s);
        SpaceAliasTable *t = space_alias_ensure_locked(s);
        const SymClassSlot *cls =
            (t && t->active_edge_count > 0u) ? sym_class_find(t, head) : NULL;
        if (!cls || cls->count < 2u)
            return false;
        count = cls->count;
        members = count <= 16u
            ? inline_members
            : cetta_malloc(sizeof(*members) * (size_t)count);
        memcpy(members, t->sym_class_members + cls->offset,
               sizeof(*members) * (size_t)count);
    }
    bool found = false;
    for (uint32_t i = 0u; i < count; i++) {
        if (members[i] == head)
            continue;
        if (space_rules_may_match_known_head(s, members[i], base_forms)) {
            found = true;
            break;
        }
    }
    if (members != inline_members)
        free(members);
    return found;
}

/* ── Structural Pattern Match Modulo =e ─────────────────────────────────── */

typedef struct {
    Atom *left;
    Atom *right;
    uint16_t expand_depth;
} AliasMatchPair;

#define ALIAS_MATCH_MAX_EXPAND_DEPTH 64u

static bool alias_match_ensure_cap(AliasMatchPair **stack,
                                   AliasMatchPair *local,
                                   size_t used, size_t *capacity,
                                   size_t need) {
    if (need <= *capacity - used)
        return true;
    if (need > SIZE_MAX / sizeof(AliasMatchPair) / 2u - used)
        cetta_oom(SIZE_MAX);
    size_t next = 2u * (used + need);
    AliasMatchPair *more = cetta_malloc(sizeof(*more) * next);
    memcpy(more, *stack, used * sizeof(*more));
    if (*stack != local)
        free(*stack);
    *stack = more;
    *capacity = next;
    return true;
}

/* Collect compound representatives of length TARGET_LEN in GROUND_TERM's
 * non-trivial congruence class. When GROUND_TERM already has that shape, put
 * it first so raw subterm bindings take precedence before class expansion.
 * Returns false when no compound class applies and direct structural matching
 * should run instead. */
static bool alias_class_expr_candidates(Space *s, Arena *arena,
                                        Atom *ground_term,
                                        CettaExprLen target_len,
                                        Atom **inline_buf, size_t inline_cap,
                                        Atom ***out_cands, size_t *out_count) {
    *out_cands = inline_buf;
    *out_count = 0u;
    if (!space_may_have_equational_aliases(s) || !arena || !ground_term)
        return false;
    bool has_class = false;
    Atom **cands = inline_buf;
    size_t count = 0u;
    size_t cap = inline_cap;
    {
        CETTA_SCOPED_SPACE_OBSERVE(alias_obs, s);
        SPACE_MAINTAIN(maint, s);
        SpaceAliasTable *t = space_alias_ensure_locked(s);
        if (!t || t->active_edge_count == 0u || t->atomic_only ||
            !term_touches_carrier_locked(s, t, ground_term))
            return false;
        Atom *norm = alias_map(s, t, arena, ground_term, ALIAS_NORMALIZE, 0u);
        AtomId id = term_universe_lookup_atom_id(s->native.universe, norm);
        const ClassSlot *slot = class_find(t, id);
        if (!slot || slot->count < 2u)
            return false;
        has_class = true;
        bool ground_matches_shape =
            ground_term->kind == ATOM_EXPR &&
            ground_term->expr.len == target_len;
        if (ground_matches_shape)
            cands[count++] = ground_term;
        for (uint32_t i = 0u; i < slot->count; i++) {
            Atom *m = term_universe_get_atom(
                s->native.universe, t->class_members[slot->offset + i]);
            if (!m || m->kind != ATOM_EXPR || m->expr.len != target_len)
                continue;
            if (ground_matches_shape && atom_eq(m, ground_term))
                continue;
            if (count == cap) {
                size_t next = cap * 2u;
                Atom **more = cetta_malloc(sizeof(*more) * next);
                memcpy(more, cands, sizeof(*more) * count);
                if (cands != inline_buf)
                    free(cands);
                cands = more;
                cap = next;
            }
            cands[count++] = m;
        }
    }
    for (size_t i = 0u; i < count; i++) {
        if (cands[i] != ground_term) {
            Atom *copy = atom_deep_copy(arena, cands[i]);
            if (copy)
                cands[i] = copy;
        }
    }
    *out_cands = cands;
    *out_count = count;
    return has_class;
}

/* Pending siblings share one binding environment. Preserve the raw term
 * at first binding, then compare repeated occurrences modulo the theory.
 * When an open compound meets a ground term in a non-trivial class, search
 * compound representatives of the same length in deterministic class order. */
static bool alias_match_pairs_work(Space *s, Arena *arena,
                                   const AliasMatchPair *initial,
                                   size_t initial_used,
                                   Bindings *env, bool bidirectional) {
    AliasMatchPair local[32], *stack = local;
    size_t capacity = sizeof(local) / sizeof(*local);
    if (initial_used > capacity) {
        capacity = initial_used;
        stack = cetta_malloc(sizeof(*stack) * capacity);
    }
    memcpy(stack, initial, initial_used * sizeof(*stack));
    size_t used = initial_used;
    bool ok = true;
    while (ok && used) {
        AliasMatchPair p = stack[--used];
        if (!p.left || !p.right) { ok = false; break; }
        if (p.left->kind == ATOM_VAR || (bidirectional && p.right->kind == ATOM_VAR)) {
            bool left = p.left->kind == ATOM_VAR;
            Atom *var = left ? p.left : p.right;
            Atom *term = left ? p.right : p.left;
            BindingValue existing = bindings_lookup_value_id(env, var->var_id);
            if (existing.skeleton) {
                Atom *resolved = bindings_apply_value(env, arena, existing);
                Atom *other = bindings_apply_if_vars(env, arena, term);
                stack[used++] = left
                    ? (AliasMatchPair){resolved, other, p.expand_depth}
                    : (AliasMatchPair){other, resolved, p.expand_depth};
            } else {
                ok = bindings_add_var(env, var, term);
            }
            continue;
        }
        bool left_open = atom_has_vars(p.left);
        bool right_open = atom_has_vars(p.right);
        if (!left_open && !right_open) {
            ok = space_alias_same(s, arena, p.left, p.right);
            continue;
        }
        if ((left_open && !right_open) ||
            (bidirectional && !left_open && right_open)) {
            Atom *open_term = left_open ? p.left : p.right;
            Atom *ground_term = left_open ? p.right : p.left;
            if (open_term->kind != ATOM_EXPR || open_term->expr.len == 0u) {
                ok = false;
                break;
            }
            CettaExprLen n = open_term->expr.len;
            Atom *inline_cands[8];
            Atom **cands = inline_cands;
            size_t cand_count = 0u;
            bool has_class = alias_class_expr_candidates(
                s, arena, ground_term, n, inline_cands,
                sizeof(inline_cands) / sizeof(*inline_cands),
                &cands, &cand_count);
            if (has_class) {
                if (cand_count == 0u) {
                    if (cands != inline_cands)
                        free(cands);
                    ok = false;
                    break;
                }
                if (cand_count == 1u) {
                    Atom *cand = cands[0];
                    if (cands != inline_cands)
                        free(cands);
                    bool expanded = cand != ground_term;
                    if (expanded &&
                        p.expand_depth >= ALIAS_MATCH_MAX_EXPAND_DEPTH) {
                        ok = false;
                        break;
                    }
                    uint16_t child_depth = expanded
                        ? (uint16_t)(p.expand_depth + 1u) : p.expand_depth;
                    alias_match_ensure_cap(&stack, local, used, &capacity, n);
                    for (size_t k = n; k > 0u;) {
                        --k;
                        stack[used++] = left_open
                            ? (AliasMatchPair){open_term->expr.elems[k],
                                               cand->expr.elems[k], child_depth}
                            : (AliasMatchPair){cand->expr.elems[k],
                                               open_term->expr.elems[k],
                                               child_depth};
                    }
                    continue;
                }
                alias_match_ensure_cap(&stack, local, used, &capacity, n);
                bool matched = false;
                for (size_t c = 0u; c < cand_count; c++) {
                    Atom *cand = cands[c];
                    bool expanded = cand != ground_term;
                    if (expanded &&
                        p.expand_depth >= ALIAS_MATCH_MAX_EXPAND_DEPTH)
                        continue;
                    uint16_t child_depth = expanded
                        ? (uint16_t)(p.expand_depth + 1u) : p.expand_depth;
                    for (size_t k = 0u; k < n; k++) {
                        size_t idx = n - 1u - k;
                        stack[used + k] = left_open
                            ? (AliasMatchPair){open_term->expr.elems[idx],
                                               cand->expr.elems[idx],
                                               child_depth}
                            : (AliasMatchPair){cand->expr.elems[idx],
                                               open_term->expr.elems[idx],
                                               child_depth};
                    }
                    Bindings trial;
                    if (!bindings_clone(&trial, env))
                        break;
                    if (alias_match_pairs_work(s, arena, stack, used + n,
                                               &trial, bidirectional)) {
                        bindings_free(env);
                        *env = trial;
                        matched = true;
                        break;
                    }
                    bindings_free(&trial);
                }
                if (cands != inline_cands)
                    free(cands);
                if (stack != local)
                    free(stack);
                return matched;
            }
        }
        if (p.left->kind == ATOM_EXPR && p.right->kind == ATOM_EXPR &&
            p.left->expr.len == p.right->expr.len) {
            size_t n = p.left->expr.len;
            alias_match_ensure_cap(&stack, local, used, &capacity, n);
            while (n) {
                --n;
                stack[used++] = (AliasMatchPair){
                    p.left->expr.elems[n], p.right->expr.elems[n],
                    p.expand_depth};
            }
        } else {
            ok = false;
        }
    }
    if (stack != local) free(stack);
    return ok;
}

static bool alias_match_pairs(Space *s, Arena *arena, Atom *pattern, Atom *target,
                              Bindings *env, bool bidirectional) {
    AliasMatchPair initial = {pattern, target, 0u};
    return alias_match_pairs_work(s, arena, &initial, 1u, env, bidirectional);
}

bool space_alias_match_pattern(Space *s, Arena *arena, Atom *pattern,
                               Atom *target, Bindings *env) {
    if (!s || !arena || !pattern || !target || !env)
        return false;
    return alias_match_pairs(s, arena, pattern, target, env, true);
}

CettaCount space_alias_query_equation_visit(Space *s, Atom *equation,
                                            Atom *query,
                                            unsigned admitted_forms,
                                            Arena *arena,
                                            QueryResultVisitor visitor,
                                            void *ctx) {
    if (!s || !equation || !query || !arena || !visitor)
        return 0u;
    CettaRuleDescriptor rule;
    if (!cetta_rule_view(equation, admitted_forms, &rule))
        return 0u;

    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    CettaFrameIdentity fresh =
        cetta_frame_identity_scope_fresh(&frame_identity_scope);
    Atom *lhs = atom_has_vars(rule.head)
        ? atom_freshen_epoch(arena, rule.head, fresh) : rule.head;
    Atom *rhs = atom_has_vars(rule.body)
        ? atom_freshen_epoch(arena, rule.body, fresh) : rule.body;
    if (!lhs || !rhs)
        return 0u;

    Bindings env;
    bindings_init(&env);
    bool bidirectional = rule.binding == CETTA_RULE_BIND_UNIFY;
    bool matched = alias_match_pairs(s, arena, lhs, query, &env,
                                     bidirectional);
    CettaCount emitted = 0u;
    if (matched) {
        Atom *result = bindings_apply_if_vars(&env, arena, rhs);
        if (result) {
            (void)visitor(result, &env, ctx);
            emitted = 1u;
        }
    }
    bindings_free(&env);
    return emitted;
}

/* ── Source-Ordered Candidate Collection (Head Aliases + Wildcards) ─────── */

static bool alias_collect_indexed_head_rules(
    Space *space, SymbolId head, unsigned admitted_forms,
    Atom ***out_rules, size_t *out_count);

bool space_alias_collect_head_rules(Space *s, SymbolId head,
                                    unsigned admitted_forms,
                                    Atom ***out_equations, size_t *out_count) {
    if (out_equations)
        *out_equations = NULL;
    if (out_count)
        *out_count = 0u;
    if (!s || !out_equations || !out_count)
        return false;

    bool head_aliased = head != SYMBOL_ID_NONE &&
                        space_alias_head_in_carrier(s, head);
    Atom **items = NULL;
    size_t len = 0u, cap = 0u;

    if (!head_aliased) {
        SpaceEquationCursor cursor;
        if (!space_rule_cursor_init(s, head, admitted_forms, &cursor))
            return true;
        for (;;) {
            SpaceEquationOccurrenceId id;
            SpaceEquationCursorStep step = space_equation_cursor_next(&cursor, &id);
            if (step == SPACE_EQUATION_CURSOR_END)
                break;
            SpaceEquationOccurrence occ = {0};
            if (step != SPACE_EQUATION_CURSOR_ITEM ||
                !space_rule_occurrence_resolve(id, admitted_forms, &occ) ||
                !occ.equation) {
                free(items);
                return false;
            }
            if (len == cap) {
                size_t next = cap ? cap * 2u : 8u;
                items = cetta_realloc(items, sizeof(*items) * next);
                cap = next;
            }
            items[len++] = occ.equation;
        }
        *out_equations = items;
        *out_count = len;
        return true;
    }

    if (alias_collect_indexed_head_rules(s, head, admitted_forms,
                                       out_equations, out_count))
        return true;

    /* When `head` is itself in the alias carrier (e.g. `(=e Pet Companion)`),
     * scan the composed view in exact source order so rules of every symbol
     * equivalent to `head` (plus wildcard rules) appear in exact authored
     * order with all duplicates preserved. */
    Arena scratch;
    arena_init(&scratch);
    Atom *head_atom = atom_symbol_id(&scratch, head);
    Atom *head_norm = space_alias_normalize_atom(s, &scratch, head_atom);
    CettaCount total = space_view_length64(s);
    for (CettaIndex i = 0u; i < total; i++) {
        if (!space_view_occurrence_may_be_rule(s, i))
            continue;
        Atom *atom = space_view_get_at64(s, i);
        CettaRuleDescriptor rule;
        if (!cetta_rule_view(atom, admitted_forms, &rule))
            continue;
        bool match_head = false;
        if (rule.head->kind == ATOM_VAR) {
            match_head = true;
        } else if (rule.head->kind == ATOM_EXPR && rule.head->expr.len > 0u) {
            Atom *lhs_head = rule.head->expr.elems[0];
            if (lhs_head->kind == ATOM_VAR) {
                match_head = true;
            } else if (lhs_head->kind == ATOM_SYMBOL) {
                Atom *lhs_head_norm =
                    space_alias_normalize_atom(s, &scratch, lhs_head);
                match_head = atom_eq(lhs_head_norm, head_norm);
            }
        }
        if (!match_head)
            continue;
        if (len == cap) {
            size_t next = cap ? cap * 2u : 8u;
            items = cetta_realloc(items, sizeof(*items) * next);
            cap = next;
        }
        items[len++] = atom;
    }
    arena_free(&scratch);
    *out_equations = items;
    *out_count = len;
    return true;
}

/* ── Candidate Atoms for eq:match ────────────────────────────────────────── */

/* The atoms that can equal an instance of a pattern modulo the classes, as a
 * superset in the space's own order; the caller's modulo match decides each.
 *
 * Over atomic classes the quotient is free, so those atoms are exactly the
 * atoms matching one of the pattern's expansions: every aliased atom replaced
 * by each member of its class.  Up to ALIAS_EXPANSION_LIMIT expansions are
 * asked of the space's index and merged by position, where positions are the
 * space's own atom indices (alias_positions_global).  Otherwise one
 * generalized pattern is asked, whose single scan keeps the space's order:
 * every subterm the classes can reach replaced by a fresh variable.  No index
 * of this module's own is kept, so a write costs nothing here. */
#define ALIAS_EXPANSION_LIMIT 64u

typedef struct {
    CettaIndex position;
    Atom *atom;
} AliasCandidate;

typedef struct {
    AliasCandidate *items;
    size_t len, cap;
} AliasCandidates;

static bool alias_candidates_push(AliasCandidates *c, CettaIndex position,
                                  Atom *atom) {
    if (c->len == c->cap) {
        if (c->cap > SIZE_MAX / sizeof(*c->items) / 2u)
            return false;
        size_t capacity = c->cap ? c->cap * 2u : 16u;
        AliasCandidate *items = cetta_realloc(c->items, sizeof(*c->items) * capacity);
        if (!items)
            return false;
        c->items = items;
        c->cap = capacity;
    }
    c->items[c->len++] = (AliasCandidate){position, atom};
    return true;
}

/* The atoms a scan of the space selects for PATTERN, copied into ARENA.
 * False when the scan declines or the view moves while it is read. */
static bool alias_collect_selected(Space *s, Arena *arena, Atom *pattern,
                                   AliasCandidates *out) {
    if (!s->match_backend.ops)
        return false; /* no cursor execution: the caller reads every atom */
    SpaceMatchScan scan;
    if (space_match_scan_open(&scan, s, arena, pattern,
                              SPACE_MATCH_SCAN_INDEX_ORDER, NULL) !=
        SPACE_MATCH_CURSOR_READY)
        return false;
    bool ok = true;
    for (;;) {
        SpaceMatchScanOccurrence read;
        SpaceMatchScanStep step = space_match_scan_next_occurrence(&scan, &read);
        if (step == SPACE_MATCH_SCAN_END)
            break;
        if (step != SPACE_MATCH_SCAN_OCCURRENCE) {
            ok = false;
            break;
        }
        Atom *atom = space_match_scan_occurrence_stored(&scan, read);
        if (!atom)
            continue;
        Atom *copy = atom_deep_copy(arena, atom);
        if (!copy || !alias_candidates_push(out, read.index, copy)) {
            ok = false;
            break;
        }
    }
    space_match_scan_release(&scan);
    return ok;
}

static bool alias_count_choice(const Atom *term, void *ctx) {
    AliasRead *read = ctx;
    const ClassSlot *slot = alias_atom_class(read->space, read->table, term);
    if (slot) read->count *= slot->count;
    return read->count > ALIAS_EXPANSION_LIMIT;
}

/* Once enumeration is more expensive, the general selector takes over. */
static uint64_t alias_expansion_count(const Space *s, const SpaceAliasTable *t,
                                      Atom *pattern) {
    AliasRead read = {s, t, 1u};
    atom_tree_any(pattern, alias_count_choice, &read);
    return read.count;
}

/* Whether scan positions name the space's own atoms, comparable across scans
 * and in the space's order: no facts kept in relations (whose positions
 * count each scan's own kept facts), no composed members, and no kind that
 * orders its reads. */
static bool alias_positions_global(const Space *s) {
    return !space_is_ordered(s) && space_dense_facts(s) == 0u &&
           !s->overlay_base && space_dependency_count(s) == 0u;
}

static int alias_candidate_position_order(const void *left, const void *right) {
    CettaIndex a = ((const AliasCandidate *)left)->position;
    CettaIndex b = ((const AliasCandidate *)right)->position;
    return a < b ? -1 : a > b;
}

/* A wildcard appears in every head's candidate list. Keep an occurrence
 * once by coordinate, including separate occurrences of the same atom. */
static void alias_candidates_sort_unique(AliasCandidates *candidates) {
    if (candidates->len < 2u)
        return;
    qsort(candidates->items, candidates->len, sizeof(*candidates->items),
          alias_candidate_position_order);
    size_t keep = 1u;
    for (size_t i = 1u; i < candidates->len; i++)
        if (candidates->items[keep - 1u].position != candidates->items[i].position)
            candidates->items[keep++] = candidates->items[i];
    candidates->len = keep;
}

static bool alias_candidates_finish(AliasCandidates *c, Atom ***out_atoms,
                                    size_t *out_count) {
    if (c->len == 0u) {
        free(c->items);
        return true;
    }
    Atom **atoms = cetta_malloc(sizeof(*atoms) * c->len);
    if (!atoms) {
        free(c->items);
        return false;
    }
    for (size_t i = 0u; i < c->len; i++)
        atoms[i] = c->items[i].atom;
    *out_atoms = atoms;
    *out_count = c->len;
    free(c->items);
    return true;
}

/* A symbolic alias class in one Space can use the existing rule cursors.
 * Reading back by occurrence position gives the composed-view order for
 * that Space, even when the cursor visits its imported prefix last. */
static bool alias_collect_indexed_head_rules(
    Space *space, SymbolId head, unsigned admitted_forms,
    Atom ***out_rules, size_t *out_count) {
    if (!alias_positions_global(space))
        return false;
    SpaceReadToken version = space_read_token(space);
    SymbolId members[ALIAS_EXPANSION_LIMIT];
    uint32_t count = space_alias_symbol_head_dependencies(
        space, head, members, ALIAS_EXPANSION_LIMIT);
    if (count == 0u)
        return false;

    AliasCandidates found = {0};
    bool complete = true;
    for (uint32_t i = 0u; complete && i < count; i++) {
        SpaceEquationCursor cursor;
        /* Any named head sees the same open-head rules. Read them once. */
        unsigned forms = i == 0u ? admitted_forms
                                 : admitted_forms | CETTA_RULE_SYNTAX_NAMED_HEAD;
        complete = space_rule_cursor_init(space, members[i], forms, &cursor);
        if (!complete)
            break;
        SpaceEquationOccurrence occurrence;
        SpaceEquationCursorStep step;
        while ((step = space_rule_cursor_read(&cursor, &occurrence)) ==
               SPACE_EQUATION_CURSOR_ITEM) {
            if (occurrence.lhs->kind != ATOM_SYMBOL &&
                !alias_candidates_push(&found, occurrence.id.logical_index,
                                       occurrence.equation))
                break;
        }
        complete = step == SPACE_EQUATION_CURSOR_END;
    }
    if (!complete || !space_read_token_is_current(version)) {
        free(found.items);
        return false;
    }
    alias_candidates_sort_unique(&found);
    return alias_candidates_finish(&found, out_rules, out_count);
}

/* Every atom of the view, as a last resort when the index declines. */
static bool alias_all_atoms(Space *s, Arena *arena, Atom ***out_atoms,
                           size_t *out_count) {
    CettaCount total = space_view_length64(s);
    if (total == 0u)
        return true;
    Atom **atoms = cetta_malloc(sizeof(*atoms) * (size_t)total);
    size_t owned = 0;
    for (CettaIndex i = 0u; i < total; i++) {
        Atom *atom = space_view_get_at64(s, i);
        if (!atom)
            continue;
        Atom *copy = atom_deep_copy(arena, atom);
        if (!copy) {
            free(atoms);
            return false;
        }
        atoms[owned++] = copy;
    }
    *out_atoms = atoms;
    *out_count = owned;
    return true;
}

static bool alias_candidate_atoms(Space *s, Arena *arena, Atom *pattern,
                                 Atom ***out_atoms, size_t *out_count) {
    if (out_atoms)
        *out_atoms = NULL;
    if (out_count)
        *out_count = 0u;
    if (!s || !arena || !pattern || !out_atoms || !out_count)
        return false;
    AliasCandidates found = {0};
    if (!space_has_active_equations(s)) {
        /* No classes: the atoms the pattern itself selects. */
        if (!alias_collect_selected(s, arena, pattern, &found)) {
            free(found.items);
            return alias_all_atoms(s, arena, out_atoms, out_count);
        }
        return alias_candidates_finish(&found, out_atoms, out_count);
    }
    const SpaceAliasTable *t;
    Atom *selector = NULL;
    uint64_t expansions = 0u;
    {
        CETTA_SCOPED_SPACE_OBSERVE(alias_obs, s);
        SPACE_MAINTAIN(maint, s);
        t = space_alias_ensure_locked(s);
        pattern = alias_current_names(arena, pattern);
        if (!t || t->active_edge_count == 0u) {
            selector = pattern;
        } else if (t->atomic_only && alias_positions_global(s) &&
                   (expansions = alias_expansion_count(s, t, pattern)) <=
                       ALIAS_EXPANSION_LIMIT) {
            selector = NULL;
        } else {
            selector = alias_map(s, t, arena, pattern, ALIAS_GENERALIZE, 0u);
        }
    }
    if (selector) {
        if (!alias_collect_selected(s, arena, selector, &found)) {
            free(found.items);
            return alias_all_atoms(s, arena, out_atoms, out_count);
        }
        return alias_candidates_finish(&found, out_atoms, out_count);
    }
    for (uint64_t e = 0u; e < expansions; e++) {
        Atom *expanded;
        {
            CETTA_SCOPED_SPACE_OBSERVE(alias_obs, s);
            SPACE_MAINTAIN(maint, s);
            const SpaceAliasTable *now = space_alias_ensure_locked(s);
            uint64_t choice = e;
            expanded = now ? alias_map(s, now, arena, pattern, ALIAS_EXPAND, choice)
                           : pattern;
        }
        if (!alias_collect_selected(s, arena, expanded, &found)) {
            free(found.items);
            return alias_all_atoms(s, arena, out_atoms, out_count);
        }
    }
    if (expansions > 1u)
        alias_candidates_sort_unique(&found);
    return alias_candidates_finish(&found, out_atoms, out_count);
}

bool space_alias_instantiate_matches(Space *s, Arena *arena, Atom *pattern,
                                    Atom *template, Atom ***out,
                                    size_t *out_count) {
    if (out)
        *out = NULL;
    if (out_count)
        *out_count = 0;
    if (!s || !arena || !pattern || !template || !out || !out_count)
        return false;
    CETTA_SCOPED_SPACE_OBSERVE(match_cut, s);
    Atom **atoms = NULL;
    size_t count = 0;
    if (!alias_candidate_atoms(s, arena, pattern, &atoms, &count))
        return false;

    /* Candidate atoms already belong to arena, including the scan fallback.
     * Compact the vector in place to hold their instantiated templates. */
    size_t found = 0;
    CETTA_FRAME_IDENTITY_SCOPE(frame_identity_scope);
    for (size_t i = 0; i < count; ++i) {
        Atom *atom = atoms[i];
        if (atom_has_vars(atom)) {
            CettaFrameIdentity fresh =
                cetta_frame_identity_scope_fresh(&frame_identity_scope);
            atom = atom_freshen_epoch(arena, atom, fresh);
            if (!atom)
                continue;
        }
        Bindings env;
        bindings_init(&env);
        if (space_alias_match_pattern(s, arena, pattern, atom, &env)) {
            Atom *instance = bindings_apply_if_vars(&env, arena, template);
            if (instance)
                atoms[found++] = instance;
        }
        bindings_free(&env);
    }
    *out = atoms;
    *out_count = found;
    return true;
}

/* ── Class Members for eq:class ─────────────────────────────────────────── */

bool space_alias_class_members(Space *s, Arena *arena, Atom *term,
                               Atom ***out_members, size_t *out_count) {
    if (out_members)
        *out_members = NULL;
    if (out_count)
        *out_count = 0u;
    if (!s || !arena || !term || !out_members || !out_count)
        return false;
    Atom **members = NULL;
    size_t count = 0u;
    if (space_may_have_equational_aliases(s)) {
        CETTA_SCOPED_SPACE_OBSERVE(alias_obs, s);
        SPACE_MAINTAIN(maint, s);
        SpaceAliasTable *t = space_alias_ensure_locked(s);
        if (t && t->active_edge_count > 0u &&
            term_touches_carrier_locked(s, t, term)) {
            Atom *norm = alias_map(s, t, arena, term, ALIAS_NORMALIZE, 0u);
            AtomId id = term_universe_lookup_atom_id(s->native.universe, norm);
            const ClassSlot *slot = class_find(t, id);
            if (slot) {
                members = cetta_malloc(sizeof(*members) * slot->count);
                for (uint32_t i = 0u; i < slot->count; i++) {
                    Atom *m = term_universe_get_atom(
                        s->native.universe, t->class_members[slot->offset + i]);
                    if (m)
                        members[count++] = m;
                }
            }
        }
    }
    if (count == 0u) {
        free(members);
        members = cetta_malloc(sizeof(*members));
        members[count++] = term;
    }
    *out_members = members;
    *out_count = count;
    return true;
}

#include "space_alias_proof.inc"
