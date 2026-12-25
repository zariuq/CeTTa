#include "space_map.h"

#include <pthread.h>
#include <stdlib.h>
#include <string.h>

/* ── shapes ──────────────────────────────────────────────────────────────── */

struct SpaceMapShape {
    uint64_t universe_id;
    const SpaceMapShape *parent; /* NULL for a one-key shape */
    uint32_t id;
    uint32_t arity;
    AtomId keys[]; /* in order: the key of the atom at place k is keys[k] */
};

/* Every shape, by its parent and its last key: open addressing, linear
 * probing, never shrunk.  The shapes are interned for the process; a map
 * space that would make more than SPACE_MAP_SHAPES_MAX of them keeps a table
 * instead, which answers alike. */
#define SPACE_MAP_SHAPES_MAX (1u << 16)

typedef struct {
    SpaceMapShape **slots;
    size_t mask;
    size_t used;
} SpaceMapShapeTable;

static SpaceMapShapeTable g_space_map_shapes;
static pthread_mutex_t g_space_map_shapes_lock = PTHREAD_MUTEX_INITIALIZER;

static uint64_t space_map_mix(uint64_t x) {
    x ^= x >> 33;
    x *= UINT64_C(0xff51afd7ed558ccd);
    x ^= x >> 33;
    x *= UINT64_C(0xc4ceb9fe1a85ec53);
    x ^= x >> 33;
    return x;
}

static uint64_t space_map_shape_hash(uint64_t universe_id,
                                     const SpaceMapShape *parent, AtomId key) {
    return space_map_mix(universe_id * UINT64_C(0x9e3779b97f4a7c15) ^
                         (uint64_t)(uintptr_t)parent ^
                         space_map_mix(key + UINT64_C(0x632be59bd9b4e019)));
}

static bool space_map_shape_is(const SpaceMapShape *s, uint64_t universe_id,
                               const SpaceMapShape *parent, AtomId key) {
    return s->universe_id == universe_id && s->parent == parent &&
           s->keys[s->arity - 1u] == key;
}

static bool space_map_shapes_grow(SpaceMapShapeTable *t) {
    size_t cap = t->slots ? (t->mask + 1u) * 2u : 1024u;
    SpaceMapShape **slots = calloc(cap, sizeof(*slots));
    if (!slots)
        return false;
    for (size_t k = 0; t->slots && k <= t->mask; k++) {
        SpaceMapShape *s = t->slots[k];
        if (!s)
            continue;
        size_t at = space_map_shape_hash(s->universe_id, s->parent,
                                         s->keys[s->arity - 1u]) & (cap - 1u);
        while (slots[at])
            at = (at + 1u) & (cap - 1u);
        slots[at] = s;
    }
    free(t->slots);
    t->slots = slots;
    t->mask = cap - 1u;
    return true;
}

/* The shape of PARENT's keys followed by KEY, made if new; NULL when the
 * shapes are at their bound or memory runs out. */
static const SpaceMapShape *space_map_shape_child(uint64_t universe_id,
                                                  const SpaceMapShape *parent,
                                                  AtomId key) {
    uint32_t arity = parent ? parent->arity + 1u : 1u;
    if (arity > SPACE_MAP_SHAPE_KEYS)
        return NULL;
    pthread_mutex_lock(&g_space_map_shapes_lock);
    SpaceMapShapeTable *t = &g_space_map_shapes;
    const SpaceMapShape *found = NULL;
    if (t->slots) {
        size_t at = space_map_shape_hash(universe_id, parent, key) & t->mask;
        for (SpaceMapShape *s; (s = t->slots[at]) != NULL; at = (at + 1u) & t->mask)
            if (space_map_shape_is(s, universe_id, parent, key)) {
                found = s;
                break;
            }
    }
    if (!found && t->used < SPACE_MAP_SHAPES_MAX &&
        ((t->slots && (t->used + 1u) * 2u <= t->mask + 1u) ||
         space_map_shapes_grow(t))) {
        SpaceMapShape *s = malloc(sizeof(*s) + (size_t)arity * sizeof(AtomId));
        if (s) {
            s->universe_id = universe_id;
            s->parent = parent;
            s->id = (uint32_t)t->used + 1u;
            s->arity = arity;
            if (parent)
                memcpy(s->keys, parent->keys, (size_t)parent->arity * sizeof(AtomId));
            s->keys[arity - 1u] = key;
            size_t at = space_map_shape_hash(universe_id, parent, key) & t->mask;
            while (t->slots[at])
                at = (at + 1u) & t->mask;
            t->slots[at] = s;
            t->used++;
            found = s;
        }
    }
    pthread_mutex_unlock(&g_space_map_shapes_lock);
    return found;
}

size_t space_map_shapes_interned(void) {
    pthread_mutex_lock(&g_space_map_shapes_lock);
    size_t used = g_space_map_shapes.used;
    pthread_mutex_unlock(&g_space_map_shapes_lock);
    return used;
}

/* ── the index ───────────────────────────────────────────────────────────── */

typedef struct {
    AtomId key; /* CETTA_ATOM_ID_NONE for an empty slot */
    AtomId atom;
    CettaIndex pos;
} SpaceMapEntry;

struct SpaceMapIndex {
    uint64_t universe_id;
    bool shaped;
    const SpaceMapShape *shape; /* shaped: NULL for no key yet */
    /* table */
    SpaceMapEntry *slots;
    size_t mask;
    CettaCount count;
    AtomId *open_keys;
    size_t open_count, open_capacity;
};

SpaceMapIndex *space_map_index_new(uint64_t universe_id) {
    SpaceMapIndex *m = calloc(1u, sizeof(*m));
    if (!m)
        return NULL;
    m->universe_id = universe_id;
    m->shaped = true;
    return m;
}

void space_map_index_free(SpaceMapIndex *m) {
    if (!m)
        return;
    free(m->open_keys);
    free(m->slots);
    free(m);
}

void space_map_index_reset(SpaceMapIndex *m) {
    m->open_count = 0u;
    free(m->slots);
    m->slots = NULL;
    m->mask = 0u;
    m->count = 0u;
    m->shaped = true;
    m->shape = NULL;
}

void space_map_index_begin_table(SpaceMapIndex *m) {
    space_map_index_reset(m);
    m->shaped = false;
}

bool space_map_index_is_shaped(const SpaceMapIndex *m) {
    return m->shaped;
}

static size_t space_map_home(const SpaceMapIndex *m, AtomId key) {
    return (size_t)space_map_mix(key) & m->mask;
}

static SpaceMapEntry *space_map_slot(const SpaceMapIndex *m, AtomId key) {
    if (!m->slots)
        return NULL;
    for (size_t at = space_map_home(m, key);; at = (at + 1u) & m->mask) {
        SpaceMapEntry *e = &m->slots[at];
        if (e->key == key)
            return e;
        if (e->key == CETTA_ATOM_ID_NONE)
            return NULL;
    }
}

bool space_map_index_find(const SpaceMapIndex *m, AtomId key, AtomId *atom,
                          CettaIndex *pos) {
    if (m->shaped) {
        for (uint32_t k = 0; m->shape && k < m->shape->arity; k++)
            if (m->shape->keys[k] == key) {
                *atom = CETTA_ATOM_ID_NONE;
                *pos = k;
                return true;
            }
        return false;
    }
    const SpaceMapEntry *e = space_map_slot(m, key);
    if (!e)
        return false;
    *atom = e->atom;
    *pos = e->pos;
    return true;
}

static bool space_map_grow(SpaceMapIndex *m) {
    size_t cap = m->slots ? (m->mask + 1u) * 2u : 8u;
    SpaceMapEntry *slots = malloc(cap * sizeof(*slots));
    if (!slots)
        return false;
    for (size_t k = 0; k < cap; k++)
        slots[k].key = CETTA_ATOM_ID_NONE;
    SpaceMapEntry *old = m->slots;
    size_t old_cap = old ? m->mask + 1u : 0u;
    m->slots = slots;
    m->mask = cap - 1u;
    for (size_t k = 0; k < old_cap; k++) {
        if (old[k].key == CETTA_ATOM_ID_NONE)
            continue;
        size_t at = space_map_home(m, old[k].key);
        while (slots[at].key != CETTA_ATOM_ID_NONE)
            at = (at + 1u) & m->mask;
        slots[at] = old[k];
    }
    free(old);
    return true;
}

const AtomId *space_map_index_open_keys(const SpaceMapIndex *m, size_t *count) {
    *count = m->open_count;
    return m->open_keys;
}

static bool space_map_record_open_key(SpaceMapIndex *m, AtomId key) {
    if (m->open_count == m->open_capacity) {
        if (m->open_capacity > SIZE_MAX / 2u / sizeof(*m->open_keys))
            return false;
        size_t capacity = m->open_capacity ? m->open_capacity * 2u : 4u;
        AtomId *keys = realloc(m->open_keys, capacity * sizeof(*keys));
        if (!keys)
            return false;
        m->open_keys = keys;
        m->open_capacity = capacity;
    }
    m->open_keys[m->open_count++] = key;
    return true;
}

bool space_map_index_append(SpaceMapIndex *m, const TermUniverse *universe,
                            AtomId key, AtomId atom, CettaIndex pos) {
    if (m->shaped) {
        AtomKind kind = tu_kind(universe, key);
        bool named = kind == ATOM_SYMBOL ||
                     (kind == ATOM_GROUNDED && tu_ground_kind(universe, key) == GV_STRING);
        uint32_t arity = m->shape ? m->shape->arity : 0u;
        const SpaceMapShape *child = named && pos == arity
            ? space_map_shape_child(m->universe_id, m->shape, key) : NULL;
        if (!child)
            return false;
        m->shape = child;
        return true;
    }
    if ((!m->slots || (m->count + 1u) * 4u > (m->mask + 1u) * 3u) &&
        !space_map_grow(m))
        return false;
    /* A variable in the value alone does not affect the key. A carrier
     * can unify by the shape it denotes, including at the atom root. */
    if ((tu_has_vars(universe, key) || tu_is_carrier(universe, key) ||
         tu_is_carrier(universe, atom)) && !space_map_record_open_key(m, key))
        return false;
    size_t at = space_map_home(m, key);
    while (m->slots[at].key != CETTA_ATOM_ID_NONE)
        at = (at + 1u) & m->mask;
    m->slots[at] = (SpaceMapEntry){key, atom, pos};
    m->count++;
    return true;
}

void space_map_index_replace(SpaceMapIndex *m, AtomId key, AtomId atom) {
    if (m->shaped)
        return;
    SpaceMapEntry *e = space_map_slot(m, key);
    if (e)
        e->atom = atom;
}

bool space_map_index_remove(SpaceMapIndex *m, AtomId key, AtomId atom) {
    if (m->shaped)
        return false;
    if (!m->slots)
        return true;
    size_t at = space_map_home(m, key);
    for (;; at = (at + 1u) & m->mask) {
        if (m->slots[at].key == CETTA_ATOM_ID_NONE)
            return true;
        if (m->slots[at].key == key)
            break;
    }
    if (m->slots[at].atom != atom)
        return true;
    for (size_t i = 0; i < m->open_count; ++i) {
        if (m->open_keys[i] == key) {
            --m->open_count;
            memmove(m->open_keys + i, m->open_keys + i + 1u,
                    (m->open_count - i) * sizeof(*m->open_keys));
            break;
        }
    }
    /* Backward-shift deletion keeps every probe sequence unbroken. */
    size_t hole = at;
    for (size_t next = (hole + 1u) & m->mask;
         m->slots[next].key != CETTA_ATOM_ID_NONE;
         next = (next + 1u) & m->mask) {
        size_t home = space_map_home(m, m->slots[next].key);
        /* An entry may fill the hole when its home is not in (hole, next]. */
        bool between = hole <= next ? (home > hole && home <= next)
                                    : (home > hole || home <= next);
        if (!between) {
            m->slots[hole] = m->slots[next];
            hole = next;
        }
    }
    m->slots[hole].key = CETTA_ATOM_ID_NONE;
    m->count--;
    return true;
}

void space_map_index_note_place(SpaceMapIndex *m, AtomId key, CettaIndex pos) {
    SpaceMapEntry *e = m->shaped ? NULL : space_map_slot(m, key);
    if (e)
        e->pos = pos;
}

void space_map_index_visit_keys(const SpaceMapIndex *m,
                                void (*visit)(void *context, AtomId key),
                                void *context) {
    if (m->shaped) {
        for (uint32_t k = 0; m->shape && k < m->shape->arity; k++)
            visit(context, m->shape->keys[k]);
        return;
    }
    for (size_t at = 0; m->slots && at <= m->mask; at++)
        if (m->slots[at].key != CETTA_ATOM_ID_NONE)
            visit(context, m->slots[at].key);
}

CettaCount space_map_index_count(const SpaceMapIndex *m) {
    if (m->shaped)
        return m->shape ? m->shape->arity : 0u;
    return m->count;
}

uint32_t space_map_index_shape_id(const SpaceMapIndex *m) {
    return m->shaped && m->shape ? m->shape->id : 0u;
}

uint32_t space_map_index_shape_arity(const SpaceMapIndex *m) {
    return m->shaped && m->shape ? m->shape->arity : 0u;
}

uint32_t space_map_shape_serial(const SpaceMapShape *shape) {
    return shape ? shape->id : 0u;
}

const SpaceMapShape *space_map_shape_parent(const SpaceMapShape *shape) {
    return shape ? shape->parent : NULL;
}

/* ── the slots ───────────────────────────────────────────────────────────── */

static inline Atom **space_map_slots_base(SpaceMapSlots *m) {
    return m->parts ? m->parts : m->inline_parts;
}

void space_map_slots_init(SpaceMapSlots *m, TermUniverse *universe,
                          uint8_t width) {
    memset(m, 0, sizeof(*m));
    m->universe = universe;
    m->shaped = true;
    m->width = width ? width : 1u;
    m->cap = SPACE_MAP_SLOTS_INLINE / m->width;
}

void space_map_slots_free(SpaceMapSlots *m) {
    free(m->parts);
    free(m->keys);
    free(m->index);
    /* As init leaves them; the inline parts are read only below the extent. */
    m->shape = NULL;
    m->shaped = true;
    m->extent = m->count = 0u;
    m->cap = SPACE_MAP_SLOTS_INLINE / m->width;
    m->parts = NULL;
    m->keys = NULL;
    m->index = NULL;
    m->index_mask = 0u;
}

static bool space_map_slots_key_named(const SpaceMapSlots *m, AtomId key) {
    AtomKind kind = tu_kind(m->universe, key);
    return kind == ATOM_SYMBOL ||
           (kind == ATOM_GROUNDED &&
            tu_ground_kind(m->universe, key) == GV_STRING);
}

static uint64_t space_map_slots_universe_id(const SpaceMapSlots *m) {
    return m->universe ? m->universe->instance_id : 0u;
}

/* KEY, which has variables, with its variables renamed by first occurrence
 * (its alpha key's form), stored or looked up. */
static AtomId space_map_alpha_key(TermUniverse *universe, Atom *key,
                                        bool store) {
    Arena scratch;
    arena_init_detached(&scratch);
    Atom *canonical = term_universe_alpha_canonicalize_atom(&scratch, key);
    AtomId id = !canonical ? CETTA_ATOM_ID_NONE
        : store ? term_universe_store_atom_id(universe, NULL, canonical)
                : term_universe_lookup_atom_id(universe, canonical);
    arena_free(&scratch);
    return id;
}

AtomId space_map_store_key(TermUniverse *universe, Atom *key) {
    if (!key)
        return CETTA_ATOM_ID_NONE;
    if (atom_has_vars(key)) {
        AtomId id = term_universe_store_alpha_key(universe, key);
        return id != CETTA_ATOM_ID_NONE ? id : space_map_alpha_key(universe, key, true);
    }
    return term_universe_store_atom_id(universe, NULL, key);
}

AtomId space_map_lookup_key(TermUniverse *universe, Atom *key) {
    if (!key)
        return CETTA_ATOM_ID_NONE;
    if (atom_has_vars(key)) {
        bool declined = false;
        AtomId id = term_universe_alpha_key_lookup(universe, key, &declined);
        return id != CETTA_ATOM_ID_NONE || !declined
            ? id : space_map_alpha_key(universe, key, false);
    }
    return term_universe_lookup_atom_id(universe, key);
}

AtomId space_map_slots_store_key(SpaceMapSlots *m, Atom *key) {
    return space_map_store_key(m->universe, key);
}

AtomId space_map_slots_lookup_key(const SpaceMapSlots *m, Atom *key) {
    return space_map_lookup_key(m->universe, key);
}

/* KEY's place in the index: the entry holding KEY's position + 1, or the
 * empty entry KEY would take. */
static size_t space_map_slots_probe(const SpaceMapSlots *m, AtomId key) {
    size_t at = (size_t)space_map_mix(key) & m->index_mask;
    for (;; at = (at + 1u) & m->index_mask) {
        uint32_t e = m->index[at];
        if (e == 0u || m->keys[e - 1u] == key)
            return at;
    }
}

bool space_map_slots_find(const SpaceMapSlots *m, AtomId key, uint32_t *pos) {
    if (key == CETTA_ATOM_ID_NONE)
        return false;
    if (m->shaped) {
        for (uint32_t k = 0; m->shape && k < m->shape->arity; k++)
            if (m->shape->keys[k] == key) {
                *pos = k;
                return true;
            }
        return false;
    }
    uint32_t e = m->index[space_map_slots_probe(m, key)];
    if (e == 0u)
        return false;
    *pos = e - 1u;
    return true;
}

AtomId space_map_slots_key_at(const SpaceMapSlots *m, uint32_t pos) {
    if (pos >= m->extent)
        return CETTA_ATOM_ID_NONE;
    return m->shaped ? m->shape->keys[pos] : m->keys[pos];
}

/* X as the slots keep it: in the universe's persistent arena. */
static Atom *space_map_slots_keep(const SpaceMapSlots *m, Atom *x) {
    Arena *keep = m->universe ? m->universe->persistent_arena : NULL;
    if (!x || !keep || x->arena_id == 0u || x->arena_id == keep->identity)
        return x;
    return atom_deep_copy_shared(keep, x);
}

void space_map_slots_set_part(SpaceMapSlots *m, uint32_t pos, uint32_t k,
                              Atom *x) {
    if (pos < m->extent && k < m->width)
        space_map_slots_base(m)[(size_t)pos * m->width + k] =
            space_map_slots_keep(m, x);
}

/* The table's index made again, at most half full with CAP keys. */
static bool space_map_slots_reindex(SpaceMapSlots *m, uint32_t cap) {
    size_t size = 8u;
    while (size < (size_t)cap * 2u)
        size *= 2u;
    uint32_t *index = calloc(size, sizeof(*index));
    if (!index)
        return false;
    free(m->index);
    m->index = index;
    m->index_mask = (uint32_t)(size - 1u);
    for (uint32_t pos = 0; pos < m->extent; pos++)
        if (m->keys[pos] != CETTA_ATOM_ID_NONE)
            m->index[space_map_slots_probe(m, m->keys[pos])] = pos + 1u;
    return true;
}

/* A table's holes closed up: the atoms keep their order. */
static bool space_map_slots_close_up(SpaceMapSlots *m) {
    Atom **parts = space_map_slots_base(m);
    uint32_t to = 0u;
    for (uint32_t pos = 0; pos < m->extent; pos++) {
        if (m->keys[pos] == CETTA_ATOM_ID_NONE)
            continue;
        if (to != pos) {
            m->keys[to] = m->keys[pos];
            memmove(parts + (size_t)to * m->width,
                    parts + (size_t)pos * m->width,
                    m->width * sizeof(Atom *));
        }
        to++;
    }
    m->extent = to;
    return space_map_slots_reindex(m, m->cap);
}

/* Room for one more position: a full table's holes closed up when it has
 * some (each such closing follows at least half as many removals as the
 * positions it frees), else the positions doubled. */
static bool space_map_slots_room(SpaceMapSlots *m) {
    if (m->extent < m->cap)
        return true;
    if (!m->shaped && m->count < m->extent && m->count * 2u <= m->extent)
        return space_map_slots_close_up(m);
    uint32_t cap = m->cap ? m->cap * 2u : 1u;
    if (cap <= m->cap)
        return false;
    Atom **parts = malloc((size_t)cap * m->width * sizeof(Atom *));
    if (!parts)
        return false;
    memcpy(parts, space_map_slots_base(m),
           (size_t)m->extent * m->width * sizeof(Atom *));
    if (!m->shaped) {
        AtomId *keys = realloc(m->keys, (size_t)cap * sizeof(AtomId));
        if (!keys) {
            free(parts);
            return false;
        }
        m->keys = keys;
    }
    free(m->parts);
    m->parts = parts;
    m->cap = cap;
    return m->shaped || space_map_slots_reindex(m, cap);
}

/* The shape's keys as a table of the slots' own. */
static bool space_map_slots_to_table(SpaceMapSlots *m) {
    if (!m->shaped)
        return true;
    AtomId *keys = malloc((size_t)(m->cap ? m->cap : 1u) * sizeof(AtomId));
    if (!keys)
        return false;
    for (uint32_t pos = 0; pos < m->extent; pos++)
        keys[pos] = m->shape->keys[pos];
    m->keys = keys;
    m->shaped = false;
    m->shape = NULL;
    if (space_map_slots_reindex(m, m->cap ? m->cap : 1u))
        return true;
    /* The shape is interned for good: the slots take it back. */
    free(m->keys);
    m->keys = NULL;
    return false;
}

static uint32_t space_map_slots_put_parts(SpaceMapSlots *m, Atom *const *parts) {
    uint32_t pos = m->extent++;
    Atom **base = space_map_slots_base(m);
    for (uint32_t k = 0; k < m->width; k++)
        base[(size_t)pos * m->width + k] = space_map_slots_keep(m, parts[k]);
    m->count++;
    return pos;
}

bool space_map_slots_append_shaped(SpaceMapSlots *m, const SpaceMapShape *child,
                                   Atom *const *parts, uint32_t *pos_out) {
    if (!m->shaped || !child || child->parent != m->shape ||
        child->universe_id != space_map_slots_universe_id(m) ||
        !space_map_slots_room(m))
        return false;
    m->shape = child;
    uint32_t pos = space_map_slots_put_parts(m, parts);
    if (pos_out)
        *pos_out = pos;
    return true;
}

bool space_map_slots_append(SpaceMapSlots *m, AtomId key, Atom *const *parts,
                            uint32_t *pos_out) {
    if (key == CETTA_ATOM_ID_NONE)
        return false;
    if (m->shaped) {
        const SpaceMapShape *child =
            space_map_slots_key_named(m, key)
                ? space_map_shape_child(space_map_slots_universe_id(m),
                                        m->shape, key)
                : NULL;
        if (child)
            return space_map_slots_append_shaped(m, child, parts, pos_out);
        if (!space_map_slots_to_table(m))
            return false;
    }
    if (!space_map_slots_room(m))
        return false;
    size_t at = space_map_slots_probe(m, key);
    m->keys[m->extent] = key;
    uint32_t pos = space_map_slots_put_parts(m, parts);
    m->index[at] = pos + 1u;
    if (pos_out)
        *pos_out = pos;
    return true;
}

bool space_map_slots_expect(SpaceMapSlots *m, uint32_t n) {
    if (m->extent != 0u || n <= SPACE_MAP_SHAPE_KEYS)
        return true;
    Atom **parts = malloc((size_t)n * m->width * sizeof(Atom *));
    AtomId *keys = malloc((size_t)n * sizeof(AtomId));
    if (!parts || !keys) {
        free(parts);
        free(keys);
        return false;
    }
    free(m->parts);
    free(m->keys);
    m->parts = parts;
    m->keys = keys;
    m->cap = n;
    m->shaped = false;
    m->shape = NULL;
    return space_map_slots_reindex(m, n);
}

bool space_map_slots_remove_at(SpaceMapSlots *m, uint32_t pos) {
    if (!space_map_slots_parts_at(m, pos))
        return false;
    if (m->shaped && !space_map_slots_to_table(m))
        return false;
    AtomId key = m->keys[pos];
    /* Backward-shift deletion keeps every probe sequence unbroken. */
    size_t hole = space_map_slots_probe(m, key);
    for (size_t next = (hole + 1u) & m->index_mask; m->index[next] != 0u;
         next = (next + 1u) & m->index_mask) {
        size_t home = (size_t)space_map_mix(m->keys[m->index[next] - 1u]) &
                      m->index_mask;
        bool between = hole <= next ? (home > hole && home <= next)
                                    : (home > hole || home <= next);
        if (!between) {
            m->index[hole] = m->index[next];
            hole = next;
        }
    }
    m->index[hole] = 0u;
    m->keys[pos] = CETTA_ATOM_ID_NONE;
    Atom **base = space_map_slots_base(m);
    for (uint32_t k = 0; k < m->width; k++)
        base[(size_t)pos * m->width + k] = NULL;
    m->count--;
    /* No hole stands last: the extent ends at the last atom. */
    while (m->extent > 0u && m->keys[m->extent - 1u] == CETTA_ATOM_ID_NONE)
        m->extent--;
    return true;
}

bool space_map_slots_last(const SpaceMapSlots *m, uint32_t *pos_out) {
    if (m->count == 0u)
        return false;
    *pos_out = m->extent - 1u;
    return true;
}

uint32_t space_map_slots_shape_id(const SpaceMapSlots *m) {
    return m->shaped && m->shape ? m->shape->id : 0u;
}
