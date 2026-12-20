#include "mutstore.h"

#include "space.h"
#include "term_universe.h"

#include <math.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ── Ref-counted persistent Atom arena ──────────────────────────────────── */

typedef struct {
    _Atomic size_t refs;
    Arena arena;
} MutStoreArena;

static MutStoreArena *mutstore_arena_new(void) {
    MutStoreArena *a = calloc(1, sizeof *a);
    if (!a) return NULL;
    atomic_init(&a->refs, 1u);
    arena_init(&a->arena);
    arena_set_runtime_kind(&a->arena, CETTA_ARENA_RUNTIME_KIND_PERSISTENT);
    arena_set_scalar_cache(&a->arena, true);
    return a;
}

static void mutstore_arena_release(void *p) {
    MutStoreArena *a = (MutStoreArena *)p;
    if (!a) return;
    if (atomic_fetch_sub_explicit(&a->refs, 1u, memory_order_acq_rel) == 1u) {
        arena_free(&a->arena);
        free(a);
    }
}

/* ── Key hashing and equality (exact CeTTa atom_eq semantics) ───────────── */

static inline uint32_t mix_u64(uint64_t x) {
    x ^= x >> 33;
    x *= UINT64_C(0xff51afd7ed558ccd);
    x ^= x >> 33;
    x *= UINT64_C(0xc4ceb9fe1a85ec53);
    x ^= x >> 33;
    return (uint32_t)x;
}

/* ── Objects ─────────────────────────────────────────────────────────────── */

typedef struct {
    Atom **items;
    size_t len;
    size_t cap;
} MutVec;

/* A keyed container: its atoms in a map's slots, or, once it is observed as
 * a space, in that map space; and the count of the writes it has seen.  A
 * container loaded from a snapshot keeps its atoms as it read them
 * (`pending`: each atom's key and parts, in order) until it is first read by
 * key or written, so a program pays only for the containers it uses. */
typedef struct {
    SpaceMapSlots slots;
    Space *space;
    uint64_t version;
    Atom **pending;
    uint32_t pending_len;
    bool watched;   /* some reader keeps what it found here while the version holds (mutstore_watch) */
} MutKeyed;

typedef struct {
    CettaMutStoreObjKind kind;
    union {
        MutVec vec;
        MutKeyed keyed;
        Atom *cell;
    } u;
} MutObj;

typedef struct {
    Atom *name;
    Atom *val;
    bool lazy;      /* written in the snapshot's lazy section (mutstore_root_set_lazy_sym) */
} MutRoot;

/* A loaded snapshot's lazy section, read when one of its roots is first wanted: the encodings of
 * the atoms only its roots hold, the snapshot's atoms and symbols they name, and its roots */
typedef struct {
    uint8_t *bytes;
    size_t len;
    Atom **pool;
    uint32_t natoms, nlazy;
    Atom **syms;
    uint32_t nsyms;
    uint32_t nroots;
    SymbolId *names;
    uint32_t *vals;     /* each root's value, an atom of the pool; UINT32_MAX when set since */
    uint8_t *taken;     /* each root taken by its reader (mutstore_root_take_lazy_sym): no root now */
} MutLazy;

/* A record field's symbol and its key's id in the heap's universe. */
#define MUTSTORE_FIELD_KEYS 256u
typedef struct {
    SymbolId sym;
    AtomId id;
} MutFieldKey;

static _Atomic uint32_t g_mutstore_gen_seq = 1u;

static uint8_t keyed_width(CettaMutStoreObjKind kind);

struct CettaMutStore {
    MutStoreArena *atoms;
    /* The universe of the keyed containers' atoms. */
    TermUniverse universe;
    uint32_t store_gen;
    MutObj *objs;
    size_t obj_cap;
    uint64_t next_id;
    uint64_t *free_ids;
    size_t free_len;
    size_t free_cap;
    MutRoot *roots;
    size_t roots_len, roots_cap;
    size_t live_objs;
    int32_t *bucket;
    size_t bucket_cap;
    MutFieldKey field_keys[MUTSTORE_FIELD_KEYS];
    /* the writes to watched containers so far: while it holds, every watched container keeps its
     * version (mutstore_watch_epoch) */
    uint64_t watch_epoch;
    /* the collector's memo (mutstore_gc_collect_ex): expressions of the heap's arena a walk found to
     * hold no reference, for the reference heads NOREF_HEADS it was made under */
    const Atom **noref;
    size_t noref_cap, noref_len;
    SymbolId *noref_heads;
    size_t n_noref_heads;
    /* the lazy section of the snapshot the heap was loaded from, not read yet (NULL: none) */
    MutLazy *lazy;
};

static void mutstore_lazy_free(CettaMutStore *st);
static bool lazy_read(CettaMutStore *st, uint32_t want, Atom **want_val);
/* whether the heap has a lazy root not read yet (one taken by its reader is no root) */
static bool lazy_any_root(const CettaMutStore *st) {
    if (!st->lazy) return false;
    for (uint32_t i = 0; i < st->lazy->nroots; i++)
        if (st->lazy->vals[i] != UINT32_MAX && !st->lazy->taken[i]) return true;
    return false;
}

/* a keyed container written: its version moves, and the store's watch epoch when it is watched */
static inline void keyed_bump(CettaMutStore *st, MutObj *o) {
    o->u.keyed.version++;
    if (o->u.keyed.watched) st->watch_epoch++;
}

static Atom *persist_atom(CettaMutStore *st, Atom *x) {
    if (!x) return NULL;
    if (x->arena_id == 0u || x->arena_id == st->atoms->arena.identity)
        return x;
    return atom_deep_copy_shared(&st->atoms->arena, x);
}

uint32_t mutstore_generation(const CettaMutStore *st) {
    return st ? st->store_gen : 0u;
}

Arena *mutstore_arena(CettaMutStore *st) {
    return st && st->atoms ? &st->atoms->arena : NULL;
}

static bool ensure_obj_slot(CettaMutStore *st, uint64_t id) {
    if (id > (uint64_t)(SIZE_MAX / sizeof(MutObj)) - 1u) return false;
    size_t need = (size_t)id + 1u;
    if (need <= st->obj_cap) return true;
    size_t cap = st->obj_cap ? st->obj_cap : 64u;
    while (cap < need) {
        if (cap > SIZE_MAX / 2u) { cap = need; break; }
        cap *= 2u;
    }
    MutObj *grown = realloc(st->objs, cap * sizeof *grown);
    if (!grown) return false;
    memset(grown + st->obj_cap, 0, (cap - st->obj_cap) * sizeof *grown);
    st->objs = grown;
    st->obj_cap = cap;
    return true;
}

static bool alloc_obj(CettaMutStore *st, CettaMutStoreObjKind kind, uint64_t *id_out, MutObj **obj_out) {
    uint64_t id;
    if (st->free_len > 0u) {
        id = st->free_ids[--st->free_len];
    } else {
        id = st->next_id;
        if (!ensure_obj_slot(st, id)) return false;
        st->next_id = id + 1u;
    }
    MutObj *o = &st->objs[id];
    if (kind == MUTSTORE_OBJ_OMAP || kind == MUTSTORE_OBJ_REC) {
        /* Every field set once: the slots' init clears their own. */
        space_map_slots_init(&o->u.keyed.slots, &st->universe, keyed_width(kind));
        o->u.keyed.space = NULL;
        o->u.keyed.version = 1u;
        o->u.keyed.pending = NULL;
        o->u.keyed.pending_len = 0u;
        o->u.keyed.watched = false;
    } else {
        memset(o, 0, sizeof *o);
    }
    o->kind = kind;
    st->live_objs++;
    *id_out = id;
    if (obj_out) *obj_out = o;
    return true;
}

static MutObj *get_obj(const CettaMutStore *st, uint64_t id, CettaMutStoreObjKind kind) {
    if (!st || id >= st->obj_cap) return NULL;
    MutObj *o = &st->objs[id];
    return o->kind == kind ? o : NULL;
}

static void obj_release(CettaMutStore *st, MutObj *o) {
    if (o->kind != MUTSTORE_OBJ_NONE)
        st->live_objs--;
    if (o->kind == MUTSTORE_OBJ_VEC) {
        free(o->u.vec.items);
    } else if (o->kind == MUTSTORE_OBJ_OMAP || o->kind == MUTSTORE_OBJ_REC) {
        if (o->u.keyed.space) {
            space_free(o->u.keyed.space);
            free(o->u.keyed.space);
        }
        space_map_slots_free(&o->u.keyed.slots);
        free(o->u.keyed.pending);
    }
    /* A free slot is read for its kind alone; alloc_obj clears the rest. */
    o->kind = MUTSTORE_OBJ_NONE;
}

CettaMutStore *mutstore_new(void) {
    CettaMutStore *st = calloc(1, sizeof *st);
    if (!st) return NULL;
    st->atoms = mutstore_arena_new();
    if (!st->atoms) { free(st); return NULL; }
    term_universe_init(&st->universe);
    /* The heap reads its containers' atoms for its whole life: nothing of
     * the universe is collected under it. */
    term_universe_set_collection_mode(&st->universe, TERM_UNIVERSE_COLLECTION_OFF);
    term_universe_set_persistent_arena(&st->universe, &st->atoms->arena);
    st->store_gen = atomic_fetch_add_explicit(&g_mutstore_gen_seq, 1u, memory_order_relaxed);
    if (st->store_gen == 0u) st->store_gen = atomic_fetch_add_explicit(&g_mutstore_gen_seq, 1u, memory_order_relaxed);
    return st;
}

void mutstore_free(CettaMutStore *st) {
    if (!st) return;
    for (size_t i = 0; i < st->obj_cap; i++)
        obj_release(st, &st->objs[i]);
    free(st->objs);
    free(st->free_ids);
    free(st->roots);
    free(st->bucket);
    free(st->noref);
    free(st->noref_heads);
    mutstore_lazy_free(st);
    term_universe_free(&st->universe);
    mutstore_arena_release(st->atoms);
    free(st);
}

uint64_t mutstore_next_id(CettaMutStore *st) {
    return st->next_id++;
}

/* ── Roots ───────────────────────────────────────────────────────────────── */

/* the lazy root NAME not read yet: its index among the lazy section's roots, else -1 */
static int lazy_root_index(const CettaMutStore *st, const Atom *name) {
    if (!st->lazy || !name || name->kind != ATOM_SYMBOL) return -1;
    for (uint32_t i = 0; i < st->lazy->nroots; i++)
        if (st->lazy->names[i] == atom_symbol_current_id(name) && st->lazy->vals[i] != UINT32_MAX && !st->lazy->taken[i]) return (int)i;
    return -1;
}

static bool root_set(CettaMutStore *st, Atom *name, Atom *val) {
    Atom *pv = persist_atom(st, val);
    Atom *pn = persist_atom(st, name);
    if (!pv || !pn) return false;
    /* a lazy root set before it is read: the value set now is its value */
    int li = lazy_root_index(st, pn);
    if (li >= 0) st->lazy->vals[li] = UINT32_MAX;
    for (size_t i = 0; i < st->roots_len; i++)
        if (atom_eq(st->roots[i].name, pn)) {
            st->roots[i].val = pv;
            st->roots[i].lazy = false;
            return true;
        }
    if (st->roots_len == st->roots_cap) {
        size_t nc = st->roots_cap ? st->roots_cap * 2u : 8u;
        MutRoot *nr = realloc(st->roots, nc * sizeof *nr);
        if (!nr) return false;
        st->roots = nr;
        st->roots_cap = nc;
    }
    st->roots[st->roots_len++] = (MutRoot){pn, pv, false};
    return true;
}

static Atom *root_get_eager(const CettaMutStore *st, SymbolId name_sym) {
    for (size_t i = 0; i < st->roots_len; i++)
        if (st->roots[i].name->kind == ATOM_SYMBOL && atom_symbol_current_id(st->roots[i].name) == name_sym)
            return st->roots[i].val;
    return NULL;
}
static bool lazy_has(const CettaMutStore *st, SymbolId name_sym) {
    if (!st->lazy) return false;
    for (uint32_t i = 0; i < st->lazy->nroots; i++)
        if (st->lazy->names[i] == name_sym && st->lazy->vals[i] != UINT32_MAX && !st->lazy->taken[i]) return true;
    return false;
}

/* a root's value; a lazy root's is read from the snapshot's lazy section now */
Atom *mutstore_root_get_sym(const CettaMutStore *st, SymbolId name_sym) {
    if (!st) return NULL;
    Atom *v = root_get_eager(st, name_sym);
    if (v || !lazy_has(st, name_sym)) return v;
    if (!lazy_read((CettaMutStore *)st, UINT32_MAX, NULL)) return NULL;
    return root_get_eager(st, name_sym);
}

/* the lazy root NAME taken by its reader, unread: no root of the heap from now on (so a collection
 * neither reads nor walks it: its reader answers for its value holding no reference), its value
 * read when the reader wants it (mutstore_lazy_take); 0 when the heap has no such root */
uint32_t mutstore_root_take_lazy_sym(CettaMutStore *st, SymbolId name_sym) {
    if (!st || !st->lazy) return 0u;
    for (uint32_t i = 0; i < st->lazy->nroots; i++)
        if (st->lazy->names[i] == name_sym && st->lazy->vals[i] != UINT32_MAX && !st->lazy->taken[i]) {
            st->lazy->taken[i] = 1u;
            return i + 1u;
        }
    return 0u;
}
Atom *mutstore_lazy_take(CettaMutStore *st, uint32_t token) {
    if (!st || !st->lazy || token == 0u || token > st->lazy->nroots) return NULL;
    Atom *v = NULL;
    return lazy_read(st, token - 1u, &v) ? v : NULL;
}

/* whether the heap has the root NAME, its value not read */
bool mutstore_root_has_sym(const CettaMutStore *st, SymbolId name_sym) {
    return st && (root_get_eager(st, name_sym) || lazy_has(st, name_sym));
}

/* the root NAME given VAL, written in a snapshot's lazy section: a heap loaded from it reads the
 * value when it is first wanted (mutstore_root_get_sym, a collection, a snapshot written), so a
 * run that never wants it never builds its atoms */
bool mutstore_root_set_lazy_sym(CettaMutStore *st, SymbolId name_sym, Atom *val) {
    if (!mutstore_root_set_sym(st, name_sym, val)) return false;
    for (size_t i = 0; i < st->roots_len; i++)
        if (st->roots[i].name->kind == ATOM_SYMBOL && atom_symbol_current_id(st->roots[i].name) == name_sym)
            st->roots[i].lazy = true;
    return true;
}

bool mutstore_root_set_sym(CettaMutStore *st, SymbolId name_sym, Atom *val) {
    if (!st || !val) return false;
    Atom *k = atom_symbol_id(&st->atoms->arena, name_sym);
    return k && root_set(st, k, val);
}

/* ── Keyed containers: map spaces kept by key ─────────────────────────────
 *
 * A dict's entry is the atom (KEY ORIGINAL VALUE), a record's field the atom
 * (FIELD VALUE), of a map of policy replace: one atom for each key, in the
 * order the keys came, a held key's atom replaced in its place.  The heap
 * reads and writes a container by key, so it keeps the atoms in the map's
 * slots (space_map.h), the parts after the key at the key's position.  A
 * container observed as a space (mutstore_container_space) is a map space
 * from then on, whose atoms the heap reads and writes through the space. */

/* The parts of an atom after its key: a dict's (ORIGINAL VALUE), a record's
 * (VALUE). */
static uint8_t keyed_width(CettaMutStoreObjKind kind) {
    return kind == MUTSTORE_OBJ_OMAP ? 2u : 1u;
}

static TermUniverse *store_universe(const CettaMutStore *st) {
    return (TermUniverse *)&st->universe;
}

/* The pending atoms of a loaded container into its slots, in order. */
static bool keyed_materialize(CettaMutStore *st, MutObj *o) {
    Atom **pending = o->u.keyed.pending;
    uint32_t n = o->u.keyed.pending_len;
    o->u.keyed.pending = NULL;
    o->u.keyed.pending_len = 0u;
    SpaceMapSlots *m = &o->u.keyed.slots;
    size_t stride = (size_t)m->width + 1u;
    bool ok = space_map_slots_expect(m, n);
    for (uint32_t j = 0; ok && j < n; j++) {
        Atom *const *elems = pending + (size_t)j * stride;
        AtomId key = space_map_slots_store_key(m, elems[0]);
        ok = space_map_slots_append(m, key, elems + 1, NULL);
    }
    free(pending);
    (void)st;
    return ok;
}

static inline bool keyed_ready(const CettaMutStore *st, const MutObj *o) {
    return !o->u.keyed.pending || keyed_materialize((CettaMutStore *)st, (MutObj *)o);
}

/* ── the observed form: a map space ── */

static AtomId keyed_space_atom(const CettaMutStore *st, const MutObj *o, Atom *key,
                              AtomId *key_id_out) {
    AtomId key_id = key ? term_universe_lookup_atom_id(store_universe(st), key)
                        : CETTA_ATOM_ID_NONE;
    if (key_id_out) *key_id_out = key_id;
    return key_id == CETTA_ATOM_ID_NONE ? CETTA_ATOM_ID_NONE
                                        : space_map_atom_of_key(o->u.keyed.space, key_id);
}

/* Element k of the atom ATOM: the universe's atom of that child. */
static Atom *keyed_space_part(const CettaMutStore *st, AtomId atom, CettaExprIndex k) {
    TermUniverse *u = store_universe(st);
    AtomId child = atom == CETTA_ATOM_ID_NONE ? CETTA_ATOM_ID_NONE : tu_child(u, atom, k);
    return child == CETTA_ATOM_ID_NONE ? NULL : term_universe_get_atom(u, child);
}

/* The atom of the elements IDS, n of them: the space replaces a held key's
 * atom in its place. */
static bool keyed_space_put_ids(CettaMutStore *st, MutObj *o, const AtomId *ids, CettaExprLen n) {
    for (CettaExprLen k = 0; k < n; k++)
        if (ids[k] == CETTA_ATOM_ID_NONE) return false;
    AtomId id = tu_expr_from_ids(&st->universe, ids, n);
    if (id == CETTA_ATOM_ID_NONE) return false;
    space_add_atom_id(o->u.keyed.space, id);
    return true;
}

/* ── both forms ── */

/* Part k (after the key) of the atom of KEY, NULL when no atom has KEY. */
static Atom *keyed_get(const CettaMutStore *st, const MutObj *o, Atom *key, uint32_t k) {
    if (!keyed_ready(st, o) || !key) return NULL;
    if (o->u.keyed.space)
        return keyed_space_part(st, keyed_space_atom(st, o, key, NULL), k + 1u);
    const SpaceMapSlots *m = &o->u.keyed.slots;
    uint32_t pos = 0u;
    if (!space_map_slots_find(m, space_map_slots_lookup_key(m, key), &pos)) return NULL;
    return space_map_slots_parts_at(m, pos)[k];
}

/* As keyed_get, by the key's id. */
static Atom *keyed_get_id(const CettaMutStore *st, const MutObj *o, AtomId key, uint32_t k) {
    if (!keyed_ready(st, o)) return NULL;
    if (o->u.keyed.space)
        return keyed_space_part(st, space_map_atom_of_key(o->u.keyed.space, key), k + 1u);
    const SpaceMapSlots *m = &o->u.keyed.slots;
    uint32_t pos = 0u;
    if (!space_map_slots_find(m, key, &pos)) return NULL;
    return space_map_slots_parts_at(m, pos)[k];
}

/* The atom (KEY PARTS...) put by key: a held key's atom keeps its place and,
 * when `keep_first` (a dict's original key), its first part. */
static bool keyed_put(CettaMutStore *st, MutObj *o, Atom *key, AtomId key_id,
                      Atom *const *parts, bool keep_first) {
    if (!keyed_ready(st, o)) return false;
    keyed_bump(st, o);
    SpaceMapSlots *m = &o->u.keyed.slots;
    if (o->u.keyed.space) {
        AtomId held = key_id != CETTA_ATOM_ID_NONE
            ? space_map_atom_of_key(o->u.keyed.space, key_id)
            : keyed_space_atom(st, o, key, &key_id);
        AtomId ids[3];
        ids[0] = key_id != CETTA_ATOM_ID_NONE ? key_id : space_map_slots_store_key(m, key);
        for (uint32_t k = 0; k < m->width; k++)
            ids[k + 1u] = keep_first && k == 0u && held != CETTA_ATOM_ID_NONE
                ? tu_child(&st->universe, held, 1u)
                : term_universe_store_atom_id(&st->universe, NULL, parts[k]);
        return keyed_space_put_ids(st, o, ids, (CettaExprLen)m->width + 1u);
    }
    if (key_id == CETTA_ATOM_ID_NONE)
        key_id = space_map_slots_lookup_key(m, key);
    uint32_t pos = 0u;
    if (space_map_slots_find(m, key_id, &pos)) {
        for (uint32_t k = keep_first ? 1u : 0u; k < m->width; k++)
            space_map_slots_set_part(m, pos, k, parts[k]);
        return true;
    }
    if (key_id == CETTA_ATOM_ID_NONE)
        key_id = space_map_slots_store_key(m, key);
    return space_map_slots_append(m, key_id, parts, NULL);
}

static bool keyed_remove(CettaMutStore *st, MutObj *o, Atom *key, AtomId key_id,
                         bool *removed_out) {
    if (removed_out) *removed_out = false;
    if (!keyed_ready(st, o)) return false;
    bool removed = false;
    if (o->u.keyed.space) {
        AtomId held = key_id != CETTA_ATOM_ID_NONE
            ? space_map_atom_of_key(o->u.keyed.space, key_id)
            : keyed_space_atom(st, o, key, NULL);
        removed = held != CETTA_ATOM_ID_NONE && space_remove_atom_id(o->u.keyed.space, held);
    } else {
        SpaceMapSlots *m = &o->u.keyed.slots;
        uint32_t pos = 0u;
        if (key_id == CETTA_ATOM_ID_NONE)
            key_id = space_map_slots_lookup_key(m, key);
        removed = space_map_slots_find(m, key_id, &pos) && space_map_slots_remove_at(m, pos);
    }
    if (removed) keyed_bump(st, o);
    if (removed_out) *removed_out = removed;
    return true;
}

/* The atoms, and the positions they stand in (holes included). */
static CettaCount keyed_len(const MutObj *o) {
    if (o->u.keyed.pending) return o->u.keyed.pending_len;
    if (o->u.keyed.space) return space_length64(o->u.keyed.space);
    return o->u.keyed.slots.count;
}

static CettaCount keyed_extent(const MutObj *o) {
    if (o->u.keyed.pending) return o->u.keyed.pending_len;
    if (o->u.keyed.space) return space_length64(o->u.keyed.space);
    return o->u.keyed.slots.extent;
}

/* The atom at position idx: its key (when asked) and parts; false for a
 * hole.  A pending atom is read as it stands. */
static bool keyed_at(const CettaMutStore *st, const MutObj *o, size_t idx,
                     Atom **key_out, Atom *const **parts_out) {
    Atom *term = NULL;
    if (o->u.keyed.pending) {
        if (idx >= o->u.keyed.pending_len) return false;
        Atom *const *at = o->u.keyed.pending + idx * ((size_t)keyed_width(o->kind) + 1u);
        if (key_out) *key_out = at[0];
        *parts_out = at + 1;
        return true;
    } else if (o->u.keyed.space) {
        AtomId id = idx < keyed_len(o)
            ? space_get_atom_id_at64(o->u.keyed.space, (CettaIndex)idx) : CETTA_ATOM_ID_NONE;
        term = id == CETTA_ATOM_ID_NONE ? NULL : term_universe_get_atom(store_universe(st), id);
    } else {
        const SpaceMapSlots *m = &o->u.keyed.slots;
        Atom *const *parts = idx < m->extent ? space_map_slots_parts_at(m, (uint32_t)idx) : NULL;
        if (!parts) return false;
        if (key_out)
            *key_out = term_universe_get_atom(store_universe(st),
                                              space_map_slots_key_at(m, (uint32_t)idx));
        *parts_out = parts;
        return !key_out || *key_out;
    }
    uint32_t width = keyed_width(o->kind);
    if (!term || term->kind != ATOM_EXPR || term->expr.len != width + 1u) return false;
    if (key_out) *key_out = term->expr.elems[0];
    *parts_out = term->expr.elems + 1;
    return true;
}

struct Space *mutstore_container_space(CettaMutStore *st, uint64_t id) {
    if (!st || id >= st->obj_cap) return NULL;
    MutObj *o = &st->objs[id];
    if (o->kind != MUTSTORE_OBJ_OMAP && o->kind != MUTSTORE_OBJ_REC) return NULL;
    if (o->u.keyed.space || !keyed_ready(st, o)) return o->u.keyed.space;
    /* Observed: the atoms made from the slots, a map space from now on. */
    Space *s = calloc(1, sizeof *s);
    if (!s) return NULL;
    if (!space_map_init_from_slots(s, &o->u.keyed.slots, SPACE_MAP_REPLACE, true)) {
        space_free(s);
        free(s);
        return NULL;
    }
    o->u.keyed.space = s;
    return s;
}

/* A record field's key: the symbol's id, through a small direct-mapped
 * table of the fields met. */
static AtomId field_key_id(const CettaMutStore *st, SymbolId field_sym) {
    CettaMutStore *w = (CettaMutStore *)st;
    MutFieldKey *e = &w->field_keys[field_sym & (MUTSTORE_FIELD_KEYS - 1u)];
    if (e->id == CETTA_ATOM_ID_NONE || e->sym != field_sym) {
        e->sym = field_sym;
        e->id = tu_intern_symbol(&w->universe, field_sym);
    }
    return e->id;
}

bool mutstore_omap_new(CettaMutStore *st, uint64_t *id_out) {
    return alloc_obj(st, MUTSTORE_OBJ_OMAP, id_out, NULL);
}

bool mutstore_omap_len(const CettaMutStore *st, uint64_t id, size_t *len_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    if (!o) return false;
    *len_out = (size_t)keyed_len(o);
    return true;
}

bool mutstore_omap_raw(const CettaMutStore *st, uint64_t id, size_t *cap_len_out, size_t *live_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    if (!o) return false;
    if (cap_len_out) *cap_len_out = (size_t)keyed_extent(o);
    if (live_out) *live_out = (size_t)keyed_len(o);
    return true;
}

bool mutstore_omap_entry_at(const CettaMutStore *st, uint64_t id, size_t idx,
                            Atom **key_out, Atom **orig_out, Atom **val_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    Atom *const *parts = NULL;
    if (!o || !keyed_at(st, o, idx, key_out, &parts)) return false;
    if (orig_out) *orig_out = parts[0];
    if (val_out) *val_out = parts[1];
    return true;
}

bool mutstore_omap_get(const CettaMutStore *st, uint64_t id, Atom *key, Atom **val_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    Atom *v = o ? keyed_get(st, o, key, 1u) : NULL;
    if (!v) return false;
    *val_out = v;
    return true;
}

bool mutstore_omap_get_orig(const CettaMutStore *st, uint64_t id, Atom *key, Atom **orig_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    Atom *v = o ? keyed_get(st, o, key, 0u) : NULL;
    if (!v) return false;
    *orig_out = v;
    return true;
}

bool mutstore_omap_put(CettaMutStore *st, uint64_t id, Atom *key, Atom *orig, Atom *val) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    if (!o || !key || !orig || !val) return false;
    /* A held key keeps the original key it was first given. */
    Atom *parts[2] = {orig, val};
    return keyed_put(st, o, key, CETTA_ATOM_ID_NONE, parts, true);
}

bool mutstore_omap_del(CettaMutStore *st, uint64_t id, Atom *key, bool *removed_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    if (!o) {
        if (removed_out) *removed_out = false;
        return false;
    }
    return keyed_remove(st, o, key, CETTA_ATOM_ID_NONE, removed_out);
}

bool mutstore_omap_pop_last(CettaMutStore *st, uint64_t id, Atom **orig_out, Atom **val_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    if (!o || !keyed_ready(st, o) || keyed_len(o) == 0u) return false;
    if (o->u.keyed.space) {
        Space *s = o->u.keyed.space;
        AtomId last_id = space_get_atom_id_at64(s, space_length64(s) - 1u);
        Atom *last = term_universe_get_atom(&st->universe, last_id);
        if (!last || last->kind != ATOM_EXPR || last->expr.len != 3u) return false;
        if (orig_out) *orig_out = last->expr.elems[1];
        if (val_out) *val_out = last->expr.elems[2];
        if (!space_remove_atom_id(s, last_id)) return false;
    } else {
        SpaceMapSlots *m = &o->u.keyed.slots;
        uint32_t pos = 0u;
        if (!space_map_slots_last(m, &pos)) return false;
        Atom *const *parts = space_map_slots_parts_at(m, pos);
        if (orig_out) *orig_out = parts[0];
        if (val_out) *val_out = parts[1];
        if (!space_map_slots_remove_at(m, pos)) return false;
    }
    keyed_bump(st, o);
    return true;
}

bool mutstore_omap_clear(CettaMutStore *st, uint64_t id) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    if (!o) return false;
    free(o->u.keyed.pending);
    o->u.keyed.pending = NULL;
    o->u.keyed.pending_len = 0u;
    if (o->u.keyed.space) {
        /* An observed container stays the space its readers hold. */
        Space *s = o->u.keyed.space;
        for (CettaCount n = space_length64(s); n > 0u; n--)
            if (!space_remove_atom_id(s, space_get_atom_id_at64(s, n - 1u))) return false;
    } else {
        space_map_slots_free(&o->u.keyed.slots);
    }
    keyed_bump(st, o);
    return true;
}

uint64_t mutstore_omap_version(const CettaMutStore *st, uint64_t id) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    return o ? o->u.keyed.version : 0u;
}

uint64_t mutstore_keyed_version(const CettaMutStore *st, uint64_t id) {
    if (!st || id >= st->obj_cap) return 0u;
    const MutObj *o = &st->objs[id];
    return (o->kind == MUTSTORE_OBJ_OMAP || o->kind == MUTSTORE_OBJ_REC) ? o->u.keyed.version : 0u;
}

bool mutstore_omap_get_cached(CettaMutStore *st, uint64_t id, Atom *str_key,
                              MutReadCache *cache, Atom **val_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    if (!o || !keyed_ready(st, o)) return false;
    if (o->u.keyed.space) {
        Atom *v = keyed_get(st, o, str_key, 1u);
        if (!v) return false;
        *val_out = v;
        return true;
    }
    const SpaceMapSlots *m = &o->u.keyed.slots;
    /* A shape decides every key's position, and which keys it has. */
    uint32_t shape = space_map_slots_shape_id(m);
    if (cache && shape != 0u && cache->store_gen == st->store_gen && cache->shape == shape) {
        if (cache->slot < 0) return false;
        *val_out = space_map_slots_parts_at(m, (uint32_t)cache->slot)[1];
        return true;
    }
    uint32_t pos = 0u;
    bool found = space_map_slots_find(m, space_map_slots_lookup_key(m, str_key), &pos);
    if (cache && shape != 0u) {
        cache->store_gen = st->store_gen;
        cache->shape = shape;
        cache->slot = found ? (int32_t)pos : -1;
    }
    if (!found) return false;
    *val_out = space_map_slots_parts_at(m, pos)[1];
    return true;
}

bool mutstore_omap_put_cached(CettaMutStore *st, uint64_t id, Atom *str_key, Atom *val,
                              MutAddCache *cache) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    if (!o || !str_key || !val || !keyed_ready(st, o)) return false;
    SpaceMapSlots *m = &o->u.keyed.slots;
    bool shaped = !o->u.keyed.space && m->shaped;
    if (cache && shaped && cache->store_gen == st->store_gen && cache->from == m->shape) {
        keyed_bump(st, o);
        if (!cache->to) {
            space_map_slots_set_part(m, (uint32_t)cache->slot, 1u, val);
            return true;
        }
        Atom *parts[2] = {cache->orig, val};
        if (space_map_slots_append_shaped(m, cache->to, parts, NULL)) return true;
        o->u.keyed.version--;
    }
    const SpaceMapShape *from = shaped ? m->shape : NULL;
    Atom *orig = persist_atom(st, str_key);
    Atom *parts[2] = {orig, val};
    if (!orig || !keyed_put(st, o, str_key, CETTA_ATOM_ID_NONE, parts, true)) return false;
    /* The step this write took from its shape, for the site's next write. */
    if (cache) {
        cache->store_gen = 0u;
        if (shaped && m->shaped && !o->u.keyed.space) {
            if (m->shape == from) {
                uint32_t pos = 0u;
                if (space_map_slots_find(m, space_map_slots_lookup_key(m, str_key), &pos)) {
                    cache->store_gen = st->store_gen;
                    cache->from = from;
                    cache->to = NULL;
                    cache->slot = (int32_t)pos;
                }
            } else if (space_map_shape_parent(m->shape) == from) {
                cache->store_gen = st->store_gen;
                cache->from = from;
                cache->to = m->shape;
                cache->slot = (int32_t)(m->extent - 1u);
                cache->orig = orig;
            }
        }
    }
    return true;
}

bool mutstore_omap_get_i64(const CettaMutStore *st, uint64_t id, int64_t key, Atom **val_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    AtomId key_id = o ? tu_lookup_int(&st->universe, key) : CETTA_ATOM_ID_NONE;
    Atom *v = key_id != CETTA_ATOM_ID_NONE ? keyed_get_id(st, o, key_id, 1u) : NULL;
    if (!v) return false;
    *val_out = v;
    return true;
}

bool mutstore_omap_put_i64(CettaMutStore *st, uint64_t id, int64_t key, Atom *val) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    if (!o || !val || !keyed_ready(st, o)) return false;
    AtomId key_id = tu_intern_int(&st->universe, key);
    if (key_id == CETTA_ATOM_ID_NONE) return false;
    SpaceMapSlots *m = &o->u.keyed.slots;
    uint32_t pos = 0u;
    if (!o->u.keyed.space && space_map_slots_find(m, key_id, &pos)) {
        space_map_slots_set_part(m, pos, 1u, val);
        keyed_bump(st, o);
        return true;
    }
    /* A new key's original is the integer itself. */
    Atom *k = atom_int(&st->atoms->arena, key);
    Atom *parts[2] = {k, val};
    return k && keyed_put(st, o, k, key_id, parts, true);
}

bool mutstore_omap_bucket_raw(const CettaMutStore *st, uint64_t id, SymbolId head_sym, Atom *arg1,
                              const int32_t **indices_out, size_t *len_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_OMAP);
    if (!o) return false;
    CettaMutStore *w = (CettaMutStore *)st;
    TermUniverse *u = store_universe(st);
    size_t n = 0u, len = (size_t)keyed_extent(o);
    bool slots = !o->u.keyed.pending && !o->u.keyed.space;
    for (size_t i = 0; i < len; i++) {
        Atom *k = NULL;
        Atom *const *parts = NULL;
        if (slots) {
            /* Only an expression key of that head is read as an atom. */
            AtomId kid = space_map_slots_key_at(&o->u.keyed.slots, (uint32_t)i);
            if (kid == CETTA_ATOM_ID_NONE || tu_kind(u, kid) != ATOM_EXPR ||
                tu_head_sym(u, kid) != head_sym)
                continue;
            k = term_universe_get_atom(u, kid);
        } else if (!keyed_at(st, o, i, &k, &parts)) {
            continue;
        }
        if (!k || k->kind != ATOM_EXPR || k->expr.len < 2u ||
            k->expr.elems[0]->kind != ATOM_SYMBOL || atom_symbol_current_id(k->expr.elems[0]) != head_sym ||
            !atom_eq(k->expr.elems[1], arg1))
            continue;
        if (n == w->bucket_cap) {
            size_t nc = w->bucket_cap ? w->bucket_cap * 2u : 16u;
            int32_t *nb = realloc(w->bucket, nc * sizeof *nb);
            if (!nb) return false;
            w->bucket = nb;
            w->bucket_cap = nc;
        }
        w->bucket[n++] = (int32_t)i;
    }
    if (indices_out) *indices_out = n ? w->bucket : NULL;
    if (len_out) *len_out = n;
    return true;
}

bool mutstore_rec_new(CettaMutStore *st, uint64_t *id_out) {
    return alloc_obj(st, MUTSTORE_OBJ_REC, id_out, NULL);
}

bool mutstore_rec_get_sym(const CettaMutStore *st, uint64_t id, SymbolId field_sym, Atom **val_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_REC);
    Atom *v = o ? keyed_get_id(st, o, field_key_id(st, field_sym), 0u) : NULL;
    if (!v) return false;
    *val_out = v;
    return true;
}

bool mutstore_rec_set_sym(CettaMutStore *st, uint64_t id, SymbolId field_sym, Atom *val) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_REC);
    if (!o || !val) return false;
    AtomId key_id = field_key_id(st, field_sym);
    Atom *parts[1] = {val};
    return keyed_put(st, o, NULL, key_id, parts, false);
}

bool mutstore_rec_del_sym(CettaMutStore *st, uint64_t id, SymbolId field_sym, bool *removed_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_REC);
    if (!o) {
        if (removed_out) *removed_out = false;
        return true;
    }
    return keyed_remove(st, o, NULL, field_key_id(st, field_sym), removed_out);
}

/* A record's field read by a site's cache over the record's shape (records made alike share it). */
bool mutstore_rec_get_sym_cached(CettaMutStore *st, uint64_t id, SymbolId field_sym,
                                 MutReadCache *cache, Atom **val_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_REC);
    if (!o || !keyed_ready(st, o)) return false;
    if (o->u.keyed.space) {
        Atom *v = keyed_get_id(st, o, field_key_id(st, field_sym), 0u);
        if (!v) return false;
        *val_out = v;
        return true;
    }
    const SpaceMapSlots *m = &o->u.keyed.slots;
    uint32_t shape = space_map_slots_shape_id(m);
    if (cache && shape != 0u && cache->store_gen == st->store_gen && cache->shape == shape) {
        if (cache->slot < 0) return false;
        *val_out = space_map_slots_parts_at(m, (uint32_t)cache->slot)[0];
        return true;
    }
    uint32_t pos = 0u;
    bool found = space_map_slots_find(m, field_key_id(st, field_sym), &pos);
    if (cache && shape != 0u) {
        cache->store_gen = st->store_gen;
        cache->shape = shape;
        cache->slot = found ? (int32_t)pos : -1;
    }
    if (!found) return false;
    *val_out = space_map_slots_parts_at(m, pos)[0];
    return true;
}

/* A record's field written by a site's cache: the step its last write took from the shape it saw. */
bool mutstore_rec_set_sym_cached(CettaMutStore *st, uint64_t id, SymbolId field_sym, Atom *val,
                                 MutAddCache *cache) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_REC);
    if (!o || !val || !keyed_ready(st, o)) return false;
    SpaceMapSlots *m = &o->u.keyed.slots;
    bool shaped = !o->u.keyed.space && m->shaped;
    if (cache && shaped && cache->store_gen == st->store_gen && cache->from == m->shape) {
        keyed_bump(st, o);
        if (!cache->to) {
            space_map_slots_set_part(m, (uint32_t)cache->slot, 0u, val);
            return true;
        }
        Atom *parts[1] = {val};
        if (space_map_slots_append_shaped(m, cache->to, parts, NULL)) return true;
        o->u.keyed.version--;
    }
    const SpaceMapShape *from = shaped ? m->shape : NULL;
    AtomId key_id = field_key_id(st, field_sym);
    Atom *parts[1] = {val};
    if (!keyed_put(st, o, NULL, key_id, parts, false)) return false;
    if (cache) {
        cache->store_gen = 0u;
        if (shaped && m->shaped && !o->u.keyed.space) {
            if (m->shape == from) {
                uint32_t pos = 0u;
                if (space_map_slots_find(m, key_id, &pos)) {
                    cache->store_gen = st->store_gen;
                    cache->from = from;
                    cache->to = NULL;
                    cache->slot = (int32_t)pos;
                }
            } else if (space_map_shape_parent(m->shape) == from) {
                cache->store_gen = st->store_gen;
                cache->from = from;
                cache->to = m->shape;
                cache->slot = (int32_t)(m->extent - 1u);
                cache->orig = NULL;
            }
        }
    }
    return true;
}

/* Watched containers: a reader that keeps what it found in a container while the container keeps
 * its version watches it; every write to a watched container moves the store's watch epoch, so a
 * reader that saw the epoch knows every container it watches is as it saw it while the epoch
 * holds. */
void mutstore_watch(CettaMutStore *st, uint64_t id) {
    if (!st || id >= st->obj_cap) return;
    MutObj *o = &st->objs[id];
    if (o->kind == MUTSTORE_OBJ_OMAP || o->kind == MUTSTORE_OBJ_REC) o->u.keyed.watched = true;
}

uint64_t mutstore_watch_epoch(const CettaMutStore *st) { return st ? st->watch_epoch : 0u; }

/* ── Vectors ─────────────────────────────────────────────────────────────── */

bool mutstore_vec_new(CettaMutStore *st, uint64_t *id_out) {
    return alloc_obj(st, MUTSTORE_OBJ_VEC, id_out, NULL);
}

bool mutstore_vec_from_items(CettaMutStore *st, Atom *const *items, size_t len, uint64_t *id_out) {
    MutObj *o = NULL;
    if (!alloc_obj(st, MUTSTORE_OBJ_VEC, id_out, &o)) return false;
    if (len == 0u) return true;
    o->u.vec.items = malloc(len * sizeof(Atom *));
    if (!o->u.vec.items) return false;
    o->u.vec.cap = len;
    o->u.vec.len = len;
    for (size_t i = 0; i < len; i++) {
        o->u.vec.items[i] = persist_atom(st, items[i]);
        if (!o->u.vec.items[i]) return false;
    }
    return true;
}

bool mutstore_vec_filled(CettaMutStore *st, size_t len, Atom *fill, uint64_t *id_out) {
    Atom *pf = persist_atom(st, fill);
    if (!pf) return false;
    MutObj *o = NULL;
    if (!alloc_obj(st, MUTSTORE_OBJ_VEC, id_out, &o)) return false;
    if (len == 0u) return true;
    o->u.vec.items = malloc(len * sizeof(Atom *));
    if (!o->u.vec.items) return false;
    o->u.vec.cap = len;
    o->u.vec.len = len;
    for (size_t i = 0; i < len; i++) o->u.vec.items[i] = pf;
    return true;
}

bool mutstore_vec_raw(const CettaMutStore *st, uint64_t id, Atom *const **items_out, size_t *len_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_VEC);
    if (!o) return false;
    if (items_out) *items_out = o->u.vec.items;
    if (len_out) *len_out = o->u.vec.len;
    return true;
}

bool mutstore_vec_len(const CettaMutStore *st, uint64_t id, size_t *len_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_VEC);
    if (!o) return false;
    *len_out = o->u.vec.len;
    return true;
}

bool mutstore_vec_get(const CettaMutStore *st, uint64_t id, size_t idx, Atom **val_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_VEC);
    if (!o || idx >= o->u.vec.len) return false;
    *val_out = o->u.vec.items[idx];
    return true;
}

bool mutstore_vec_set(CettaMutStore *st, uint64_t id, size_t idx, Atom *val) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_VEC);
    if (!o || idx >= o->u.vec.len) return false;
    Atom *pv = persist_atom(st, val);
    if (!pv) return false;
    o->u.vec.items[idx] = pv;
    return true;
}

bool mutstore_vec_push(CettaMutStore *st, uint64_t id, Atom *val, size_t *new_len_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_VEC);
    if (!o) return false;
    Atom *pv = persist_atom(st, val);
    if (!pv) return false;
    MutVec *v = &o->u.vec;
    if (v->len == v->cap) {
        size_t nc = v->cap ? v->cap * 2u : 8u;
        Atom **ni = realloc(v->items, nc * sizeof(Atom *));
        if (!ni) return false;
        v->items = ni;
        v->cap = nc;
    }
    v->items[v->len++] = pv;
    if (new_len_out) *new_len_out = v->len;
    return true;
}

bool mutstore_vec_pop(CettaMutStore *st, uint64_t id, Atom **val_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_VEC);
    if (!o || o->u.vec.len == 0u) return false;
    *val_out = o->u.vec.items[--o->u.vec.len];
    return true;
}

bool mutstore_vec_reset(CettaMutStore *st, uint64_t id, Atom *const *items, size_t len) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_VEC);
    if (!o) return false;
    MutVec *v = &o->u.vec;
    if (len > v->cap) {
        Atom **ni = realloc(v->items, len * sizeof(Atom *));
        if (!ni) return false;
        v->items = ni;
        v->cap = len;
    }
    for (size_t i = 0; i < len; i++) {
        v->items[i] = persist_atom(st, items[i]);
        if (!v->items[i]) return false;
    }
    v->len = len;
    return true;
}

/* ── Cells ─────────────────────────────────────────────────────────────── */

bool mutstore_cell_new(CettaMutStore *st, Atom *initial, uint64_t *id_out) {
    Atom *pi = persist_atom(st, initial);
    if (!pi) return false;
    MutObj *o = NULL;
    if (!alloc_obj(st, MUTSTORE_OBJ_CELL, id_out, &o)) return false;
    o->u.cell = pi;
    return true;
}

bool mutstore_cell_get(const CettaMutStore *st, uint64_t id, Atom **val_out) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_CELL);
    if (!o) return false;
    *val_out = o->u.cell;
    return true;
}

bool mutstore_cell_set(CettaMutStore *st, uint64_t id, Atom *val) {
    MutObj *o = get_obj(st, id, MUTSTORE_OBJ_CELL);
    if (!o) return false;
    Atom *pv = persist_atom(st, val);
    if (!pv) return false;
    o->u.cell = pv;
    return true;
}

/* ── Mark and sweep over the objects ─────────────────────────────────────── */

typedef struct {
    uint8_t *marked;
    size_t obj_cap;
    uint64_t *id_work;
    size_t id_len, id_cap;
    Atom **atom_work;
    size_t atom_len, atom_cap;
    Atom **inner;                   /* the walk of one atom's subterms */
    size_t inner_cap;
    const SymbolId *ref_heads;
    size_t n_ref_heads;
    CettaMutStore *st;              /* its memo, NULL when the walk keeps none */
    uint32_t arena_id;
} MutGcCtx;

/* The collector's memo.  A reference is a value (HEAD ID ...) whose HEAD is a reference head; an
 * atom none of whose subterms is one holds no reference, and an atom never changes, so a walk that
 * found none in an atom the heap's arena owns (which keeps it while the heap lives) remembers it,
 * and later walks skip it at once: a function's code, held by every function object made of it,
 * is walked once, not at each collection by each of them.  The memo holds for one set of reference
 * heads; a collection under another set starts it again. */
static inline size_t noref_slot(const Atom *a, size_t cap) {
    uint64_t h = (uint64_t)(uintptr_t)a * UINT64_C(0x9e3779b97f4a7c15);
    return (size_t)(h ^ (h >> 29)) & (cap - 1u);
}
static bool noref_has(const CettaMutStore *st, const Atom *a) {
    if (!st->noref_cap) return false;
    for (size_t i = noref_slot(a, st->noref_cap);; i = (i + 1u) & (st->noref_cap - 1u)) {
        if (!st->noref[i]) return false;
        if (st->noref[i] == a) return true;
    }
}
static void noref_add(CettaMutStore *st, const Atom *a) {
    if (2u * (st->noref_len + 1u) > st->noref_cap) {
        size_t cap = st->noref_cap ? 2u * st->noref_cap : 1024u;
        const Atom **t = calloc(cap, sizeof *t);
        if (!t) return;
        for (size_t i = 0; i < st->noref_cap; i++) {
            if (!st->noref[i]) continue;
            size_t j = noref_slot(st->noref[i], cap);
            while (t[j]) j = (j + 1u) & (cap - 1u);
            t[j] = st->noref[i];
        }
        free(st->noref);
        st->noref = t;
        st->noref_cap = cap;
    }
    size_t i = noref_slot(a, st->noref_cap);
    while (st->noref[i] && st->noref[i] != a) i = (i + 1u) & (st->noref_cap - 1u);
    if (!st->noref[i]) { st->noref[i] = a; st->noref_len++; }
}
/* the memo for the reference heads HEADS: kept when it was made under them, else begun again */
static bool noref_for_heads(CettaMutStore *st, const SymbolId *heads, size_t n) {
    if (st->noref_heads && st->n_noref_heads == n && memcmp(st->noref_heads, heads, n * sizeof *heads) == 0)
        return true;
    SymbolId *h = malloc((n ? n : 1u) * sizeof *h);
    if (!h) return false;
    if (n) memcpy(h, heads, n * sizeof *heads);
    free(st->noref_heads);
    st->noref_heads = h;
    st->n_noref_heads = n;
    free(st->noref);
    st->noref = NULL;
    st->noref_cap = st->noref_len = 0u;
    return true;
}

static inline void gc_mark_id(MutGcCtx *g, uint64_t id) {
    if (id >= g->obj_cap || g->marked[id]) return;
    g->marked[id] = 1u;
    if (g->id_len == g->id_cap) {
        size_t nc = g->id_cap ? g->id_cap * 2u : 256u;
        uint64_t *nw = realloc(g->id_work, nc * sizeof *nw);
        if (!nw) abort();
        g->id_work = nw; g->id_cap = nc;
    }
    g->id_work[g->id_len++] = id;
}

static inline void gc_push_atom(MutGcCtx *g, Atom *a) {
    if (!a || a->kind != ATOM_EXPR || a->expr.len == 0u) return;
    if (g->atom_len == g->atom_cap) {
        size_t nc = g->atom_cap ? g->atom_cap * 2u : 512u;
        Atom **nw = realloc(g->atom_work, nc * sizeof *nw);
        if (!nw) abort();
        g->atom_work = nw; g->atom_cap = nc;
    }
    g->atom_work[g->atom_len++] = a;
}

/* each atom held (a root's, an object's part) walked: the objects its references name marked;
 * an atom of the heap's arena found to hold none remembered (the memo, above) */
static void gc_drain_atoms(MutGcCtx *g) {
    while (g->atom_len > 0u) {
        Atom *held = g->atom_work[--g->atom_len];
        if (g->st && noref_has(g->st, held)) continue;
        bool refers = false;
        size_t sp = 0u;
        g->inner[sp++] = held;
        while (sp > 0u) {
            Atom *a = g->inner[--sp];
            if (a->expr.len >= 2u && a->expr.elems[0]->kind == ATOM_SYMBOL &&
                a->expr.elems[1]->kind == ATOM_GROUNDED && a->expr.elems[1]->ground.gkind == GV_INT) {
                SymbolId hs = atom_symbol_current_id(a->expr.elems[0]);
                for (size_t i = 0; i < g->n_ref_heads; i++) {
                    if (g->ref_heads[i] == hs) {
                        int64_t raw = a->expr.elems[1]->ground.ival;
                        refers = true;
                        if (raw >= 0) gc_mark_id(g, (uint64_t)raw);
                        if (a->expr.len == 2u) goto next_atom;
                        break;
                    }
                }
            }
            if (sp + a->expr.len > g->inner_cap) {
                size_t nc = g->inner_cap ? g->inner_cap : 256u;
                while (nc < sp + a->expr.len) nc *= 2u;
                Atom **nw = realloc(g->inner, nc * sizeof *nw);
                if (!nw) abort();
                g->inner = nw; g->inner_cap = nc;
            }
            for (CettaExprIndex i = 0; i < a->expr.len; i++) {
                Atom *ch = a->expr.elems[i];
                if (ch && ch->kind == ATOM_EXPR && ch->expr.len > 0u) g->inner[sp++] = ch;
            }
        next_atom:;
        }
        if (!refers && g->st && held->arena_id == g->arena_id) noref_add(g->st, held);
    }
}

size_t mutstore_live_objects(const CettaMutStore *st) {
    return st ? st->live_objs : 0u;
}

static inline bool gc_is_ref_rec_field(SymbolId sym, const SymbolId *fields, size_t n) {
    for (size_t i = 0; i < n; i++)
        if (fields[i] == sym) return true;
    return false;
}

size_t mutstore_gc_collect_ex(CettaMutStore *st,
                              const uint64_t *extra_root_ids, size_t n_extra_ids,
                              Atom *const *extra_root_atoms, size_t n_extra_atoms,
                              const SymbolId *ref_heads, size_t n_ref_heads,
                              const SymbolId *ref_rec_fields, size_t n_ref_rec_fields) {
    if (!st || st->obj_cap == 0u) return 0u;
    /* a lazy root's value may hold references: read before the roots are walked */
    if (lazy_any_root(st)) (void)lazy_read(st, UINT32_MAX, NULL);
    MutGcCtx g = {0};
    g.obj_cap = st->obj_cap;
    g.marked = calloc(st->obj_cap, 1u);
    if (!g.marked) return 0u;
    g.ref_heads = ref_heads;
    g.n_ref_heads = n_ref_heads;
    g.st = noref_for_heads(st, ref_heads, n_ref_heads) ? st : NULL;
    g.arena_id = st->atoms->arena.identity;
    g.inner_cap = 256u;
    g.inner = malloc(g.inner_cap * sizeof *g.inner);
    if (!g.inner) abort();

    for (size_t i = 0; i < st->roots_len; i++) {
        Atom *v = st->roots[i].val;
        if (v && v->kind == ATOM_GROUNDED && v->ground.gkind == GV_INT && v->ground.ival >= 0)
            gc_mark_id(&g, (uint64_t)v->ground.ival);
        else
            gc_push_atom(&g, v);
    }
    for (size_t i = 0; i < n_extra_ids; i++) gc_mark_id(&g, extra_root_ids[i]);
    for (size_t i = 0; i < n_extra_atoms; i++) gc_push_atom(&g, extra_root_atoms[i]);
    AtomId ref_field_small[16];
    AtomId *ref_field_ids = n_ref_rec_fields <= 16u ? ref_field_small
        : malloc(n_ref_rec_fields * sizeof *ref_field_ids);
    if (!ref_field_ids) {
        free(g.marked);
        free(g.inner);
        return 0u;
    }
    for (size_t r = 0; r < n_ref_rec_fields; r++)
        ref_field_ids[r] = field_key_id(st, ref_rec_fields[r]);

    for (;;) {
        gc_drain_atoms(&g);
        if (g.id_len == 0u) break;
        uint64_t id = g.id_work[--g.id_len];
        const MutObj *o = &st->objs[id];
        switch (o->kind) {
        case MUTSTORE_OBJ_VEC:
            for (size_t j = 0; j < o->u.vec.len; j++) gc_push_atom(&g, o->u.vec.items[j]);
            break;
        case MUTSTORE_OBJ_OMAP: {
            CettaCount n = keyed_extent(o);
            bool slots = !o->u.keyed.pending && !o->u.keyed.space;
            for (CettaCount j = 0; j < n; j++) {
                Atom *const *parts = NULL;
                Atom *key = NULL;
                if (slots) {
                    /* A key that is no expression holds no reference: a
                     * shape's keys are names. */
                    parts = space_map_slots_parts_at(&o->u.keyed.slots, (uint32_t)j);
                    if (!parts) continue;
                    AtomId kid = o->u.keyed.slots.shaped ? CETTA_ATOM_ID_NONE
                        : space_map_slots_key_at(&o->u.keyed.slots, (uint32_t)j);
                    if (kid != CETTA_ATOM_ID_NONE && tu_kind(&st->universe, kid) == ATOM_EXPR)
                        gc_push_atom(&g, term_universe_get_atom(&st->universe, kid));
                } else if (keyed_at(st, o, (size_t)j, &key, &parts)) {
                    gc_push_atom(&g, key);
                } else {
                    continue;
                }
                gc_push_atom(&g, parts[0]);
                gc_push_atom(&g, parts[1]);
            }
            break;
        }
        case MUTSTORE_OBJ_REC: {
            CettaCount n = keyed_extent(o);
            bool slots = !o->u.keyed.pending && !o->u.keyed.space;
            for (CettaCount j = 0; j < n; j++) {
                Atom *const *parts = NULL;
                Atom *key = NULL;
                SymbolId field = SYMBOL_ID_NONE;
                if (slots) {
                    parts = space_map_slots_parts_at(&o->u.keyed.slots, (uint32_t)j);
                    if (!parts) continue;
                    /* A reference field, by its key's id, holds an id. */
                    Atom *v = parts[0];
                    AtomId kid = n_ref_rec_fields && v->kind == ATOM_GROUNDED &&
                                 v->ground.gkind == GV_INT && v->ground.ival >= 0
                        ? space_map_slots_key_at(&o->u.keyed.slots, (uint32_t)j)
                        : CETTA_ATOM_ID_NONE;
                    for (size_t r = 0; kid != CETTA_ATOM_ID_NONE && r < n_ref_rec_fields; r++)
                        if (ref_field_ids[r] == kid) field = ref_rec_fields[r];
                } else if (keyed_at(st, o, (size_t)j, &key, &parts)) {
                    field = key->kind == ATOM_SYMBOL ? atom_symbol_current_id(key) : SYMBOL_ID_NONE;
                } else {
                    continue;
                }
                Atom *fv = parts[0];
                if (n_ref_rec_fields && field != SYMBOL_ID_NONE &&
                    fv->kind == ATOM_GROUNDED && fv->ground.gkind == GV_INT && fv->ground.ival >= 0 &&
                    gc_is_ref_rec_field(field, ref_rec_fields, n_ref_rec_fields))
                    gc_mark_id(&g, (uint64_t)fv->ground.ival);
                else
                    gc_push_atom(&g, fv);
            }
            break;
        }
        case MUTSTORE_OBJ_CELL:
            gc_push_atom(&g, o->u.cell);
            break;
        default:
            break;
        }
    }

    size_t reclaimed = 0u;
    for (size_t i = 0; i < st->obj_cap; i++) {
        MutObj *o = &st->objs[i];
        if (o->kind == MUTSTORE_OBJ_NONE || g.marked[i]) continue;
        obj_release(st, o);
        if (st->free_len == st->free_cap) {
            size_t nc = st->free_cap ? st->free_cap * 2u : 256u;
            uint64_t *nf = realloc(st->free_ids, nc * sizeof *nf);
            if (!nf) break;
            st->free_ids = nf; st->free_cap = nc;
        }
        st->free_ids[st->free_len++] = (uint64_t)i;
        reclaimed++;
    }
    free(g.marked);
    free(g.id_work);
    free(g.atom_work);
    free(g.inner);
    if (ref_field_ids != ref_field_small) free(ref_field_ids);
    return reclaimed;
}

/* ── The heap as atoms ─────────────────────────────────────────────────────── */

/* Built in the heap's own arena, whose atoms the atoms share, then copied
 * into DST in one episode, which keeps the sharing. */
Atom *mutstore_atoms(Arena *dst, CettaMutStore *st) {
    if (!dst || !st) return NULL;
    if (lazy_any_root(st)) (void)lazy_read(st, UINT32_MAX, NULL);
    Arena *a = &st->atoms->arena;
    Atom *sym_vec = atom_symbol(a, "vec"), *sym_omap = atom_symbol(a, "omap");
    Atom *sym_rec = atom_symbol(a, "rec"), *sym_cell = atom_symbol(a, "cell");
    Atom **roots = st->roots_len ? malloc(st->roots_len * sizeof *roots) : NULL;
    Atom **objs = st->live_objs ? malloc(st->live_objs * sizeof *objs) : NULL;
    Atom **items = NULL;
    size_t items_cap = 0u, nobj = 0u;
    bool ok = (!st->roots_len || roots) && (!st->live_objs || objs);
    for (size_t i = 0; ok && i < st->roots_len; i++) {
        roots[i] = atom_expr2(a, st->roots[i].name, st->roots[i].val);
        ok = roots[i] != NULL;
    }
    for (size_t id = 0; ok && id < st->obj_cap && nobj < st->live_objs; id++) {
        MutObj *o = &st->objs[id];
        if (o->kind == MUTSTORE_OBJ_NONE) continue;
        size_t n = o->kind == MUTSTORE_OBJ_VEC ? o->u.vec.len
                 : o->kind == MUTSTORE_OBJ_CELL ? 1u : (size_t)keyed_extent(o);
        if (n > items_cap) {
            Atom **grown = realloc(items, n * sizeof *grown);
            if (!grown) { ok = false; break; }
            items = grown;
            items_cap = n;
        }
        size_t w = 0u;
        Atom *kind = NULL;
        if (o->kind == MUTSTORE_OBJ_VEC) {
            kind = sym_vec;
            for (size_t j = 0; j < n; j++) items[w++] = o->u.vec.items[j];
        } else if (o->kind == MUTSTORE_OBJ_CELL) {
            kind = sym_cell;
            items[w++] = o->u.cell;
        } else {
            kind = o->kind == MUTSTORE_OBJ_OMAP ? sym_omap : sym_rec;
            uint32_t width = keyed_width(o->kind);
            for (size_t j = 0; ok && j < n; j++) {
                Atom *key = NULL;
                Atom *const *parts = NULL;
                if (!keyed_at(st, o, j, &key, &parts)) continue;
                Atom *elems[3] = {key, parts[0], width > 1u ? parts[1] : NULL};
                items[w] = atom_expr(a, elems, (CettaExprLen)width + 1u);
                ok = items[w++] != NULL;
            }
        }
        Atom *list = ok ? atom_expr(a, items, (CettaExprLen)w) : NULL;
        Atom *obj[3] = {atom_int(a, (int64_t)id), kind, list};
        objs[nobj] = list ? atom_expr(a, obj, 3u) : NULL;
        ok = objs[nobj++] != NULL;
    }
    Atom *out = NULL;
    if (ok) {
        Atom *whole[4] = {atom_symbol(a, "heap"), atom_int(a, (int64_t)st->next_id),
                          atom_expr(a, roots, (CettaExprLen)st->roots_len),
                          atom_expr(a, objs, (CettaExprLen)nobj)};
        Atom *heap = atom_expr(a, whole, 4u);
        out = heap ? atom_deep_copy(dst, heap) : NULL;
    }
    free(roots);
    free(objs);
    free(items);
    return out;
}

/* ── The binary snapshot (CMST v1) ──────────────────────────────────────── */

static const uint8_t SNAP_MAGIC[8] = {'C', 'M', 'S', 'T', 1, 0, 0, 0};

enum {
    SNAP_ATOM_SYMBOL = 0,
    SNAP_ATOM_INT    = 1,
    SNAP_ATOM_FLOAT  = 2,
    SNAP_ATOM_BOOL   = 3,
    SNAP_ATOM_STRING = 4,
    SNAP_ATOM_BIGINT = 5,
    SNAP_ATOM_EXPR   = 6
};

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
    bool oom;
} SnapBuf;

static void sb_reserve(SnapBuf *b, size_t extra) {
    if (b->oom) return;
    if (extra > SIZE_MAX - b->len) { b->oom = true; return; }
    size_t need = b->len + extra;
    if (need <= b->cap) return;
    size_t cap = b->cap ? b->cap : 65536u;
    while (cap < need) {
        if (cap > SIZE_MAX / 2u) { cap = need; break; }
        cap *= 2u;
    }
    uint8_t *nd = realloc(b->data, cap);
    if (!nd) { b->oom = true; return; }
    b->data = nd;
    b->cap = cap;
}

static void sb_bytes(SnapBuf *b, const void *p, size_t n) {
    if (!n || b->oom) return;
    sb_reserve(b, n);
    if (b->oom) return;
    memcpy(b->data + b->len, p, n);
    b->len += n;
}

static void sb_u8(SnapBuf *b, uint8_t v) { sb_bytes(b, &v, 1u); }

static void sb_u32(SnapBuf *b, uint32_t v) {
    uint8_t t[4] = {(uint8_t)v, (uint8_t)(v >> 8), (uint8_t)(v >> 16), (uint8_t)(v >> 24)};
    sb_bytes(b, t, 4u);
}

static void sb_u64(SnapBuf *b, uint64_t v) {
    uint8_t t[8];
    for (int i = 0; i < 8; i++) t[i] = (uint8_t)(v >> (8 * i));
    sb_bytes(b, t, 8u);
}

/* Pointer -> u32 id hash table for DAG deduplication during save. */
typedef struct {
    uintptr_t key;
    uint32_t val;
} PtrIdSlot;

typedef struct {
    PtrIdSlot *slots;
    size_t cap;
    size_t used;
} PtrIdMap;

static bool ptrid_rehash(PtrIdMap *m, size_t nc) {
    PtrIdSlot *ns = calloc(nc, sizeof *ns);
    if (!ns) return false;
    size_t mask = nc - 1u;
    for (size_t i = 0; i < m->cap; i++) {
        if (!m->slots[i].key) continue;
        size_t pos = mix_u64((uint64_t)m->slots[i].key) & mask;
        while (ns[pos].key) pos = (pos + 1u) & mask;
        ns[pos] = m->slots[i];
    }
    free(m->slots);
    m->slots = ns;
    m->cap = nc;
    return true;
}

static bool ptrid_get(const PtrIdMap *m, uintptr_t key, uint32_t *val_out) {
    if (!m->cap || !key) return false;
    size_t mask = m->cap - 1u;
    size_t pos = mix_u64((uint64_t)key) & mask;
    while (m->slots[pos].key) {
        if (m->slots[pos].key == key) { *val_out = m->slots[pos].val; return true; }
        pos = (pos + 1u) & mask;
    }
    return false;
}

static bool ptrid_put(PtrIdMap *m, uintptr_t key, uint32_t val) {
    if (m->cap == 0u) {
        if (!ptrid_rehash(m, 1024u)) return false;
    } else if ((m->used + 1u) * 3u >= m->cap * 2u) {
        if (!ptrid_rehash(m, m->cap * 2u)) return false;
    }
    size_t mask = m->cap - 1u;
    size_t pos = mix_u64((uint64_t)key) & mask;
    while (m->slots[pos].key) {
        if (m->slots[pos].key == key) { m->slots[pos].val = val; return true; }
        pos = (pos + 1u) & mask;
    }
    m->slots[pos] = (PtrIdSlot){key, val};
    m->used++;
    return true;
}

/* An atom written once: its encoding's place in the atom table, by its hash */
typedef struct { uint64_t hash; size_t off; uint32_t len, id; bool used; } SnapAtomSlot;

typedef struct {
    PtrIdMap sym_map;
    const char **syms;
    size_t nsyms, sym_cap;
    PtrIdMap atom_map;
    SnapBuf atom_buf;
    uint32_t natoms;
    SnapAtomSlot *by_form;      /* the atoms written, by their encodings: equal atoms written once */
    size_t form_cap, form_used;
    char *err;
    size_t err_cap;
    bool failed;
} SnapWriter;

/* The atom just encoded at the table's end from START: its id, the id of an equal atom written
 * before (its encoding then dropped: an expression's encoding names its children by their ids,
 * so equal encodings are equal atoms), else a new one. */
static uint32_t sw_commit(SnapWriter *w, size_t start) {
    if (w->atom_buf.oom) { w->failed = true; return 0u; }
    const uint8_t *b = w->atom_buf.data + start;
    uint32_t len = (uint32_t)(w->atom_buf.len - start);
    uint64_t h = 1469598103934665603ull;
    for (uint32_t i = 0; i < len; i++) h = (h ^ b[i]) * 1099511628211ull;
    if (2u * (w->form_used + 1u) > w->form_cap) {
        size_t nc = w->form_cap ? 2u * w->form_cap : 1024u;
        SnapAtomSlot *ns = calloc(nc, sizeof *ns);
        if (!ns) { w->failed = true; return 0u; }
        for (size_t i = 0; i < w->form_cap; i++) {
            if (!w->by_form[i].used) continue;
            size_t j = (size_t)w->by_form[i].hash & (nc - 1u);
            while (ns[j].used) j = (j + 1u) & (nc - 1u);
            ns[j] = w->by_form[i];
        }
        free(w->by_form);
        w->by_form = ns;
        w->form_cap = nc;
    }
    size_t j = (size_t)h & (w->form_cap - 1u);
    for (; w->by_form[j].used; j = (j + 1u) & (w->form_cap - 1u)) {
        const SnapAtomSlot *e = &w->by_form[j];
        if (e->hash == h && e->len == len && memcmp(w->atom_buf.data + e->off, b, len) == 0) {
            w->atom_buf.len = start;
            return e->id;
        }
    }
    uint32_t id = w->natoms++;
    w->by_form[j] = (SnapAtomSlot){h, start, len, id, true};
    w->form_used++;
    return id;
}

static uint32_t sw_intern_sym(SnapWriter *w, SymbolId id, const char *name) {
    uint32_t idx = 0;
    uintptr_t k = (uintptr_t)id + 1u;
    if (ptrid_get(&w->sym_map, k, &idx)) return idx;
    if (w->nsyms == w->sym_cap) {
        size_t nc = w->sym_cap ? w->sym_cap * 2u : 256u;
        const char **ns = realloc(w->syms, nc * sizeof *ns);
        if (!ns) { w->failed = true; return 0u; }
        w->syms = ns;
        w->sym_cap = nc;
    }
    idx = (uint32_t)w->nsyms++;
    w->syms[idx] = name;
    if (!ptrid_put(&w->sym_map, k, idx)) w->failed = true;
    return idx;
}

/* Iterative post-order DAG encoder for arbitrary-depth Atoms (zero stack overflow). */
typedef struct {
    Atom *atom;
    size_t child_idx;
    uint32_t *child_ids;
} EncFrame;

static uint32_t sw_encode_atom(SnapWriter *w, Atom *root) {
    if (w->failed || !root) return 0u;
    uint32_t existing = 0;
    if (ptrid_get(&w->atom_map, (uintptr_t)root, &existing)) return existing;

    EncFrame *stack = NULL;
    size_t sp = 0, scap = 0;
    uint32_t result_id = 0;

    #define PUSH_FRAME(A) do { \
        if (sp == scap) { \
            size_t nc = scap ? scap * 2u : 64u; \
            EncFrame *ns = realloc(stack, nc * sizeof *ns); \
            if (!ns) { w->failed = true; goto cleanup; } \
            stack = ns; scap = nc; \
        } \
        stack[sp++] = (EncFrame){(A), 0u, NULL}; \
    } while (0)

    PUSH_FRAME(root);
    while (sp > 0u && !w->failed) {
        EncFrame *f = &stack[sp - 1u];
        Atom *a = f->atom;
        uint32_t id = 0;
        if (f->child_idx == 0u && ptrid_get(&w->atom_map, (uintptr_t)a, &id)) {
            result_id = id;
            sp--;
            if (sp > 0u) stack[sp - 1u].child_ids[stack[sp - 1u].child_idx - 1u] = id;
            continue;
        }
        if (a->kind == ATOM_EXPR) {
            size_t n = (size_t)a->expr.len;
            if (!f->child_ids && n > 0u) {
                f->child_ids = malloc(n * sizeof(uint32_t));
                if (!f->child_ids) { w->failed = true; goto cleanup; }
            }
            if (f->child_idx < n) {
                Atom *ch = a->expr.elems[f->child_idx++];
                uint32_t cid = 0;
                if (ptrid_get(&w->atom_map, (uintptr_t)ch, &cid)) {
                    f->child_ids[f->child_idx - 1u] = cid;
                } else {
                    PUSH_FRAME(ch);
                }
                continue;
            }
            size_t start = w->atom_buf.len;
            sb_u8(&w->atom_buf, SNAP_ATOM_EXPR);
            sb_u32(&w->atom_buf, (uint32_t)n);
            for (size_t i = 0; i < n; i++) sb_u32(&w->atom_buf, f->child_ids[i]);
            id = sw_commit(w, start);
            free(f->child_ids);
            f->child_ids = NULL;
        } else if (a->kind == ATOM_SYMBOL) {
            uint32_t si = sw_intern_sym(w, atom_symbol_current_id(a), atom_name_cstr(a));
            size_t start = w->atom_buf.len;
            sb_u8(&w->atom_buf, SNAP_ATOM_SYMBOL);
            sb_u32(&w->atom_buf, si);
            id = sw_commit(w, start);
        } else if (a->kind == ATOM_GROUNDED) {
            size_t start = w->atom_buf.len;
            switch (a->ground.gkind) {
            case GV_INT:
                sb_u8(&w->atom_buf, SNAP_ATOM_INT);
                sb_u64(&w->atom_buf, (uint64_t)a->ground.ival);
                break;
            case GV_FLOAT: {
                uint64_t bits = 0;
                memcpy(&bits, &a->ground.fval, sizeof bits);
                sb_u8(&w->atom_buf, SNAP_ATOM_FLOAT);
                sb_u64(&w->atom_buf, bits);
                break;
            }
            case GV_BOOL:
                sb_u8(&w->atom_buf, SNAP_ATOM_BOOL);
                sb_u8(&w->atom_buf, a->ground.bval ? 1u : 0u);
                break;
            case GV_STRING:
                sb_u8(&w->atom_buf, SNAP_ATOM_STRING);
                sb_u32(&w->atom_buf, (uint32_t)a->ground.slen);
                sb_bytes(&w->atom_buf, a->ground.sval, a->ground.slen);
                break;
            case GV_BIGINT: {
                const char *cs = atom_bigint_cstr(a);
                size_t len = cs ? strlen(cs) : 0u;
                sb_u8(&w->atom_buf, SNAP_ATOM_BIGINT);
                sb_u32(&w->atom_buf, (uint32_t)len);
                sb_bytes(&w->atom_buf, cs, len);
                break;
            }
            default:
                if (w->err && w->err_cap)
                    snprintf(w->err, w->err_cap, "unsupported grounded atom kind %d in snapshot", (int)a->ground.gkind);
                w->failed = true;
                goto cleanup;
            }
            id = sw_commit(w, start);
        } else {
            if (w->err && w->err_cap)
                snprintf(w->err, w->err_cap, "unsupported atom kind %d in snapshot", (int)a->kind);
            w->failed = true;
            goto cleanup;
        }
        if (w->atom_buf.oom || !ptrid_put(&w->atom_map, (uintptr_t)a, id)) {
            w->failed = true;
            goto cleanup;
        }
        result_id = id;
        sp--;
        if (sp > 0u) stack[sp - 1u].child_ids[stack[sp - 1u].child_idx - 1u] = id;
    }

cleanup:
    for (size_t i = 0; i < sp; i++) free(stack[i].child_ids);
    free(stack);
    #undef PUSH_FRAME
    return result_id;
}


bool mutstore_save_file(const CettaMutStore *st, const char *path, char *err, size_t err_cap) {
    if (!st || !path) return false;
    SnapWriter w = {0};
    w.err = err;
    w.err_cap = err_cap;
    SnapBuf body = {0};
    if (lazy_any_root(st)) (void)lazy_read((CettaMutStore *)st, UINT32_MAX, NULL);

    /* Roots: each eager one; a lazy one's name (its value is written after the objects) */
    sb_u64(&body, st->next_id);
    uint32_t n_eager_roots = 0u, n_lazy_roots = 0u;
    for (size_t i = 0; i < st->roots_len; i++) {
        if (st->roots[i].lazy) n_lazy_roots++;
        else n_eager_roots++;
    }
    sb_u32(&body, n_eager_roots);
    for (size_t i = 0; i < st->roots_len && !w.failed; i++) {
        if (st->roots[i].lazy) {
            (void)sw_encode_atom(&w, st->roots[i].name);
            continue;
        }
        sb_u32(&body, sw_encode_atom(&w, st->roots[i].name));
        sb_u32(&body, sw_encode_atom(&w, st->roots[i].val));
    }

    /* Count live objects */
    uint32_t live_objs = 0u;
    for (size_t i = 0; i < st->obj_cap; i++)
        if (st->objs[i].kind != MUTSTORE_OBJ_NONE) live_objs++;
    sb_u32(&body, live_objs);

    for (size_t i = 0; i < st->obj_cap && !w.failed; i++) {
        const MutObj *o = &st->objs[i];
        if (o->kind == MUTSTORE_OBJ_NONE) continue;
        sb_u64(&body, (uint64_t)i);
        sb_u8(&body, (uint8_t)o->kind);
        switch (o->kind) {
        case MUTSTORE_OBJ_VEC:
            sb_u32(&body, (uint32_t)o->u.vec.len);
            for (size_t j = 0; j < o->u.vec.len && !w.failed; j++)
                sb_u32(&body, sw_encode_atom(&w, o->u.vec.items[j]));
            break;
        case MUTSTORE_OBJ_OMAP:
        case MUTSTORE_OBJ_REC: {
            /* A container is its atoms in order: (KEY ORIGINAL VALUE) or
             * (FIELD VALUE). */
            uint32_t width = keyed_width(o->kind);
            CettaCount n = keyed_len(o), extent = keyed_extent(o), written = 0u;
            sb_u32(&body, (uint32_t)n);
            for (CettaCount j = 0; j < extent && !w.failed; j++) {
                Atom *key = NULL;
                Atom *const *parts = NULL;
                if (!keyed_at(st, o, (size_t)j, &key, &parts))
                    continue;
                sb_u32(&body, sw_encode_atom(&w, key));
                for (uint32_t k = 0; k < width; k++)
                    sb_u32(&body, sw_encode_atom(&w, parts[k]));
                written++;
            }
            if (written != n && !w.failed) {
                if (err && err_cap) snprintf(err, err_cap, "malformed container atom in snapshot");
                w.failed = true;
            }
            break;
        }
        case MUTSTORE_OBJ_CELL:
            sb_u32(&body, sw_encode_atom(&w, o->u.cell));
            break;
        default:
            break;
        }
    }

    /* The lazy section: its roots, then the atoms only they hold, encoded after every other atom
     * (so a reader builds the others without them): (NROOTS (NAME VALUE) ... NATOMS BYTES ENCODINGS) */
    uint32_t n_eager_atoms = w.natoms;
    size_t eager_len = w.atom_buf.len;
    SnapBuf lazy = {0};
    if (n_lazy_roots) {
        sb_u32(&lazy, n_lazy_roots);
        for (size_t i = 0; i < st->roots_len && !w.failed; i++) {
            if (!st->roots[i].lazy) continue;
            sb_u32(&lazy, sw_encode_atom(&w, st->roots[i].name));
            sb_u32(&lazy, sw_encode_atom(&w, st->roots[i].val));
        }
        sb_u32(&lazy, w.natoms - n_eager_atoms);
        sb_u64(&lazy, (uint64_t)(w.atom_buf.len - eager_len));
        sb_bytes(&lazy, w.atom_buf.data + eager_len, w.atom_buf.len - eager_len);
    }

    bool ok = false;
    if (!w.failed && !body.oom && !w.atom_buf.oom) {
        SnapBuf hdr = {0};
        sb_bytes(&hdr, SNAP_MAGIC, sizeof SNAP_MAGIC);
        sb_u32(&hdr, (uint32_t)w.nsyms);
        for (size_t i = 0; i < w.nsyms; i++) {
            size_t sl = strlen(w.syms[i]);
            sb_u32(&hdr, (uint32_t)sl);
            sb_bytes(&hdr, w.syms[i], sl);
        }
        sb_u32(&hdr, n_eager_atoms);
        if (!hdr.oom && !lazy.oom) {
            FILE *f = fopen(path, "wb");
            if (!f) {
                if (err && err_cap) snprintf(err, err_cap, "cannot open snapshot for write: %s", path);
            } else {
                ok = fwrite(hdr.data, 1, hdr.len, f) == hdr.len &&
                     (eager_len == 0 || fwrite(w.atom_buf.data, 1, eager_len, f) == eager_len) &&
                     (body.len == 0 || fwrite(body.data, 1, body.len, f) == body.len) &&
                     (lazy.len == 0 || fwrite(lazy.data, 1, lazy.len, f) == lazy.len);
                if (fclose(f) != 0) ok = false;
                if (!ok && err && err_cap) snprintf(err, err_cap, "write error on snapshot: %s", path);
            }
        } else if (err && err_cap) {
            snprintf(err, err_cap, "out of memory writing snapshot header");
        }
        free(hdr.data);
    } else if (err && err_cap && !err[0]) {
        snprintf(err, err_cap, "out of memory serializing snapshot");
    }

    free(body.data);
    free(lazy.data);
    free(w.atom_buf.data);
    free(w.by_form);
    free(w.syms);
    free(w.sym_map.slots);
    free(w.atom_map.slots);
    return ok;
}

typedef struct {
    const uint8_t *data;
    size_t len;
    size_t pos;
} SnapReader;

static bool sr_u8(SnapReader *r, uint8_t *out) {
    if (r->pos + 1u > r->len) return false;
    *out = r->data[r->pos++];
    return true;
}

static bool sr_u32(SnapReader *r, uint32_t *out) {
    if (r->pos + 4u > r->len) return false;
    const uint8_t *p = r->data + r->pos;
    *out = (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
    r->pos += 4u;
    return true;
}

static bool sr_u64(SnapReader *r, uint64_t *out) {
    if (r->pos + 8u > r->len) return false;
    const uint8_t *p = r->data + r->pos;
    uint64_t v = 0;
    for (int i = 0; i < 8; i++) v |= ((uint64_t)p[i]) << (8 * i);
    *out = v;
    r->pos += 8u;
    return true;
}

static bool sr_slice(SnapReader *r, size_t n, const uint8_t **out) {
    if (n > r->len - r->pos) return false;
    *out = r->data + r->pos;
    r->pos += n;
    return true;
}


/* The atoms FIRST..END-1 of a snapshot's pool read from R into OUT (atom I at OUT[I - FIRST]), each
 * naming atoms before it (those before FIRST in POOL): 0, else 1 when the encoding is corrupt, 2 when
 * memory runs out */
static inline __attribute__((always_inline)) int snap_read_pool_at(SnapReader *r, Arena *pa, Atom **syms, uint32_t nsyms,
                                                                Atom *const *pool, Atom **out, uint32_t first,
                                                                uint32_t end, Atom ***expr_tmp, size_t *expr_tmp_cap) {
    Atom *expr_stack[32];
    for (uint32_t i = first; i < end; i++) {
        uint8_t kind = 0;
        if (!sr_u8(r, &kind)) return 1;
        switch (kind) {
        case SNAP_ATOM_SYMBOL: {
            uint32_t si = 0;
            if (!sr_u32(r, &si) || si >= nsyms) return 1;
            out[i - first] = syms[si];
            break;
        }
        case SNAP_ATOM_INT: {
            uint64_t u = 0;
            if (!sr_u64(r, &u)) return 1;
            out[i - first] = atom_int(pa, (int64_t)u);
            break;
        }
        case SNAP_ATOM_FLOAT: {
            uint64_t bits = 0;
            double d = 0.0;
            if (!sr_u64(r, &bits)) return 1;
            memcpy(&d, &bits, sizeof d);
            out[i - first] = atom_float(pa, d);
            break;
        }
        case SNAP_ATOM_BOOL: {
            uint8_t bv = 0;
            if (!sr_u8(r, &bv)) return 1;
            out[i - first] = atom_bool(pa, bv != 0u);
            break;
        }
        case SNAP_ATOM_STRING: {
            uint32_t sl = 0;
            const uint8_t *bytes = NULL;
            if (!sr_u32(r, &sl) || !sr_slice(r, sl, &bytes)) return 1;
            out[i - first] = atom_string_n(pa, sl ? (const char *)bytes : "", sl);
            break;
        }
        case SNAP_ATOM_BIGINT: {
            uint32_t sl = 0;
            const uint8_t *bytes = NULL;
            if (!sr_u32(r, &sl) || !sr_slice(r, sl, &bytes)) return 1;
            char bigint_stack[128];
            char *tmp = sl < sizeof bigint_stack ? bigint_stack : malloc((size_t)sl + 1u);
            if (!tmp) return 2;
            if (sl) memcpy(tmp, bytes, sl);
            tmp[sl] = '\0';
            out[i - first] = atom_bigint(pa, tmp);
            if (tmp != bigint_stack) free(tmp);
            break;
        }
        case SNAP_ATOM_EXPR: {
            uint32_t n = 0;
            if (!sr_u32(r, &n)) return 1;
            Atom **elems = NULL;
            if (n > 0u) {
                if (n <= sizeof expr_stack / sizeof expr_stack[0]) {
                    elems = expr_stack;
                } else {
                    if (n > *expr_tmp_cap) {
                        Atom **nt = realloc(*expr_tmp, (size_t)n * sizeof(Atom *));
                        if (!nt) return 2;
                        *expr_tmp = nt;
                        *expr_tmp_cap = n;
                    }
                    elems = *expr_tmp;
                }
                for (uint32_t j = 0; j < n; j++) {
                    uint32_t ci = 0;
                    if (!sr_u32(r, &ci) || ci >= i) return 1;
                    elems[j] = ci < first ? pool[ci] : out[ci - first];
                }
            }
            out[i - first] = atom_expr(pa, elems, (CettaExprLen)n);
            break;
        }
        default:
            return 1;
        }
    }
    return 0;
}
/* (lazy_read's: the reader a local of its own while the atoms are read) */
static int snap_read_pool(SnapReader *r_out, Arena *pa, Atom **syms, uint32_t nsyms, Atom *const *pool, Atom **out,
                          uint32_t first, uint32_t end, Atom ***expr_tmp, size_t *expr_tmp_cap) {
    SnapReader r = *r_out;
    int rc = snap_read_pool_at(&r, pa, syms, nsyms, pool, out, first, end, expr_tmp, expr_tmp_cap);
    *r_out = r;
    return rc;
}

static void mutstore_lazy_free(CettaMutStore *st) {
    MutLazy *z = st->lazy;
    if (!z) return;
    st->lazy = NULL;
    free(z->bytes);
    free(z->pool);
    free(z->syms);
    free(z->names);
    free(z->vals);
    free(z->taken);
    free(z);
}

/* The lazy section read: its atoms built in the heap's arena after the snapshot's, its roots set
 * (each but one set since; they stay lazy when the heap is written again).  False when it is
 * corrupt or memory runs out (its roots are then absent). */
static bool lazy_read(CettaMutStore *st, uint32_t want, Atom **want_val) {
    MutLazy *z = st->lazy;
    if (!z) return true;
    Atom **lazy = malloc(((size_t)z->nlazy + 1u) * sizeof *lazy);
    if (!lazy) { mutstore_lazy_free(st); return false; }
    SnapReader r = {z->bytes, z->len, 0u};
    Arena *pa = &st->atoms->arena;
    HashConsTable *saved_hc = pa->hashcons;
    arena_set_hashcons(pa, NULL);
    Atom **expr_tmp = NULL;
    size_t expr_tmp_cap = 0;
    int rc = snap_read_pool(&r, pa, z->syms, z->nsyms, z->pool, lazy, z->natoms, z->natoms + z->nlazy, &expr_tmp,
                            &expr_tmp_cap);
    arena_set_hashcons(pa, saved_hc);
    free(expr_tmp);
    bool ok = rc == 0 && r.pos == r.len;
    st->lazy = NULL;
    for (uint32_t i = 0; ok && i < z->nroots; i++) {
        if (z->vals[i] == UINT32_MAX) continue;
        uint32_t v = z->vals[i];
        Atom *val = v < z->natoms ? z->pool[v] : lazy[v - z->natoms];
        if (i == want && want_val) *want_val = val;
        if (z->taken[i]) continue;
        Atom *name = atom_symbol_id(pa, z->names[i]);
        ok = name && root_set(st, name, val);
        for (size_t j = 0; ok && j < st->roots_len; j++)
            if (st->roots[j].name == name || atom_eq(st->roots[j].name, name)) st->roots[j].lazy = true;
    }
    free(lazy);
    st->lazy = z;
    mutstore_lazy_free(st);
    return ok;
}

CettaMutStore *mutstore_load_file(const char *path, char *err, size_t err_cap) {
    if (!path) return NULL;
    FILE *f = fopen(path, "rb");
    if (!f) {
        if (err && err_cap) snprintf(err, err_cap, "cannot open snapshot: %s", path);
        return NULL;
    }
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz < (long)sizeof(SNAP_MAGIC)) {
        fclose(f);
        if (err && err_cap) snprintf(err, err_cap, "truncated snapshot: %s", path);
        return NULL;
    }
    rewind(f);
    uint8_t *buf = malloc((size_t)sz);
    if (!buf || fread(buf, 1, (size_t)sz, f) != (size_t)sz) {
        free(buf);
        fclose(f);
        if (err && err_cap) snprintf(err, err_cap, "failed reading snapshot: %s", path);
        return NULL;
    }
    fclose(f);

    if (memcmp(buf, SNAP_MAGIC, sizeof SNAP_MAGIC) != 0) {
        free(buf);
        if (err && err_cap) snprintf(err, err_cap, "bad snapshot magic: %s", path);
        return NULL;
    }

    SnapReader r = {buf, (size_t)sz, sizeof SNAP_MAGIC};
    CettaMutStore *st = mutstore_new();
    Atom **syms = NULL;
    Atom **pool = NULL;
    Atom **expr_tmp = NULL;
    size_t expr_tmp_cap = 0;

    uint32_t nsyms = 0, natoms = 0;
    if (!st) goto fail;

    Arena *pa = &st->atoms->arena;
    /* A snapshot's atom pool is already structurally deduplicated by its
     * serializer (mutstore_save_file), so re-interning every loaded atom
     * through the global hash-cons table duplicates work without adding
     * sharing; detach hash-consing for the pool load and restore it after. */
    HashConsTable *saved_hc = pa->hashcons;
    arena_set_hashcons(pa, NULL);
    if (!sr_u32(&r, &nsyms)) goto corrupt;
    if (nsyms > 0u) {
        syms = malloc((size_t)nsyms * sizeof(Atom *));
        if (!syms) goto fail;
        for (uint32_t i = 0; i < nsyms; i++) {
            uint32_t sl = 0;
            const uint8_t *bytes = NULL;
            if (!sr_u32(&r, &sl) || !sr_slice(&r, sl, &bytes)) goto corrupt;
            SymbolId sid = symbol_intern_bytes(g_symbols, sl ? bytes : NULL, sl);
            syms[i] = atom_symbol_id(pa, sid);
        }
    }

    if (!sr_u32(&r, &natoms)) goto corrupt;
    if (natoms > 0u) {
        pool = malloc((size_t)natoms * sizeof(Atom *));
        if (!pool) goto fail;
        int prc = snap_read_pool_at(&r, pa, syms, nsyms, pool, pool, 0u, natoms, &expr_tmp, &expr_tmp_cap);
        if (prc == 1) goto corrupt;
        if (prc == 2) goto fail;
    }
    arena_set_hashcons(pa, saved_hc);

    uint64_t next_id = 0;
    uint32_t nroots = 0, nobjs = 0;
    if (!sr_u64(&r, &next_id) || !sr_u32(&r, &nroots)) goto corrupt;
    if (next_id > 0u && !ensure_obj_slot(st, next_id - 1u)) goto fail;
    st->next_id = next_id;

    for (uint32_t i = 0; i < nroots; i++) {
        uint32_t ki = 0, vi = 0;
        if (!sr_u32(&r, &ki) || !sr_u32(&r, &vi) || ki >= natoms || vi >= natoms) goto corrupt;
        if (!root_set(st, pool[ki], pool[vi])) goto fail;
    }

    if (!sr_u32(&r, &nobjs)) goto corrupt;
    for (uint32_t k = 0; k < nobjs; k++) {
        uint64_t id = 0;
        uint8_t kind = 0;
        if (!sr_u64(&r, &id) || !sr_u8(&r, &kind)) goto corrupt;
        if (!ensure_obj_slot(st, id)) goto fail;
        if (id >= st->next_id) st->next_id = id + 1u;
        MutObj *o = &st->objs[id];
        if (o->kind != MUTSTORE_OBJ_NONE) goto corrupt;
        if (kind < MUTSTORE_OBJ_VEC || kind > MUTSTORE_OBJ_CELL) goto corrupt;
        o->kind = (CettaMutStoreObjKind)kind;
        st->live_objs++;
        switch (o->kind) {
        case MUTSTORE_OBJ_VEC: {
            uint32_t n = 0;
            if (!sr_u32(&r, &n)) goto corrupt;
            if (n > 0u) {
                o->u.vec.items = malloc((size_t)n * sizeof(Atom *));
                if (!o->u.vec.items) goto fail;
                o->u.vec.cap = n;
                o->u.vec.len = n;
                for (uint32_t j = 0; j < n; j++) {
                    uint32_t vi = 0;
                    if (!sr_u32(&r, &vi) || vi >= natoms) goto corrupt;
                    o->u.vec.items[j] = pool[vi];
                }
            }
            break;
        }
        case MUTSTORE_OBJ_OMAP:
        case MUTSTORE_OBJ_REC: {
            /* The atoms in order, each its key and parts as read, until the
             * container is first read by key or written: its slots are
             * filled then. */
            uint32_t n = 0;
            if (!sr_u32(&r, &n)) goto corrupt;
            space_map_slots_init(&o->u.keyed.slots, &st->universe, keyed_width(o->kind));
            o->u.keyed.version = 1u;
            o->u.keyed.watched = false;
            size_t stride = (size_t)keyed_width(o->kind) + 1u;
            if (n == 0u) break;
            if (n > (r.len - r.pos) / (stride * 4u)) goto corrupt;
            o->u.keyed.pending = malloc((size_t)n * stride * sizeof *o->u.keyed.pending);
            if (!o->u.keyed.pending) goto fail;
            o->u.keyed.pending_len = n;
            for (size_t j = 0; j < (size_t)n * stride; j++) {
                uint32_t ei = 0;
                if (!sr_u32(&r, &ei) || ei >= natoms) goto corrupt;
                o->u.keyed.pending[j] = pool[ei];
            }
            break;
        }
        case MUTSTORE_OBJ_CELL: {
            uint32_t vi = 0;
            if (!sr_u32(&r, &vi) || vi >= natoms) goto corrupt;
            o->u.cell = pool[vi];
            break;
        }
        default:
            goto corrupt;
        }
    }

    /* the lazy section, when the snapshot has one: its roots (each a name of the pool and its value),
     * then its atoms' encodings, kept to be read when one of its roots is first wanted (lazy_read),
     * with the pool and the symbols they name */
    if (r.pos != r.len) {
        uint32_t nlr = 0, nlazy = 0;
        uint64_t blen = 0;
        if (!sr_u32(&r, &nlr) || nlr == 0u || nlr > (r.len - r.pos) / 8u) goto corrupt;
        MutLazy *z = calloc(1u, sizeof *z);
        if (!z) goto fail;
        st->lazy = z;
        z->names = malloc((size_t)nlr * sizeof *z->names);
        z->vals = malloc((size_t)nlr * sizeof *z->vals);
        z->taken = calloc((size_t)nlr, 1u);
        if (!z->names || !z->vals || !z->taken) goto fail;
        z->nroots = nlr;
        for (uint32_t i = 0; i < nlr; i++) {
            uint32_t ki = 0, vi = 0;
            if (!sr_u32(&r, &ki) || !sr_u32(&r, &vi) || ki >= natoms || pool[ki]->kind != ATOM_SYMBOL) goto corrupt;
            z->names[i] = atom_symbol_current_id(pool[ki]);
            z->vals[i] = vi;
        }
        const uint8_t *lb = NULL;
        if (!sr_u32(&r, &nlazy) || !sr_u64(&r, &blen) || blen > r.len - r.pos || !sr_slice(&r, (size_t)blen, &lb))
            goto corrupt;
        for (uint32_t i = 0; i < nlr; i++)
            if (z->vals[i] >= natoms + nlazy) goto corrupt;
        z->bytes = malloc(blen ? (size_t)blen : 1u);
        if (!z->bytes) goto fail;
        if (blen) memcpy(z->bytes, lb, (size_t)blen);
        z->len = (size_t)blen;
        z->nlazy = nlazy;
        z->pool = pool;
        z->natoms = natoms;
        z->syms = syms;
        z->nsyms = nsyms;
        pool = NULL;
        syms = NULL;
    }
    if (r.pos != r.len) goto corrupt;
    free(expr_tmp);
    free(pool);
    free(syms);
    free(buf);
    return st;

corrupt:
    if (err && err_cap) snprintf(err, err_cap, "corrupt snapshot: %s", path);
fail:
    free(expr_tmp);
    free(pool);
    free(syms);
    free(buf);
    mutstore_free(st);
    return NULL;
}
