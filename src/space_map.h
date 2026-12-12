#ifndef CETTA_SPACE_MAP_H
#define CETTA_SPACE_MAP_H

#include "term_universe.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* The key index of a map space (space.h, SPACE_KIND_MAP): for each key the
 * space holds, the one atom that holds it, and where that atom stands among
 * the space's atoms.  Keys and atoms are ids of the space's universe.
 *
 * Two forms answer the same questions.  A shape: while the space's keys
 * are names (symbols or strings) added one after another and none taken
 * away, its atoms stand in the order of its keys, so the sequence of keys
 * decides every atom's place, and spaces with the same sequence share one
 * shape (the shapes of Self and of the containers of Abbott, Altenkirch and
 * Ghani; CPython's key-sharing dictionaries).  A shape is interned once per
 * universe and never changes; a space in this form keeps nothing of its own
 * but a pointer to it.  A table: an open-addressed table of its own, from
 * key to atom and the atom's place, kept from the first removal, the first
 * key that is no name, or a sequence wider than a shape takes.
 *
 * The places a table keeps are hints: a removal moves the atoms after it,
 * and the space notes the places again before it needs one. */

typedef struct SpaceMapShape SpaceMapShape;
typedef struct SpaceMapIndex SpaceMapIndex;

/* A shape holds at most this many keys. */
#define SPACE_MAP_SHAPE_KEYS 32u

SpaceMapIndex *space_map_index_new(uint64_t universe_id);
void space_map_index_free(SpaceMapIndex *m);
/* Forget every key: the empty shape again. */
void space_map_index_reset(SpaceMapIndex *m);
/* Begin again as an empty table, to be filled by space_map_index_put. */
void space_map_index_begin_table(SpaceMapIndex *m);
bool space_map_index_is_shaped(const SpaceMapIndex *m);

/* Whether KEY is held: its atom (CETTA_ATOM_ID_NONE in a shape, where the
 * atom is the space's at *pos) and its place. */
bool space_map_index_find(const SpaceMapIndex *m, AtomId key, AtomId *atom,
                          CettaIndex *pos);
/* An absent KEY, a name when `named`, whose ATOM the space appended at POS.
 * False when a shape cannot take it: the space then rebuilds the index as a
 * table, through space_map_index_begin_table and space_map_index_put. */
bool space_map_index_append(SpaceMapIndex *m, AtomId key, bool named,
                            AtomId atom, CettaIndex pos);
/* A table's entry for KEY: its atom at POS.  False when memory runs out. */
bool space_map_index_put(SpaceMapIndex *m, AtomId key, AtomId atom,
                         CettaIndex pos);
/* KEY's atom replaced in place by ATOM. */
void space_map_index_replace(SpaceMapIndex *m, AtomId key, AtomId atom);
/* ATOM, KEY's, left the space.  False when the index was a shape: the space
 * then rebuilds it as a table from the atoms it keeps. */
bool space_map_index_remove(SpaceMapIndex *m, AtomId key, AtomId atom);

/* The places a table keeps: whether they are current, and noting them
 * again.  A removal makes them hints. */
bool space_map_index_places_current(const SpaceMapIndex *m);
void space_map_index_places_moved(SpaceMapIndex *m);
void space_map_index_note_place(SpaceMapIndex *m, AtomId key, CettaIndex pos);
void space_map_index_places_noted(SpaceMapIndex *m);

CettaCount space_map_index_count(const SpaceMapIndex *m);
/* Every key the index records, a shape's or a table's.  A key may be an
 * entry of its own, no atom's part (the key of an atom the universe keeps no
 * record of, an open key's alpha key): the space lists them to its
 * universe's collector with the other ids it keeps. */
void space_map_index_visit_keys(const SpaceMapIndex *m,
                                void (*visit)(void *context, AtomId key),
                                void *context);
/* The shape's serial number (from 1) and its keys, or 0 for a table. */
uint32_t space_map_index_shape_id(const SpaceMapIndex *m);
uint32_t space_map_index_shape_arity(const SpaceMapIndex *m);
/* The shapes interned so far, in every universe. */
size_t space_map_shapes_interned(void);
uint32_t space_map_shape_serial(const SpaceMapShape *shape);
const SpaceMapShape *space_map_shape_parent(const SpaceMapShape *shape);

/* ── The slots of a map space: the keyed engine ──────────────────────────
 *
 * A map's atoms kept by key: for each key, the parts of its atom after the
 * key, at the key's position, the positions in the order the keys came.
 * The keys are found by a shape while they are names added one after
 * another and none taken away (the shapes above, shared with the key
 * index), and by a table of the slots' own otherwise.  Every atom is
 * (KEY P1 ... Pw), w the slots' width.
 *
 * A map its owner reads and writes only by key (the Python heap's
 * dictionaries and records) keeps its atoms this way and no other way: a
 * write stores parts, and makes no term of the atom and no space mutation.
 * The atoms as terms, which every other reader of a space reads, are made when
 * the map is first observed as a space (space_map_init_from_slots in
 * space.h); from then on the space keeps them, and the slots are gone.
 *
 * Positions run from 0 to the extent.  A table leaves a hole where an atom
 * was removed, which holds no atom and keeps every other position; an add
 * that finds the positions full closes the holes up first.  A shape has
 * no holes: its first removal makes it a table.  The parts are kept in
 * the universe's persistent arena, when it has one. */

#define SPACE_MAP_SLOTS_INLINE 4u

typedef struct {
    TermUniverse *universe;
    const SpaceMapShape *shape; /* shaped: the keys, NULL for none yet */
    bool shaped;
    uint8_t width;              /* parts of an atom after its key, 1 or more */
    uint32_t extent;            /* positions used, holes included */
    uint32_t count;             /* atoms */
    uint32_t cap;               /* positions the parts have room for */
    /* position k's parts at parts[k * width]; NULL while they fit in
     * inline_parts (the slots may move: no pointer into themselves) */
    Atom **parts;
    /* table: position k's key, CETTA_ATOM_ID_NONE for a hole; and the
     * keys' index, open addressing with linear probing, position + 1 in
     * each used entry, 0 in an empty one */
    AtomId *keys;
    uint32_t *index;
    uint32_t index_mask;
    Atom *inline_parts[SPACE_MAP_SLOTS_INLINE];
} SpaceMapSlots;

void space_map_slots_init(SpaceMapSlots *m, TermUniverse *universe,
                          uint8_t width);
/* Every atom gone and the memory given back: as after init. */
void space_map_slots_free(SpaceMapSlots *m);
/* KEY's id in the slots' universe (a key with variables in its alpha
 * canonical form): stored, made when absent; or looked up, NONE when the
 * universe holds no such term, which then is no atom's key. */
AtomId space_map_slots_store_key(SpaceMapSlots *m, Atom *key);
AtomId space_map_slots_lookup_key(const SpaceMapSlots *m, Atom *key);
/* The position of KEY's atom. */
bool space_map_slots_find(const SpaceMapSlots *m, AtomId key, uint32_t *pos);
/* Position POS's key and parts: NONE and NULL for a hole. */
AtomId space_map_slots_key_at(const SpaceMapSlots *m, uint32_t pos);
static inline Atom *const *space_map_slots_parts_at(const SpaceMapSlots *m,
                                                    uint32_t pos) {
    if (pos >= m->extent || (!m->shaped && m->keys[pos] == CETTA_ATOM_ID_NONE))
        return NULL;
    return (m->parts ? m->parts : (Atom **)m->inline_parts) +
           (size_t)pos * m->width;
}
/* Part K of the atom at POS replaced by X. */
void space_map_slots_set_part(SpaceMapSlots *m, uint32_t pos, uint32_t k,
                              Atom *x);
/* The atom (KEY PARTS...) of a key no atom holds, appended: its position.
 * False when memory runs out, the slots as they were. */
bool space_map_slots_append(SpaceMapSlots *m, AtomId key, Atom *const *parts,
                            uint32_t *pos_out);
/* As append, while the slots' shape is CHILD's parent: the atom of CHILD's
 * last key (a write site that met this step before). */
bool space_map_slots_append_shaped(SpaceMapSlots *m, const SpaceMapShape *child,
                                   Atom *const *parts, uint32_t *pos_out);
/* Empty slots readied for N atoms at once: a table of room for them when N
 * is more than a shape holds (a loader's atoms, whose keys a shape could
 * not take all of).  False when memory runs out. */
bool space_map_slots_expect(SpaceMapSlots *m, uint32_t n);
/* The atom at POS removed: a hole. */
bool space_map_slots_remove_at(SpaceMapSlots *m, uint32_t pos);
/* The last atom's position; false when there is none. */
bool space_map_slots_last(const SpaceMapSlots *m, uint32_t *pos_out);
/* The shape (NULL for a table, or no key yet) and its serial number. */
static inline const SpaceMapShape *space_map_slots_shape(const SpaceMapSlots *m) {
    return m->shaped ? m->shape : NULL;
}
uint32_t space_map_slots_shape_id(const SpaceMapSlots *m);

#endif /* CETTA_SPACE_MAP_H */
