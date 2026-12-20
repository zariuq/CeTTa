#ifndef CETTA_MUTSTORE_H
#define CETTA_MUTSTORE_H

#include "atom.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/*
 * The object heap of the Python complex (native/python): objects numbered
 * by id, each a vector, a keyed container or a cell, collected by a mark
 * and sweep from roots, and saved and loaded as a binary snapshot.
 *
 *   - vec  : a dense mutable vector of atoms (a list)
 *   - omap : an insertion-ordered keyed container (a dict): a map space of
 *            CeTTa's space interface (space.h, SPACE_KIND_MAP, policy
 *            replace) whose atoms are (KEY ORIGINAL VALUE), KEY the key's
 *            canonical form and ORIGINAL the key the container saw first
 *   - rec  : a record of named fields: a map space of atoms (FIELD VALUE)
 *   - cell : one mutable atom
 *
 * The heap reads and writes its keyed containers by key, so it keeps their
 * atoms in the slots of a map (space_map.h, the keyed engine) in one term
 * universe the heap owns: a write stores the atom's parts, and containers of
 * the same named keys share one shape.  A container observed as a space
 * (mutstore_container_space) is a map space from then on, read and written
 * through the space interface.  An atom read from a container is stable for
 * the heap's life.
 */

typedef struct CettaMutStore CettaMutStore;

typedef enum {
    MUTSTORE_OBJ_NONE = 0,
    MUTSTORE_OBJ_VEC  = 1,
    MUTSTORE_OBJ_OMAP = 2,
    MUTSTORE_OBJ_REC  = 3,
    MUTSTORE_OBJ_CELL = 4
} CettaMutStoreObjKind;

/* The site caches, a read site's (MutReadCache) and a write site's
 * (MutAddCache), in a header of their own for the code that keeps them. */
#include "mutstore_caches.h"

CettaMutStore *mutstore_new(void);
void mutstore_free(CettaMutStore *st);
uint32_t mutstore_generation(const CettaMutStore *st);
/* The arena of the heap's atoms. */
Arena *mutstore_arena(CettaMutStore *st);
/* The container observed as a space: its map space, made from its slots at
 * the first call (NULL when ID is no keyed container, or memory runs out).
 * The space lives as long as the container. */
struct Space *mutstore_container_space(CettaMutStore *st, uint64_t id);

/* Named roots: atoms the collector keeps. */
Atom *mutstore_root_get_sym(const CettaMutStore *st, SymbolId name_sym);
bool mutstore_root_set_sym(CettaMutStore *st, SymbolId name_sym, Atom *val);
/* a root whose value a snapshot keeps in its lazy section, read when first wanted: a loaded heap
 * builds it at its first read (mutstore_root_get_sym), a collection or a snapshot written */
bool mutstore_root_set_lazy_sym(CettaMutStore *st, SymbolId name_sym, Atom *val);
/* whether the heap has the root NAME (a lazy one not read counts) */
bool mutstore_root_has_sym(const CettaMutStore *st, SymbolId name_sym);
/* a lazy root taken by its reader before it is read: no root of the heap from then on (a collection
 * neither reads nor walks it; its reader answers for its value holding no reference); its value
 * read when the reader wants it.  The token is 0 when the heap has no such root. */
uint32_t mutstore_root_take_lazy_sym(CettaMutStore *st, SymbolId name_sym);
Atom *mutstore_lazy_take(CettaMutStore *st, uint32_t token);
uint64_t mutstore_next_id(CettaMutStore *st);

/* Vectors. */
bool mutstore_vec_new(CettaMutStore *st, uint64_t *id_out);
bool mutstore_vec_from_items(CettaMutStore *st, Atom *const *items, size_t len, uint64_t *id_out);
bool mutstore_vec_filled(CettaMutStore *st, size_t len, Atom *fill, uint64_t *id_out);
bool mutstore_vec_raw(const CettaMutStore *st, uint64_t id, Atom *const **items_out, size_t *len_out);
bool mutstore_vec_len(const CettaMutStore *st, uint64_t id, size_t *len_out);
bool mutstore_vec_get(const CettaMutStore *st, uint64_t id, size_t idx, Atom **val_out);
bool mutstore_vec_set(CettaMutStore *st, uint64_t id, size_t idx, Atom *val);
bool mutstore_vec_push(CettaMutStore *st, uint64_t id, Atom *val, size_t *new_len_out);
bool mutstore_vec_pop(CettaMutStore *st, uint64_t id, Atom **val_out);
bool mutstore_vec_reset(CettaMutStore *st, uint64_t id, Atom *const *items, size_t len);

/* Keyed containers.  `entry_at` reads the entry at a position, in insertion
 * order, from 0 up to the extent `raw` answers (cap_len); a removed entry's
 * position is a hole until the positions close up, and entry_at answers false
 * there; `raw` answers the extent and the number of entries (live).  A
 * put of a held key keeps its original key and its place.  `version`
 * changes with every write. */
bool mutstore_omap_new(CettaMutStore *st, uint64_t *id_out);
bool mutstore_omap_len(const CettaMutStore *st, uint64_t id, size_t *len_out);
bool mutstore_omap_raw(const CettaMutStore *st, uint64_t id, size_t *cap_len_out, size_t *live_out);
bool mutstore_omap_entry_at(const CettaMutStore *st, uint64_t id, size_t idx,
                            Atom **key_out, Atom **orig_out, Atom **val_out);
bool mutstore_omap_get(const CettaMutStore *st, uint64_t id, Atom *key, Atom **val_out);
bool mutstore_omap_get_orig(const CettaMutStore *st, uint64_t id, Atom *key, Atom **orig_out);
bool mutstore_omap_put(CettaMutStore *st, uint64_t id, Atom *key, Atom *orig, Atom *val);
bool mutstore_omap_del(CettaMutStore *st, uint64_t id, Atom *key, bool *removed_out);
bool mutstore_omap_pop_last(CettaMutStore *st, uint64_t id, Atom **orig_out, Atom **val_out);
bool mutstore_omap_clear(CettaMutStore *st, uint64_t id);
uint64_t mutstore_omap_version(const CettaMutStore *st, uint64_t id);
/* The version of a keyed container, a dict or a record: it changes with every
 * write; 0 when ID is neither. */
uint64_t mutstore_keyed_version(const CettaMutStore *st, uint64_t id);
bool mutstore_omap_get_cached(CettaMutStore *st, uint64_t id, Atom *str_key,
                              MutReadCache *cache, Atom **val_out);
bool mutstore_omap_put_cached(CettaMutStore *st, uint64_t id, Atom *str_key, Atom *val,
                              MutAddCache *cache);
bool mutstore_omap_get_i64(const CettaMutStore *st, uint64_t id, int64_t key, Atom **val_out);
bool mutstore_omap_put_i64(CettaMutStore *st, uint64_t id, int64_t key, Atom *val);
/* The positions of the entries whose key is (HEAD ARG1 ...), ascending;
 * the array is the heap's until its next call. */
bool mutstore_omap_bucket_raw(const CettaMutStore *st, uint64_t id, SymbolId head_sym, Atom *arg1,
                              const int32_t **indices_out, size_t *len_out);

/* Records of named fields. */
bool mutstore_rec_new(CettaMutStore *st, uint64_t *id_out);
bool mutstore_rec_get_sym(const CettaMutStore *st, uint64_t id, SymbolId field_sym, Atom **val_out);
bool mutstore_rec_set_sym(CettaMutStore *st, uint64_t id, SymbolId field_sym, Atom *val);
bool mutstore_rec_del_sym(CettaMutStore *st, uint64_t id, SymbolId field_sym, bool *removed_out);
/* A field read and written by a site's cache over the record's shape, as the dicts' are. */
bool mutstore_rec_get_sym_cached(CettaMutStore *st, uint64_t id, SymbolId field_sym,
                                 MutReadCache *cache, Atom **val_out);
bool mutstore_rec_set_sym_cached(CettaMutStore *st, uint64_t id, SymbolId field_sym, Atom *val,
                                 MutAddCache *cache);

/* Watched keyed containers: once watched, every write to the container moves the store's watch
 * epoch.  A reader that keeps a result valid while some containers keep their versions watches them
 * and keeps the epoch it saw: while the epoch is the same, none of them was written. */
void mutstore_watch(CettaMutStore *st, uint64_t id);
uint64_t mutstore_watch_epoch(const CettaMutStore *st);

/* Cells. */
bool mutstore_cell_new(CettaMutStore *st, Atom *initial, uint64_t *id_out);
bool mutstore_cell_get(const CettaMutStore *st, uint64_t id, Atom **val_out);
bool mutstore_cell_set(CettaMutStore *st, uint64_t id, Atom *val);

/* The collector: a mark and sweep from the roots, `extra_root_ids` and
 * `extra_root_atoms`; an expression (HEAD id ...) with HEAD among
 * `ref_heads` and a non-negative integer id marks object `id`, and so does
 * a record field among `ref_rec_fields` whose value is one.  Reclaimed slots
 * are reused. */
size_t mutstore_live_objects(const CettaMutStore *st);
size_t mutstore_gc_collect_ex(CettaMutStore *st,
                              const uint64_t *extra_root_ids, size_t n_extra_ids,
                              Atom *const *extra_root_atoms, size_t n_extra_atoms,
                              const SymbolId *ref_heads, size_t n_ref_heads,
                              const SymbolId *ref_rec_fields, size_t n_ref_rec_fields);

/* The heap as atoms, in DST:
 *   (heap NEXT-ID ((NAME VALUE) ...) (OBJECT ...))
 * an OBJECT one of (ID vec (ITEM ...)), (ID omap ((KEY ORIGINAL VALUE) ...)),
 * (ID rec ((FIELD VALUE) ...)), (ID cell (VALUE)), ascending by id, each
 * container's atoms in their order: what a reader that keeps its heap in
 * spaces builds it from.  NULL when memory runs out. */
Atom *mutstore_atoms(Arena *dst, CettaMutStore *st);

/* The binary snapshot (CMST v1): the atoms as a DAG, the roots, the
 * objects; a keyed container as its entries in order; then, when the heap
 * has lazy roots, their section: their names and values, and the atoms only
 * they hold, which a loaded heap builds when one of them is first wanted. */
bool mutstore_save_file(const CettaMutStore *st, const char *path, char *err, size_t err_cap);
CettaMutStore *mutstore_load_file(const char *path, char *err, size_t err_cap);

#endif /* CETTA_MUTSTORE_H */
