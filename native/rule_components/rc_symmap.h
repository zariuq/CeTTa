/* rc_symmap.h - finite maps keyed by interned byte strings, represented as open-addressed
 * hash tables updated in place, for a sort declared (rep SORT symmap NIL NODE).
 *
 * Contract.  The module's maps are balanced binary search trees (AA-trees) with constructors
 * NIL and NODE level key val left right, ordered by the key sort's byte order (rc_bytes_cmp);
 * its rules for lookup (sm.get) and insert/update (sm.put) implement finite maps Key -> Val.
 * The hash table refines them modulo map extensionality through the balanced BST read-back
 * (keys sorted strictly ascending by rc_bytes_cmp, levels strictly decreasing toward leaves):
 *   rc_symmap_empty()               the empty map (no slot array until its first insert);
 *   rc_symmap_get(m, k, none, some) SOME(v) when k is mapped to v, else NONE;
 *   rc_symmap_put(m, k, v)          inserts or replaces k -> v in place and bumps version.
 * A map value is a tagged immediate holding (SYMMAP_TAG_BIT | version << 20 | id); id 0 is
 * the empty map.  Only a map's current version is accepted: an operation on an older version
 * stops the run as a refinement violation, never a silent difference.  Stored heap values are
 * roots of the copying collector (rc_symmap_roots via rc_extra_roots_hook); unreachable map
 * pool slots can be reclaimed between steps by rc_symmap_sweep.
 * Label: proved for the model (HOLLight/RuleModuleSymMap.lean: symmapEmpty_refines,
 * symmapGet_refines, symmapPut_refines) for modules whose map rules are AA-tree get/put;
 * trusted: this hash-table code is the model NSymMap; checked at run time: no map value is
 * used after its update.
 */
#ifndef RC_SYMMAP_H
#define RC_SYMMAP_H

#include "../rule_runtime/rc_rt.h"
#include "rc_bytes.h"

void rc_symmap_init(uint16_t nil_ctor, uint16_t node_ctor);
uint16_t rc_symmap_nil_ctor(void);
uint16_t rc_symmap_node_ctor(void);
T *rc_symmap_empty(void);
RC_COLD bool rc_symmap_lookup(T *m, T *k, T **val_out);
RC_COLD T *rc_symmap_put(T *m, T *k, T *v);
void rc_symmap_reset(void);
void rc_symmap_roots(int major, T *(*evac)(T *x));
size_t rc_symmap_active(void);
void rc_symmap_sweep(T *const *roots, size_t nroots, size_t (*extra_mark)(void (*mark)(T *)));
void rc_symmap_stats(uint64_t *maps, uint64_t *entries);
bool rc_symmap_tree_equiv(T *a, T *b);

/* views: a map is a native hash-table immediate or, as rules build it, module data */
uint16_t rc_symmap_tag(T *x);
T *rc_symmap_kid(T *x, int i);
T *rc_symmap_readback(T *x);
static inline uint16_t RC_TAG_symmap(T *x) { return RC_IS_HEAP(x) ? x->tag : rc_symmap_tag(x); }
static inline T *RC_KID_symmap(T *x, int i) { return RC_IS_HEAP(x) ? x->k[i] : rc_symmap_kid(x, i); }
static inline T *RC_NUL_symmap(uint16_t c) { (void)c; return rc_symmap_empty(); }
static inline T *RC_MK5_symmap(uint16_t c, T *lv, T *k, T *v, T *l, T *r) { return rc_mk5(c, lv, k, v, l, r); }
#define RC_READBACK_symmap(x) rc_symmap_readback(x)

#endif
