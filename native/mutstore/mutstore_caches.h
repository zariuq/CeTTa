#ifndef CETTA_MUTSTORE_CACHES_H
#define CETTA_MUTSTORE_CACHES_H

#include <stdint.h>

/*
 * The heap's site caches (mutstore.h): what a site that reads or writes a
 * keyed container keeps of the container's shape.  Code that keeps such
 * caches in its own data and asks the heap through another's functions (a
 * lowered module, native/python/generated/py_native_abi_v1.h) needs these
 * and nothing else of the heap's interface.
 */

typedef struct Atom Atom;
struct SpaceMapShape;

/* A read site's cache over a container's shape: while the container keeps
 * the shape it saw, the key is at the slot it found, or (slot -1) absent. */
typedef struct {
    uint32_t store_gen;
    uint32_t shape;
    int32_t slot;
} MutReadCache;

/* A write site's cache: the step its last write took from the shape it saw,
 * `from` (NULL for no key yet).  `to` NULL: the key held at `slot`, its
 * value replaced; else the key appended, the shape becoming `to`, the atom
 * holding `orig`, the key as the heap keeps it. */
typedef struct {
    uint32_t store_gen;
    int32_t slot;
    const struct SpaceMapShape *from;
    const struct SpaceMapShape *to;
    Atom *orig;
} MutAddCache;

#endif /* CETTA_MUTSTORE_CACHES_H */
