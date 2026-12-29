#ifndef CETTA_TERM_BLOCKS_H
#define CETTA_TERM_BLOCKS_H

#include "atom.h"
#include "prepared_pure_native.h"
#include "term_constructors.h"
#include "../native/mam/cetta_mam_blocks.h"

/* Closed scalar leaves use the compiled machine's words verbatim.
 * A sequence borrows the symbol table of its owning term domain. Numeric
 * identifiers with a resource lease must keep their original atoms. */
static inline bool cetta_term_block_word(const Atom *a, uint64_t *out) {
    if (!a || (a->flags & (ATOM_FLAG_HAS_IDENTITY_GROUNDED |
                           ATOM_FLAG_HAS_THREAD_LOCAL_RESOURCE | ATOM_FLAG_HE_EVALUATED)))
        return false;
    if (atom_is_plain_integer(a))
        return ppn_word_from_int(a->ground.ival, out);
    if (a->kind == ATOM_SYMBOL && atom_symbol_current_id(a) != SYMBOL_ID_NONE) {
        *out = ppn_word_from_symbol(atom_symbol_current_id(a));
        return true;
    }
    return false;
}

static inline Atom *cetta_term_block_atom(Arena *pool, uint64_t word) {
    if (ppn_word_is_int(word))
        return atom_int(pool, ppn_word_int(word));
    if (ppn_word_is_symbol(word))
        return atom_symbol_canonical(ppn_word_symbol(word));
    return NULL;
}

static inline void *cetta_term_block_alloc(void *owner, size_t bytes) {
    return arena_try_alloc(owner, bytes);
}

/* A published sequence belongs to one term domain. A receiver can
 * retain an independently pinned sequence or copy an inline one.
 * The old arena stays alive until that transfer succeeds. */
typedef struct CettaTermBlocks {
    CettaMamPlace first;
    size_t length;
    uint32_t arena_id;
    bool pinned;
} CettaTermBlocks;

/* A true result with no output leaves the ordinary representation in
 * charge. A false result means allocation failed. */
bool cetta_term_blocks_store(Arena *, CettaTermConstructors, const Atom *,
                             const CettaTermBlocks **out);
const CettaTermBlocks *cetta_term_blocks_copy(Arena *, const CettaTermBlocks *);

/* Materialize spans from the end. Each step prepends a single block
 * to the receiver's tail using the receiver's allocation policy. */
typedef Atom *(*CettaTermBlockStep)(void *, CettaMamPlace, Atom *);
Atom *cetta_term_blocks_fold(Arena *scratch, CettaMamPlace first, Atom *tail,
                             CettaTermBlockStep step, void *context);

/* Reconstruct an immutable spine with the receiving language's constructors. */
Atom *cetta_term_blocks_list(Arena *pool, Arena *scratch, CettaTermConstructors,
                              CettaMamPlace first, Atom *tail);

/* A closed answer fitting one block, in the expression format of the
 * shared register machine. A declined shape leaves the chain unchanged.
 * The blocks and their symbol table must outlive the reader. */
typedef enum {
    CETTA_BLOCK_DECLINED, CETTA_BLOCK_SAVED, CETTA_BLOCK_REFUSED
} CettaBlockResult;
CettaBlockResult cetta_term_block_save(Arena *, const Atom *, CettaMamPlace *chain);
/* Read one answer in a fresh arena, preserving its internal sharing. */
Atom *cetta_term_block_restore(Arena *, CettaMamPlace);

#endif
