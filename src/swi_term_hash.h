#ifndef CETTA_SWI_TERM_HASH_H
#define CETTA_SWI_TERM_HASH_H
#include "atom.h"

/* The public SWI term_hash values used by Prolog and PeTTa. The two
 * observations differ: /2 folds completed subterms, /4 streams a
 * depth-limited sequence of constructors. These are unrelated to
 * CeTTa's internal indexes. */
#define CETTA_SWI_HASH_SEED UINT32_C(0x1a3be34a)
#define CETTA_SWI_TAGGED_MAX ((INT64_C(1) << 55) - 1)
bool cetta_swi_name_hash(const char *text, size_t length, uint32_t *out);
bool cetta_swi_fold_atom(const char *text, size_t length, uint32_t *h);
void cetta_swi_fold_word(uint64_t word, uint32_t *h);
void cetta_swi_fold_hash(uint32_t child, uint32_t *h);
bool cetta_swi_fold_value(Atom *value, bool bounded, uint32_t *h);
#endif
