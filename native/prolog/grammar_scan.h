#ifndef CETTA_PROLOG_GRAMMAR_SCAN_H
#define CETTA_PROLOG_GRAMMAR_SCAN_H

#include "activation.h"
#include "regular_span_dfa_v1.h"
#include "native/unicode_class_v1.h"

/* A grammar may consult only definitions already tracked by the
 * prepared caller. Primitive operations have a separate dependency. */
typedef const Pred *PlGrammarRead(void *, const Code *, bool primitive);

typedef struct {
    UnicodeV1Set scalars;
    RSDFAV1AsciiTransitionIndex ascii;
} PlGrammarIndex;

const UnicodeV1Set *pl_character_set(Name);
/* On success the index takes the caller's scalar set. */
bool pl_grammar_index(UnicodeV1Set *, PlGrammarIndex *);
void pl_free_grammar_index(PlGrammarIndex *);
static inline bool pl_grammar_accepts(const PlGrammarIndex *index, uint32_t c) {
    return c < RSDFA_V1_ASCII_CARDINALITY ? index->ascii.targets[c] == 0
                                           : unicode_v1_set_contains(&index->scalars, c);
}
bool pl_grammar_repeat(Pl *, const Pred *, PlGrammarRead *, void *, PlGrammarIndex *);
Atom *pl_grammar_suffix(Pl *, const PlGrammarIndex *, Atom *, size_t *);
bool pl_grammar_group(Pl *, const Pred *, const Pred *, PlGrammarRead *, void *,
                      unsigned *, unsigned *);

typedef struct PlGrammarWord PlGrammarWord;
PlGrammarWord *pl_grammar_word(Pl *, const Pred *, uint32_t results, PlGrammarRead *, void *);
void pl_free_grammar_word(PlGrammarWord *);
int pl_read_grammar_word(Pl *, const PlGrammarWord *, Atom *const *, unsigned,
                         Atom **, unsigned, size_t *);
typedef bool PlGrammarLast(void *, Atom *);
bool pl_grammar_nested(const PlGrammarWord *);
bool pl_read_grammar_group(Pl *, const PlGrammarWord *, Atom *const *, unsigned,
                           Atom **, PlGrammarLast *, void *, size_t *, size_t *);

#endif
