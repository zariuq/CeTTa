#ifndef CETTA_TERM_EQUALITY_H
#define CETTA_TERM_EQUALITY_H

#include "term_universe.h"

#include <string.h>

/* A dialect's equality, as the kernel asks it: when two terms are the same
 * atom, which choosing an occurrence, counting copies, merging a set store
 * and keying an index all rest on.  It is the equivalence the Lean frame
 * carries (CMR/Step/Frames.lean), which a region may choose for itself
 * (RS/RegionalEquality.lean).  Three operations, on interned terms:
 *
 *   equal     whether two terms are equal;
 *   identity  whether identity decides equality with a term: where it says
 *             yes for T, equal(T, U) holds exactly when T and U are one id
 *             (HE and PeTTa: a term of symbols, variables, booleans and
 *             strings alone; tcalc: every term);
 *   key       a key every term equal to T shares, or a refusal (false), in
 *             which case an index offers every atom and `equal` decides.
 *
 * An index keeps the law of FirstOrderIndex.lean: a shared key may invite a
 * comparison, never erase a match.  Variables are terms like any other here:
 * a variable is equal to itself alone.  Equality up to renaming lies above
 * this interface, and the key serves it too, since every variable keys
 * alike.
 *
 * The instances:
 *   HE     numbers by value across representations (1 equals 1.0, 0.0
 *          equals -0.0, 1/2 equals 0.5 outside he-compat), and a NaN equals
 *          nothing; an opaque value (a state, a space, ...) is never equal,
 *          not even to itself, as the stored-atom matcher has it
 *          (match_stored_grounded_equal): such values are never recorded,
 *          so the term level never identifies two of them;
 *   PeTTa  as atom_eq compares PeTTa's atoms: numbers only within a kind,
 *          floats by their bits (0.0 and -0.0 differ, a NaN is itself);
 *          True and true are one atom, since the reader spells both `true`;
 *   tcalc  identity of hash-consed terms.
 *
 * Each operation has a second form on an atom not interned, for callers
 * that hold atoms (transform's footprints, the SLG evaluator's answers): it
 * answers what the first answers for the atom interned. */

typedef struct CettaTermEquality {
    const char *name;
    /* Whether numbers compare by value across representations (HE): an
     * encoding that keeps a number's representation must then compare its
     * numbers by value, not by identity. */
    bool numbers_by_value;
    bool (*equal)(const TermUniverse *universe, AtomId left, AtomId right);
    bool (*identity)(const TermUniverse *universe, AtomId term);
    bool (*key)(const TermUniverse *universe, AtomId term, uint64_t *key);
    /* The same, on atoms. */
    bool (*equal_atoms)(const Atom *left, const Atom *right);
    bool (*key_atom)(const Atom *atom, uint64_t *key);
} CettaTermEquality;

extern const CettaTermEquality cetta_term_equality_he;
extern const CettaTermEquality cetta_term_equality_petta;
extern const CettaTermEquality cetta_term_equality_tcalc;

/* The equality of a language: HE's for HE, PeTTa's for PeTTa, and tcalc's
 * otherwise. */
const CettaTermEquality *cetta_term_equality_of(CettaLanguageId language);

/* A borrowed family numbered in order of first appearance, for finite
 * algorithms that take dense indices. A zero initialiser selects the
 * existing atom_eq/atom_hash pair. Otherwise use the given equality
 * throughout. A refused key falls back to comparisons. */
typedef struct {
    const CettaTermEquality *equality;
    Atom **items;
    uint32_t len, cap;
    uint32_t *slots;
    uint32_t slot_cap;
    bool scan;
} CettaAtomOrdinals;

int32_t cetta_atom_find(const CettaAtomOrdinals *table, Atom *a); /* -1 if absent */
int32_t cetta_atom_intern(CettaAtomOrdinals *table, Atom *a); /* -1 on refusal */
void cetta_atom_ordinals_free(CettaAtomOrdinals *table);

/* ── The key ───────────────────────────────────────────────────────────────
 * One structural key serves every instance: equal terms share it under each
 * dialect's equality, since each relates only terms of one shape, and the key
 * reads a number by its value as a double (cetta_number_value_double: equal
 * numbers of any kinds give one double; the two zeros and every NaN folded),
 * every variable alike, and an opaque value by its kind.  Below a fixed depth
 * every subterm keys alike, which equal terms, being of one shape, reach
 * together.  Inline, for callers on a hot path (transform's footprints). */

#define CETTA_TERM_KEY_DEPTH 64u
#define CETTA_TERM_KEY_VARIABLE UINT64_C(0xc4ceb9fe1a85ec53)
#define CETTA_TERM_KEY_DEEP UINT64_C(0x510e527fade682d1)
#define CETTA_TERM_KEY_BOOL UINT64_C(0x3c6ef372fe94f82b)
#define CETTA_TERM_KEY_TAG UINT64_C(0x9b05688c2b3e6c1f)
#define CETTA_TERM_KEY_OPAQUE UINT64_C(0x1f83d9abfb41bd6b)

static inline uint64_t cetta_term_key_number(double value) {
    if (value != value)
        return UINT64_C(0x7ff8000000000001);
    if (value == 0.0)
        value = 0.0;
    uint64_t bits = 0;
    memcpy(&bits, &value, sizeof(bits));
    /* Small whole numbers differ in the upper bits alone, and a table takes
     * its slot from the lower ones. */
    bits = (bits ^ bits >> 32) * UINT64_C(0x9e3779b97f4a7c15);
    return UINT64_C(0x6a09e667f3bcc909) ^ bits ^ bits >> 32;
}

static inline uint64_t cetta_term_key_symbol(SymbolId symbol) {
    return UINT64_C(0xbb67ae8584caa73b) ^ ((uint64_t)symbol * UINT64_C(0xff51afd7ed558ccd));
}

static inline uint64_t cetta_term_key_bytes(const char *bytes, size_t len) {
    uint64_t h = UINT64_C(0xa54ff53a5f1d36f1) ^ len;
    for (size_t i = 0u; i < len; i++)
        h = (h ^ (unsigned char)bytes[i]) * UINT64_C(0x100000001b3);
    return h;
}

static inline uint64_t cetta_term_key_expression(uint64_t len) {
    return UINT64_C(0x2545f4914f6cdd1d) ^ len;
}

static inline uint64_t cetta_term_key_step(uint64_t h, uint64_t child) {
    return (h ^ child) * UINT64_C(0x100000001b3);
}

/* A grounded atom's key: a boolean, a string, a tag, a bigint or rational, an
 * opaque value. */
uint64_t cetta_term_key_grounded(const Atom *atom);

static inline uint64_t cetta_term_key_of_atom_at(const Atom *atom, uint32_t depth) {
    if (depth >= CETTA_TERM_KEY_DEPTH)
        return CETTA_TERM_KEY_DEEP;
    switch (atom->kind) {
    case ATOM_SYMBOL:
        return cetta_term_key_symbol(atom_symbol_current_id(atom));
    case ATOM_VAR:
        return CETTA_TERM_KEY_VARIABLE;
    case ATOM_GROUNDED:
        if (atom->ground.gkind == GV_INT)
            return cetta_term_key_number((double)atom->ground.ival);
        if (atom->ground.gkind == GV_FLOAT)
            return cetta_term_key_number(atom->ground.fval);
        return cetta_term_key_grounded(atom);
    case ATOM_EXPR: {
        uint64_t h = cetta_term_key_expression(atom->expr.len);
        for (CettaExprLen i = 0u; i < atom->expr.len; i++)
            h = cetta_term_key_step(h, cetta_term_key_of_atom_at(atom->expr.elems[i], depth + 1u));
        return h;
    }
    }
    return CETTA_TERM_KEY_DEEP;
}

/* The key every instance gives an atom (each instance's key_atom). */
static inline uint64_t cetta_term_key_of_atom(const Atom *atom) {
    return cetta_term_key_of_atom_at(atom, 0u);
}

#endif
