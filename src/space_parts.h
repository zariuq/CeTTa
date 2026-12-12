#ifndef CETTA_SPACE_PARTS_H
#define CETTA_SPACE_PARTS_H

#include "space.h"
#include "term_parts.h"

/* Addresses in a space: an occurrence and a path into its atom
 * (term_parts.h, whose ports these paths follow: an expression's elements
 * after its head).  An occurrence is named by its logical position among
 * the space's own atoms, as space_get_atom_id_at64 reads it, which holds
 * until the space's next removal.
 *
 * Nothing here is MeTTa-visible, and nothing here admits a write for a
 * dialect: what add-atom or remove-atom would refuse (a sealed head, a
 * static atom) the caller asks first. */

/* ── Publishing an edit ─────────────────────────────────────────────────────
 * The occurrence at POSITION comes to hold its atom's version with the COUNT
 * edits made, as one write of S (space_replace_occurrence): the batch is
 * checked and built first, and a batch refused (*PART_OUT says why) or an
 * occurrence that no longer holds EXPECTED changes nothing.  Every other
 * occurrence keeps its atom and its position, an equal copy of the edited
 * atom included: copies share the term, and only this occurrence is given
 * the new one.  *VERSION_OUT, when not NULL, is the term the occurrence
 * holds after a successful write.  *MADE_OUT, when not NULL, is what the
 * write did with the version where the space moved the occurrence
 * (SPACE_REPLACE_MOVED, a take of the occurrence and a make of the
 * version): added it (SPACE_MAKE_ADDS), added nothing, the space holding it
 * or an alpha-variant of it already (SPACE_MAKE_HOLDS), or put it in the
 * place of the atom that held its key (SPACE_MAKE_DISPLACES, a map's
 * replace); SPACE_MAKE_ADDS after any other answer.  An undo of the write
 * takes back exactly that. */
SpaceReplaceResult space_edit_occurrence(Space *s, CettaIndex position,
                                         AtomId expected,
                                         const CettaPartEdit *edits,
                                         size_t count,
                                         CettaPartStatus *part_out,
                                         AtomId *version_out,
                                         SpaceMake *made_out);

/* ── Containment ────────────────────────────────────────────────────────────
 * The occurrences of S that reach the node PART through parts: those whose
 * atom is PART or holds it at some path (MeTTapedia ContainmentIndex
 * `containing_exact`).  A path follows ports, so a term that is only the
 * head of an expression is not held by it.  Their positions, ascending, in
 * a fresh array the caller frees (NULL when there are none), and their
 * number.  False when memory ran out.
 *
 * The answer is by identity of interned terms, and exact.  It reads through
 * an index of the space, built by the first query and kept with the space:
 * for each node an occurrence's atom reaches, the expressions holding it
 * directly.  The index reads the imported prefix's occurrences too, for
 * reads of parts (space_parts_candidates), and leaves them out here.  A
 * query walks from PART toward the atoms, visiting each ancestor once
 * however many paths there are, and never enumerates a path.
 * Only parts a path may enter are entered (term_parts.h): an atom holding an
 * opaque value is one node, and so is a carrier.
 *
 * No add, removal or replacement tends the index, so a space never asked
 * pays nothing.  A query brings it up to the space as it stands: the links
 * between terms are facts of the term universe, which no write of the space
 * changes, so they are kept and only extended by the atoms the index has not
 * met; the occurrences' positions are read again when the space has changed
 * (after appends alone, only the new occurrences are read).  A collection of
 * the term universe, which may give an id to another term, builds the index
 * again.  CETTA_SPACE_CONTAINMENT_REFERENCE=1 builds it again at every
 * change of the space instead: the reference the tests compare with, and
 * the alternative the choice was measured against. */
bool space_containing(Space *s, AtomId part, CettaIndex **positions_out,
                      CettaCount *count_out);

/* The occurrences that reach any node EQUALITY holds equal to PART.  Where
 * EQUALITY->identity says identity decides equality with PART, this is
 * space_containing.  Otherwise the nodes sharing PART's key are compared
 * with it by EQUALITY->equal: under HE an occurrence holding 1.0 contains
 * 1, and nothing contains a NaN or an opaque value, which HE holds equal to
 * nothing.  The key is term_equality.h's, kept per node once such a query
 * is asked: a leaf's is the equality's own, an expression's the fold of its
 * head's and its port children's keys, so that equal terms share it
 * whatever they share of structure.  Two opaque values share a key and are
 * two nodes: only `equal` relates them. */
bool space_containing_equal(Space *s, const CettaTermEquality *equality,
                            AtomId part, CettaIndex **positions_out,
                            CettaCount *count_out);

/* The occurrences of S a read of parts may meet (transform_core.h, parts),
 * for a pattern every part it meets is, or holds, the node KEY (HEADED
 * false), or is an expression headed by the term KEY (HEADED true): those
 * that reach KEY, or an expression headed by KEY, and those that reach a
 * node the index does not enter, an atom kept whole or a carrier, whose
 * parts a match may meet by what the index does not know.  KEY
 * CETTA_ATOM_ID_NONE names a term no stored atom holds.  By identity of
 * interned terms, so a caller asks it only for a key the dialect's
 * equality holds equal to itself alone.  The occurrences of the imported
 * prefix are among them, as every read reads them.  Their logical
 * positions ascending; false when memory ran out. */
bool space_parts_candidates(Space *s, AtomId key, bool headed,
                            CettaIndex **positions_out, CettaCount *count_out);

/* What the space's containment index holds, for measurement: zeros while
 * the space keeps none. */
typedef struct {
    uint64_t nodes;       /* terms reached from the occurrences' atoms */
    uint64_t links;       /* distinct pairs of a term and an expression holding it */
    uint64_t occurrences; /* occurrences whose positions are kept */
    uint64_t bytes;       /* memory held */
    uint64_t builds;      /* times it was built from nothing */
    uint64_t extensions;  /* queries that only extended it */
    uint64_t position_reads; /* occurrences read for their positions, in all */
} SpaceContainmentInfo;
void space_containment_info(const Space *s, SpaceContainmentInfo *info);

#endif
