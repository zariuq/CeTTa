#ifndef CETTA_TERM_PARTS_H
#define CETTA_TERM_PARTS_H

#include "term_equality.h"
#include "term_universe.h"

/* Parts of stored terms, by address.
 *
 * A stored term is a value.  A part of it is reached by a path: the ports to
 * follow from the term, outermost first.
 *
 * Ports.  An expression's head is its constructor and its other elements
 * are its ports, numbered from 0: in (pair A B) port 0 is A and port 1 is
 * B, and the head `pair` is no port.  This is the numbering of the
 * addressed rule language, whose values keep a constructor's tag outside
 * its children, and of its conformance vectors
 * (tests/support/metagraph_transform_vectors.json), which apply here as
 * they are written.  It is one convention for reading, editing, counting
 * and containment alike: port k of an expression is tu_child's element
 * k + 1, an expression that is its head alone, (f), has no port, and no
 * path names or enters a head, whatever atom the head is.  A head is
 * replaced only with its expression: by an edit that ends at the
 * expression, whose caller builds the replacement.
 *
 * A part is replaced, never removed.  Every edit supplies a replacement, and
 * every version has, at each level of its path, the head and the number of
 * elements the term had: no operation here deletes an element or changes a
 * constructor.
 *
 * Editing a part builds a new version of each expression on the path and
 * shares everything else: one expression is interned per level, the term
 * edited is untouched, and so is every other term that shares its parts.
 * This is the persistent edit of the addressed rule language (MeTTapedia,
 * RuleSyntax/Metagraph: PartPaths `replace_exact`, PersistentParts
 * `copy_exact`, PartPaths `edit_diamond` for a batch).  Replacing an
 * occurrence's atom by its new version in a space is space.h's
 * (space_replace_occurrence).
 *
 * What a path may enter.  A path steps through plain expressions
 * (tu_plain_expr) and stops at anything else:
 *  - a symbol, a variable or a grounded value has no parts;
 *  - an opaque value (a state, a space, a foreign value) and every atom
 *    holding one have no record: the universe keeps such an atom whole, as
 *    its image, and has no id for any part of it;
 *  - a carrier (an expression headed by an internal tag: a list, a cell, a
 *    compound, a partial) is recorded, but its encoding is not its logical
 *    shape, and its own operations address it.
 * Such a part is read and replaced whole, by a path that ends at it; a path
 * that would step into it is refused.
 *
 * Equality.  A path names a port, never a value, and these operations work
 * by the identity of interned terms: an edit replaces what stands at its
 * port, whatever else is equal to it, and no dialect's equality is asked.
 * The questions asked about a term, how many paths reach it here and which
 * occurrences contain it (space_parts.h), come in two forms: by identity,
 * the node itself, and by a dialect's equality (term_equality.h), every
 * node the dialect holds equal to it.  The two agree wherever
 * CettaTermEquality.identity says identity decides equality; where it does
 * not (HE's numbers across kinds, a NaN, an opaque value, a carrier) the
 * dialect's `equal` decides each node.  Two opaque values are two nodes in
 * every form: nothing merges them, and only `equal` can relate them.  The
 * equality's walks read a term as a tree, so their cost on the term asked
 * about is that of its unfolding, whatever it shares.
 *
 * An id returned here is held by nothing.  A caller that keeps one past a
 * safe point of the universe's collection holds it (term_universe_hold) or
 * brackets its use (term_universe_collection_inhibit_enter). */

typedef struct {
    const CettaExprIndex *ports;
    size_t length;
} CettaPartPath;

typedef enum {
    CETTA_PART_OK = 0,
    /* The path does not exist: a port past an expression's last, a step
     * into a symbol, a variable or a grounded value, or an id that names no
     * term (an edit given no replacement among them). */
    CETTA_PART_ABSENT,
    /* The path steps into a part the universe keeps whole (an opaque value
     * or an atom holding one, a carrier), or the edit would make one: a
     * replacement without a record below the root, or one that turns an
     * expression on the path into a carrier. */
    CETTA_PART_WHOLE,
    /* A batch holds two write paths of which one begins the other. */
    CETTA_PART_COMPARABLE,
    /* A new version could not be stored: the universe's last error says
     * why, or memory ran out. */
    CETTA_PART_STORAGE,
} CettaPartStatus;

const char *cetta_part_status_name(CettaPartStatus status);

/* Whether neither path begins the other: the two name parts of which
 * neither contains the other (PartPaths `Apart`). */
bool cetta_part_paths_apart(CettaPartPath left, CettaPartPath right);

/* The part of TERM at PATH, in *PART_OUT; the empty path reads TERM itself.
 * Nothing is made or decoded. */
CettaPartStatus cetta_part_at(const TermUniverse *universe, AtomId term,
                              CettaPartPath path, AtomId *part_out);

/* The version of TERM with REPLACEMENT at PATH, in *VERSION_OUT: every
 * expression on the path interned anew, one per level, and every other part
 * shared with TERM, which is untouched.  The empty path answers REPLACEMENT
 * itself.  Nothing is stored on a refusal, but for a version found to turn
 * an expression into a carrier, which no term then holds. */
CettaPartStatus cetta_part_edit(TermUniverse *universe, AtomId term,
                                CettaPartPath path, AtomId replacement,
                                AtomId *version_out);

typedef struct {
    CettaPartPath path;
    AtomId replacement;
} CettaPartEdit;

/* The version of TERM with every edit of the batch made, as one result:
 * each expression on a write path is interned once, however many edits lie
 * below it.  Admitted only when the write paths are apart, each from each
 * other (CETTA_PART_COMPARABLE otherwise, two equal paths included); then
 * the edits commute, and the result does not depend on their order in the
 * batch.  Every path is checked before anything is stored.  An empty batch
 * answers TERM. */
CettaPartStatus cetta_part_edit_batch(TermUniverse *universe, AtomId term,
                                      const CettaPartEdit *edits, size_t count,
                                      AtomId *version_out);

/* A count of paths: saturating, UINT64_MAX with OVERFLOW set once the paths
 * are more than 64 bits count. */
typedef struct {
    uint64_t paths;
    bool overflow;
} CettaPartPathCount;

/* The number of paths from TERM to the node PART, by the recurrence over the
 * shared structure (MeTTapedia PathMultiplicity `counts_equal_paths`): a
 * node that is PART counts one, the empty path; any other counts the sum
 * over its ports, a child held at several ports counted at each.  Each
 * node is visited once, so a diamond of depth 40, whose leaf 2^40 paths
 * reach, is counted in 40 steps.  Only parts a path may enter are entered,
 * and no head is.  False when memory ran out. */
bool cetta_part_path_count(const TermUniverse *universe, AtomId term,
                           AtomId part, CettaPartPathCount *count_out);

/* The same count for every node EQUALITY holds equal to PART.  Where
 * EQUALITY->identity says identity decides equality with PART this is
 * cetta_part_path_count; otherwise each node visited is compared with PART
 * by EQUALITY->equal: under HE a path to 1.0 counts for 1, and a NaN or an
 * opaque value, which HE holds equal to nothing, counts no path, not even
 * the empty one at itself. */
bool cetta_part_path_count_equal(const TermUniverse *universe,
                                 const CettaTermEquality *equality,
                                 AtomId term, AtomId part,
                                 CettaPartPathCount *count_out);

/* Whether a path may step into the node NODE, a plain expression, and then
 * its header and the number of its ports: its elements after the head.
 * The traversal the counts and the containment index share. */
bool cetta_part_node_ports(const TermUniverse *universe, AtomId node,
                           const CettaTermHdr **header_out,
                           CettaExprLen *ports_out);

/* The child of the expression HEADER records at PORT. */
static inline AtomId cetta_part_port_child(const TermUniverse *universe,
                                           const CettaTermHdr *header,
                                           CettaExprIndex port) {
    return tu_child_from_header(universe, header, port + 1u);
}

#endif
