#ifndef CETTA_TCALC_COLLECTION_H
#define CETTA_TCALC_COLLECTION_H

#include "tcalc_core.h"
#include "tcalc_records.h"

typedef struct {
    size_t index, count;
} TcCollectionChoice;

typedef struct {
    TcCollectionChoice *choice;
    size_t length, capacity;
    bool advance;
    bool needs_formation;
    uint32_t source_names, view_names; /* occurrence labels before and after the current choice */
    TcTerm selection;  /* optional exact branch sequence for replay */
    TcTerm description; /* original member positions for the selection reader */
    TcTerm pattern; /* original pattern of a premise before binding its inputs */
    TcTerm source_sort; /* expected sort when the selected subject itself binds */
    bool by_value;      /* a part of the pattern without unknowns is one value */
    /* Earlier ports of a suspended join own the choices before base.
     * length counts this port only. capacity counts the whole allocation. */
    size_t base;
} TcCollectionSearch;
typedef struct {
    TcTerm part, frame, selection;
    uint32_t item; /* position of part among the untouched members of frame */
    uint32_t part_names, frame_names;
} TcCollectionCut;

/* Can a positional comparison account for the collection structure of
 * both patterns? A negative answer keeps the search for instances open. */
TcDecision tc_positional_patterns(const TcTerms *terms, const ProgramView *program, TcTerm first,
                                   TcTerm second, uint64_t *remaining);

/* Whether the form of this collection depends on its members, by their order,
 * a unit, a flattened member or a remainder. That of a term that begins with a
 * tag depends on an unknown in the sort of the tag. */
bool tc_collection_has_form(const TcTerms *terms, const ProgramView *program, TcTerm value);
/* Only a mismatch of rigid constructors proves that two loose terms
 * cannot unify. Applications and value laws may change the head. */
bool tc_rigid_clash(const TcTerms *terms, const ProgramView *program, TcTerm a, TcTerm b);
/* The constructor or literal that survives every instantiation of
 * this position. Zero leaves the entire subterm to the matcher. */
TcTerm tc_rigid_head(const TcTerms *terms, const ProgramView *program, TcTerm term);
/* Whether such a collection in this term has an unknown, or with `bound` a name
 * or a bound index: then an instance of the term can need another form. */
TcDecision tc_open_collection(const TcTerms *terms, const ProgramView *program, TcTerm term, bool bound,
                              uint64_t *remaining);
/* Closed members also admit permutations in a bag or a set. */
TcDecision tc_collection_pattern(const TcTerms *terms, const ProgramView *program, TcTerm term);

/* A pure choice of views of a ground subject. Pattern children select in
 * order. A bag consumes a selected occurrence, a set may retain it, and a
 * vector consumes a prefix. A rest observes the residual carrier. The
 * ordinary scoped matcher decides every complete view. */
TcDecision tc_collection_next(TcTerms *terms, TcCollectionSearch *search, TcTerm pattern,
                              TcTerm subject, const ProgramView *program, const TcSortEntry *opened, size_t openings,
                              TcTerm *view, uint64_t *remaining);
/* One attempted alignment. On a decline a nonempty choice trail can
 * still have alternatives. The caller retains the trail across visits. */
TcDecision tc_collection_try(TcTerms *terms, TcCollectionSearch *search, TcTerm pattern,
                             TcTerm subject, const ProgramView *program, const TcSortEntry *opened, size_t openings,
                             TcTerm *view, uint64_t *remaining);
/* The successive decisions of a pattern, including choices between
 * equal occurrences. Determined positions take no space. */
TcTerm tc_collection_choices(TcTerms *terms, const TcCollectionSearch *search);
void tc_collection_search_free(TcCollectionSearch *search);
TcCollectionKind tc_builtin_collection_kind(const TcTerms *terms, TcTerm head);
/* Whether a pattern takes exactly one member of this carrier: neither
 * none of them nor a group. */
bool tc_selects_one(const TcTerms *terms, const ProgramView *program, TcTerm pattern, const TcCollectionLaw *law);
const TcCollectionLaw *tc_collection_law(const TcCollectionLaw *laws, size_t count, TcTerm head);

/* A flattening carrier's context may focus on a subcollection. The parts
 * already visible as ordinary ports and the root are visited separately.
 * Of a bag or a set the cuts have LEAST to MOST members. */
typedef struct { uint32_t least, most; } TcCutSize;
TcDecision tc_collection_cut_next(TcTerms *terms, TcCollectionSearch *search, TcTerm subject,
                                  const TcCollectionLaw *law, TcCutSize size, bool witness, uint32_t spelling,
                                  TcCollectionCut *cut, uint64_t *remaining);
TcDecision tc_collection_cut_at(TcTerms *terms, TcTerm subject, const TcCollectionLaw *law,
                                TcTerm selection, uint32_t spelling, TcCollectionCut *cut,
                                  uint64_t *remaining);

/* Apply the presentation's value laws throughout a term. In a made term a
 * rest splices a value of the same carrier. Sort sets only after their
 * members have been instantiated. */
TcDecision tc_normalize_presented(TcTerms *terms, TcTerm input, bool splice,
                                  const ProgramView *program, TcTerm *value, uint32_t *spelling, uint64_t *remaining);
TcDecision tc_normalize_value(TcTerms *terms, TcTerm input, bool splice,
                              const ProgramView *program, TcTerm *value, uint64_t *remaining);

/* The same decomposition supplies assembly and the image of a match. */
typedef struct { uint32_t count; bool splice; } TcMemberSpan;
TcMemberSpan tc_member_span(const TcTerms *terms, const TcCollectionLaw *law, TcTerm child);
/* The field's possible alignments before considering the residual width.
 * An optional field takes one member, or none where it is the unit. */
typedef enum { TC_FIXED_MEMBER, TC_OPTIONAL_MEMBER, TC_MEMBER_GROUP, TC_NESTED_MEMBER } TcMemberMode;
TcMemberMode tc_member_mode(const TcTerms *terms, const ProgramView *program,
                            TcTerm field, const TcCollectionLaw *law);

bool tc_sort_terms(const TcTerms *terms, TcTerm *items, uint32_t count);

/* Internal helpers exported for incremental contextual evaluation. */
bool tc_collection_rest_term(const TcTerms *terms, TcTerm term);
bool tc_collection_firm_head(const TcTerms *terms, const ProgramView *program, TcTerm head);
TcTerm tc_collection_pack(TcTerms *terms, const TcTerm *items, uint32_t width,
                          const TcCollectionLaw *law);
TcSpelling tc_collection_assembly_names(TcTerms *terms, const ProgramView *program,
                                        TcTerm from, TcSpelling style, TcTerm to);

/* Apply a local delta to a canonical bag or set carrier in O(n + nt + nm)
 * without re-sorting the full carrier. `taken[0..nt-1]` and `made[0..nm-1]`
 * are sorted in tc_term_order. For bags, containment with multiplicity is
 * enforced strictly (returns 0 if any entry of `taken` has no matching copy
 * in `parent`). Vectors must use tc_collection_apply_vec_splice with exact
 * (index, len) coordinates. */
TcTerm tc_collection_apply_delta(TcTerms *terms, TcTerm parent, const TcCollectionLaw *law,
                                 const TcTerm *taken, uint32_t nt,
                                 const TcTerm *made, uint32_t nm);

/* Apply a positional slice edit to a canonical vector carrier in O(n + nr),
 * opening `repl[0..nr-1]` under `law` and packing via unit/singleton rules. */
TcTerm tc_collection_apply_vec_splice(TcTerms *terms, TcTerm parent, const TcCollectionLaw *law,
                                      uint32_t index, uint32_t len,
                                      const TcTerm *repl, uint32_t nr);

#endif
