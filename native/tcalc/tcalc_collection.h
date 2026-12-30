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
/* Whether such a collection in this term has an unknown, or with `bound` a name
 * or a bound index: then an instance of the term can need another form. */
TcDecision tc_open_collection(const TcTerms *terms, const ProgramView *program, TcTerm term, bool bound,
                              uint64_t *remaining);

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
 * already visible as ordinary ports and the root are visited separately. */
TcDecision tc_collection_cut_next(TcTerms *terms, TcCollectionSearch *search, TcTerm subject,
                                  const TcCollectionLaw *law, bool witness, uint32_t spelling, TcCollectionCut *cut,
                                  uint64_t *remaining);
TcDecision tc_collection_cut_at(TcTerms *terms, TcTerm subject, const TcCollectionLaw *law,
                                TcTerm selection, uint32_t spelling, TcCollectionCut *cut,
                                  uint64_t *remaining);

/* A conservative structural fact over an immutable graph of proof operands.
 * The caller owns the returned array, indexed by term id. */
uint8_t *tc_carrier_free_terms(const TcTerms *terms);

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
/* The field's possible alignments before considering the residual width. */
typedef enum { TC_FIXED_MEMBER, TC_MEMBER_GROUP, TC_NESTED_MEMBER } TcMemberMode;
TcMemberMode tc_member_mode(const TcTerms *terms, const ProgramView *program,
                            TcTerm field, const TcCollectionLaw *law);

bool tc_sort_terms(const TcTerms *terms, TcTerm *items, uint32_t count);

#endif
