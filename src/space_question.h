#ifndef CETTA_SPACE_QUESTION_H
#define CETTA_SPACE_QUESTION_H

#include "space.h"
#include "space_match_scan.h"

/* Which atom of a space has this head, this length and these elements?
 *
 * The question names the head and the length, and for each other element a
 * value or nothing.  A reader that takes at most one atom, or only asks if
 * there is one, needs no bindings, no copy of the atom and no choice point:
 * the elements are compared and answered as ids of the space's universe, where
 * equal ground terms have one id.  What ids do not decide is not decided here:
 * an atom with a variable may meet more than it is equal to, and a number may
 * equal one of another kind. */

typedef enum {
    SPACE_ELEMENT_OPEN = 0,   /* any value */
    /* A 64-bit integer or a symbol: a stored element says itself if it is that. */
    SPACE_ELEMENT_INTEGER,
    SPACE_ELEMENT_SYMBOL,
    SPACE_ELEMENT_KNOWN,      /* the value whose id is `id` */
    /* A value that the universe does not hold: no stored element is it. */
    SPACE_ELEMENT_NOWHERE,
} SpaceElementState;

typedef struct {
    SpaceElementState state;
    union {
        int64_t integer;
        SymbolId symbol;
        AtomId id;
    };
    Atom *value;    /* of a KNOWN or a NOWHERE one, for the indexes */
} SpaceElement;

typedef struct {
    SymbolId head;
    uint32_t length;               /* with the head; at least 2 */
    const SpaceElement *elements;  /* elements[0] is not read */
} SpaceQuestion;

/* The longest atom that a question can ask for. */
enum { SPACE_QUESTION_LENGTH = 32u };

typedef enum {
    SPACE_FIT_NO = 0,
    SPACE_FIT_YES,
    /* Ids do not tell. */
    SPACE_FIT_UNDECIDED,
} SpaceFit;

/* What the question leaves open and its asker does not: whether the atom of
 * these elements, which has every known one, fits.  ELEMENTS[0] is not set. */
typedef SpaceFit (*SpaceQuestionFit)(void *context, const TermUniverse *universe,
                                     const AtomId *elements);

typedef enum {
    /* No atom, exactly one, or more than one fits. */
    SPACE_ANSWER_NONE = 0,
    SPACE_ANSWER_ONE,
    SPACE_ANSWER_SEVERAL,
    /* Some atom that may fit takes more than a comparison of ids. */
    SPACE_ANSWER_UNDECIDED,
    /* The space cannot be read this way, or not yet. */
    SPACE_ANSWER_UNREAD,
} SpaceAnswer;

/* Ask SPACE by its relation of the head, by its few occurrences, or by an index
 * that it keeps already.  FIT may be NULL.  The elements of the first atom
 * found are in FOUND, which has room for the question's length.  ANY: one atom
 * is enough, and the answer is NONE or ONE. */
SpaceAnswer space_question_ask(Space *space, const SpaceQuestion *question,
                               bool any, SpaceQuestionFit fit, void *context,
                               AtomId *found);

/* How SPACE answers questions of one shape, which differ in the values of their
 * known elements, for as long as nothing changes the space. */
typedef struct {
    bool reads;        /* space_question_reads */
    uint32_t column;   /* the element whose index is asked first, or 0 */
} SpaceQuestionWay;

SpaceQuestionWay space_question_way(const Space *space, const SpaceQuestion *question);

/* space_question_ask, WAY being that of the question's shape in SPACE as it is. */
SpaceAnswer space_question_ask_by(Space *space, SpaceQuestionWay way,
                                  const SpaceQuestion *question, bool any,
                                  SpaceQuestionFit fit, void *context, AtomId *found);

/* The same question by a scan for PATTERN, whose known parts hold their values,
 * in ORDER.  It reads every space that a scan reads, and what the scan
 * builds for its own use serves space_question_ask later.  ANY: the first
 * atom of that order is the answer. */
SpaceAnswer space_question_scan(Space *space, const SpaceQuestion *question,
                                Atom *pattern, Arena *arena,
                                SpaceMatchScanOrder order, bool any,
                                SpaceQuestionFit fit, void *context,
                                AtomId *found);

/* Build the index that space_question_ask reads for a question of this shape,
 * where the space keeps one. */
void space_question_prepare(Space *space, Atom *pattern);

/* Whether a question can read SPACE: one bag of its own atoms, which no other
 * thread and no waiting rule observes.  A match of another space, and one that
 * somebody has to be told of, is the evaluator's. */
bool space_question_reads(const Space *space);

/* Whether A and B, ids of ground terms, are one value: UNDECIDED where a number
 * faces one of another kind. */
SpaceFit space_question_same(const TermUniverse *universe, AtomId a, AtomId b);

/* The known element whose value is the ground term VALUE, which must stay. */
SpaceElement space_question_element(const TermUniverse *universe, Atom *value);

/* Whether the stored value ID is that of ELEMENT, which is known. */
SpaceFit space_question_is(const TermUniverse *universe, const SpaceElement *element,
                           AtomId id);

#endif
