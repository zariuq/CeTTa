#ifndef CETTA_INTEGER_LAWS_H
#define CETTA_INTEGER_LAWS_H

#include "integer_set.h"

/* Laws about unknown integers. The propagator of a law reads the sets of
 * values that the unknowns have left and proposes smaller ones. It writes
 * nothing. It belongs to its law by two halves: it takes no value that occurs
 * in a solution, and once every unknown has one value it tells whether the
 * law holds. So it can be asked in any order, and left out for a while.
 * One look does a bounded amount of work. It can end before the law rests, so
 * its own changes have to bring it another turn. */

typedef enum {
    CETTA_EQUAL,
    CETTA_DIFFERENT,
    CETTA_UP_TO,
    CETTA_BELOW,
    CETTA_FROM,
    CETTA_ABOVE,
} CettaRelation;
typedef enum {
    CETTA_TIMES,
    CETTA_POWER,
    CETTA_LEAST,
    CETTA_GREATEST,
    CETTA_ABSOLUTE,
    CETTA_QUOTIENT, /* rounded towards zero, and the remainder with it */
    CETTA_REMAINDER,
    CETTA_FLOORED, /* rounded down, and the remainder with it */
    CETTA_MODULO,
    CETTA_BITS_AND,
    CETTA_BITS_OR,
    CETTA_BITS_XOR,
    CETTA_SHIFT_LEFT,
    CETTA_SHIFT_RIGHT,
    CETTA_HIGHEST_BIT,
    CETTA_LOWEST_BIT,
    CETTA_BIT_COUNT,
} CettaOperation;
typedef enum { CETTA_LAW_SUM, CETTA_LAW_OPERATION, CETTA_LAW_DISTINCT, CETTA_LAW_TABLE, CETTA_LAW_FORMULA } CettaLawKind;
/* What a sum looks at: the ends of sets, or their gaps as well. */
enum { CETTA_ENDS, CETTA_GAPS };
/* How distinct arguments are told apart: a value that one of them has got is no
 * value of another, or each value that is left occurs in some choice of
 * different values for all. */
enum { CETTA_ONE_BY_ONE, CETTA_TOGETHER };
/* Whether each value that an unknown of a table has left is known to have a row. */
enum { CETTA_ANY_VALUES, CETTA_VALUES_WITH_ROWS };

/* The unknowns of a law have the places 0 to COUNT-1, each its own.
 * SUM: the constant and each unknown times its factor add up to something that
 * is in the relation to 0, which is one of the first three. OPERATION tells what
 * it looks at.
 * The others have WIDTH arguments. Each of them is an unknown, by its place, or
 * the number of the same position.
 * OPERATION: X op Y is in the relation to Z. An operation of one argument has the
 * number 0 for Y.
 * DISTINCT: no two arguments are equal. OPERATION tells how much it sees.
 * TABLE: the arguments are one of ROWS rows, whose numbers follow those of the
 * arguments. OPERATION tells whether it has been looked at.
 * FORMULA: the TERM is true. See integer_formulas.c. */
#define CETTA_NO_PLACE SIZE_MAX
typedef struct {
    uint8_t kind, relation, operation;
    size_t count, width, rows;
    CettaEnd constant;
    const CettaEnd *numbers; /* the factors by place, or the numbers among the arguments */
    const size_t *places;    /* of the arguments */
    Atom *term;
} CettaLaw;

typedef enum {
    CETTA_LAW_RESTS,   /* it can have more to say when something changes */
    CETTA_LAW_HOLDS,   /* whatever the unknowns turn out to be */
    CETTA_LAW_FAILS,   /* there is no solution */
    CETTA_LAW_BECOMES, /* the law INSTEAD says the same by now */
    CETTA_LAW_JOINS,   /* it says that the two unknowns SAME are one */
} CettaLawSays;
/* What a relation between two expressions says: LAWS about VARIABLES, some of
 * them new. All of these are integers, also those that no law mentions. */
typedef struct {
    CettaLaw law;
    size_t *over; /* the index of the variable at each place */
} CettaLawOver;
typedef struct {
    VarId id;
    Atom *atom;
    bool made; /* for the reading */
} CettaLawVariable;
typedef struct {
    CettaLawOver *laws;
    size_t count, room;
    CettaLawVariable *variables;
    size_t variable_count, variable_room;
} CettaReading;
/* One look at a law. KNOWN has a set for each place, and none is empty. The
 * propagator puts a smaller one in its place. The unknown I of the law INSTEAD
 * is the one that had the place FROM[I]. A formula becomes the laws MORE: their
 * first variables are its unknowns, and the others are new. */
typedef struct {
    CettaIntegers *n;
    const CettaLaw *law;
    const CettaIntegerSet **known;
    CettaLaw instead;
    size_t *from, same[2];
    CettaReading more;
} CettaLawTurn;
CettaLawSays cetta_law_look(CettaLawTurn *);
/* A look for its own sake. If the law becomes another one, that one has a look as
 * well, until there is a last one. */
CettaLawSays cetta_law_look_through(CettaLawTurn *);
/* The changes of an unknown at which a look can give something new, in the
 * terms of delay_service.h. */
unsigned cetta_law_views(const CettaLaw *, size_t place);
bool cetta_law_copy(CettaIntegers *, const CettaLaw *, CettaLaw *);
/* The same law about those unknowns that have several values left. The place I in
 * OUT was FROM[I], for which there is room for all places. */
bool cetta_law_fold(CettaIntegers *, const CettaLaw *, const CettaIntegerSet *const *known, CettaLaw *out,
                    size_t *from);
/* A law that is no formula as a row of integers, to be kept with a list of its
 * unknowns, and back: false if no law about COUNT unknowns has this row. */
size_t cetta_law_size(const CettaLaw *);
void cetta_law_to_numbers(const CettaLaw *, CettaEnd *);
bool cetta_law_from_numbers(CettaIntegers *, const CettaEnd *, size_t size, size_t count, CettaLaw *);
/* The unknown at each place I is the one at the place SAME[I], which is the first
 * one that it has. One that cancels in a sum is no unknown of the result. The
 * place I there was FROM[I], for which there is room for all places. */
bool cetta_law_unite(CettaIntegers *, const CettaLaw *, const size_t *same, CettaLaw *, size_t *from);

/* ---- As terms ---- */

/* How a language has its terms. */
typedef struct {
    void *context;
    /* What the term stands for at present: a variable, an integer, or its name
     * followed by its arguments. NULL: each term stands for itself. */
    Atom *(*open)(void *context, Atom *);
    Atom *(*fresh)(void *context);
    Atom *(*compound)(void *context, const char *name, Atom *const *args, size_t);
    Atom *(*list)(void *context, Atom *const *items, size_t); /* for distinct arguments and tables */
    bool marked; /* a variable in an expression is written #(X) */
    /* Whether a variable can be read without a mark. NULL: each of them can. */
    bool (*bare)(void *context, Atom *variable);
} CettaLawTerms;
static inline Atom *cetta_term_open(const CettaLawTerms *terms, Atom *a) {
    return terms && terms->open ? terms->open(terms->context, a) : a;
}

typedef enum {
    CETTA_READ,
    CETTA_READ_NO_RELATION,
    CETTA_READ_NO_EXPRESSION, /* the culprit is no expression */
    CETTA_READ_NO_INTEGER,    /* the culprit is marked as a number and is none */
    CETTA_READ_NO_MARK,       /* the culprit is a variable that needs one */
    CETTA_READ_NO_RANGE,      /* the culprit is no range */
    CETTA_READ_NO_FORMULA,    /* the culprit is no formula */
    CETTA_READ_NO_MEMORY,
} CettaReadSays;
bool cetta_law_relation(const char *name, CettaRelation *);
CettaReadSays cetta_law_read(CettaIntegers *, const CettaLawTerms *, CettaRelation, Atom *left,
                             Atom *right, CettaReading *, Atom **culprit);
/* One more law, whose unknowns are the variables OVER. False: no memory. */
bool cetta_reading_add(CettaIntegers *, CettaReading *, const CettaLaw *, size_t *over);
/* Whether what was read holds for the values that its variables can have. Where an
 * operation has no value it does not hold. KNOWN has a set for each variable that
 * was not made for the reading, and gets one for the others. */
typedef enum { CETTA_NEVER = -1, CETTA_OPEN, CETTA_ALWAYS } CettaVerdict;
CettaVerdict cetta_reading_verdict(CettaIntegers *, const CettaReading *, const CettaIntegerSet **known,
                                   bool *partial);
/* The law as a relation again. What is known already is in it as a number. NAMES
 * has a variable for each place. NULL: no memory. */
Atom *cetta_law_write(CettaIntegers *, const CettaLawTerms *, const CettaLaw *,
                      const CettaIntegerSet *const *known, Atom *const *names);

/* A formula of the connectives #\, #/\, #\/, #==>, #<==, #<==> over relations,
 * X in RANGE, 0, 1 and variables that are one of these. */
CettaReadSays cetta_formula_read(CettaIntegers *, const CettaLawTerms *, Atom *, CettaReading *, Atom **culprit);
/* For the functions above: a look, the term for other places or VALUES where TO
 * has none, and the term as the language has it. */
CettaLawSays cetta_formula_look(CettaLawTurn *);
Atom *cetta_formula_moved(CettaIntegers *, Atom *term, const size_t *to, const CettaEnd *values);
Atom *cetta_formula_write(CettaIntegers *, const CettaLawTerms *, const CettaLaw *,
                          const CettaIntegerSet *const *known, Atom *const *names);

/* A set as the range A..B \/ C, and back. The culprit is no range. */
Atom *cetta_set_write(CettaIntegers *, const CettaLawTerms *, const CettaIntegerSet *);
CettaReadSays cetta_set_read(CettaIntegers *, const CettaLawTerms *, Atom *, const CettaIntegerSet **,
                             Atom **culprit);

#endif
