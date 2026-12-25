#ifndef CETTA_TCALC_NATURAL_H
#define CETTA_TCALC_NATURAL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Arithmetic with natural numbers of any size, without a library.
 *
 * A number is held in words of 64 bits, the lowest first. The last of them is not 0, so zero has none. */
typedef struct {
    uint64_t *word;
    size_t count, room;
} TcNatural;

/* The operations. Digits are binary, and the last digit is that of the ones.
 *
 *   next        a            a + 1
 *   previous    a            a - 1, nothing for zero
 *   sum         a b          a + b
 *   difference  a b          a - b, nothing if b is greater
 *   less        a b          no number: a is less than b, or it is not
 *   product     a b          a b
 *   power       a b          a to the power of b, which is 1 if b is zero
 *   quotient    a b          q and r with a = q b + r and r less than b; zero and a if b is zero
 *   behind      a b          a without its last b digits
 *   residue     a b m        the r that quotient has for a to the power of b, and m
 *   logarithm   a            how many digits a has behind the first one, and zero for zero
 *   digitwise   a b (i j k)  zero where both numbers have the digit zero, i where only b has the digit one, j where only
 *                            a has it, k where both have it */
typedef enum {
    TC_NEXT, TC_PREVIOUS, TC_SUM, TC_DIFFERENCE, TC_LESS, TC_PRODUCT, TC_POWER, TC_QUOTIENT, TC_BEHIND, TC_RESIDUE,
    TC_LOGARITHM, TC_DIGITWISE, TC_NATURAL_OPERATIONS
} TcNaturalOperation;

enum { TC_NATURAL_IN = 3, TC_NATURAL_OUT = 2, TC_NATURAL_WORDS = UINT32_MAX / 64 /* the most that a number can have */ };

/* The name of an operation, how many digits and numbers it is given, and how many numbers it finds. */
typedef struct {
    const char *name;
    unsigned char digits, in, out;
} TcNaturalShape;
extern const TcNaturalShape tc_natural_shape[TC_NATURAL_OPERATIONS];

typedef enum {
    TC_NATURAL_FOUND,
    TC_NATURAL_NOTHING,  /* there are no such numbers */
    TC_NATURAL_LIMIT,    /* the operation was not carried out, since `left` does not suffice */
    TC_NATURAL_TOO_LARGE, /* nor here: a number would have more words than any can have */
    TC_NATURAL_NO_MEMORY  /* nor here: there was no memory for a number */
} TcNaturalAnswer;

/* Carries out an operation. It pays from `left` for the words that it reads and writes, a product for each pair of
 * words that it multiplies, and it does not begin a number for which that does not suffice. The numbers found are
 * written over what `out` holds, which gets more room where they need it, and which is none of the numbers given. */
TcNaturalAnswer tc_natural_compute(TcNaturalOperation, const bool digit[3], const TcNatural in[], TcNatural out[],
                                   uint64_t *left);

/* Room for so many words. What the number was is lost. False for more than a number can have, and without memory. */
bool tc_natural_room(TcNatural *, size_t words);
void tc_natural_free(TcNatural *);

#endif
