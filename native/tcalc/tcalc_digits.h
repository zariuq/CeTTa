#ifndef CETTA_TCALC_DIGITS_H
#define CETTA_TCALC_DIGITS_H

#include "tcalc_core.h"

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

/* Natural numbers in a table of terms.
 *
 * A program that computes with natural numbers can write them in binary digits with three constructors: zero, twice a
 * number, and twice a number and one. Six is then (Even (Odd (Odd Zero))), and a number of n digits is a term of n
 * lists, one inside the other. A table that has been told the constructors keeps such a term as one entry with its
 * digits in machine words.
 *
 * It stays the same term for everybody who looks at it: a list of the constructor of its last digit and of its half,
 * the number without that digit. The half has an entry of its own from the moment somebody looks at it (tc_item), and
 * numbers that begin with the same digits keep these digits once. So a number can be made and taken apart digit by
 * digit at the cost of a list each time, and it can also be made at once from its words, where none of its parts
 * exists as a term.
 *
 * A number here is a closed term of the two constructors around zero whose innermost one is the odd one. (Even Zero),
 * or a digit in front of a variable, is an ordinary term. So every term still has one entry, and two terms are equal
 * if they have the same entry. */

/* Tells the table the constructors: `zero` is a name, or a list of one name that is a string, and `even` and `odd` are
 * the names at the heads of the other lists. Terms that the table has already become numbers as well and stay the
 * terms they were. False if these cannot be the constructors of numbers, or without memory. A table keeps to the first
 * ones that it is told: what is written with others stays an ordinary term. */
bool tc_digits_declare(TcTerms *, TcTerm zero, TcTerm even, TcTerm odd);

/* Zero, even and odd. False if the table has been told no constructors. */
bool tc_digits_constructors(const TcTerms *, TcTerm constructor[3]);

/* Whether numbers are written with this name: it is at the head of their digits, or it is that of zero. */
bool tc_digits_name(const TcTerms *, TcTerm);

/* Whether the term can stand in the number. It does if it is the number, zero, or what some of the highest digits
 * write, and the answer is true for each of the names as well. */
bool tc_digits_hold(const TcTerms *, TcTerm number, TcTerm);

/* How many digits the term has as a number: none for zero. False if it is neither zero nor a number. */
bool tc_digits_count(const TcTerms *, TcTerm, size_t *count);

/* The value of a number of n digits, in the (n + 63) / 64 words from the lowest on. */
void tc_digits_read(const TcTerms *, TcTerm number, uint64_t *words);

/* The term with the value of these words, the lowest first. Zero without memory, and in a table without constructors. */
TcTerm tc_digits_term(TcTerms *, const uint64_t *words, size_t count);

/* What tc_term_order and tc_print say of numbers. They read the words, and make no term. */
int tc_digits_order(const TcTerms *, TcTerm, TcTerm);
void tc_digits_print(const TcTerms *, TcTerm number, FILE *);

#endif
