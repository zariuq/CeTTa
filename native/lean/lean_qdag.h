#ifndef CETTA_LEAN_QDAG_H
#define CETTA_LEAN_QDAG_H

/* LEANB v1: an export of Lean as compact binary records, one for each line
 * of the export in JSON and in the same order.
 *
 * The frames with their hashes, the numbers and the references are those of
 * native/mam/cetta_qdag_{frame,bank}.h, with the profile LEANB001, policy 0
 * and no flag. There are three sorts of entries: names, levels and
 * expressions. An entry goes into the lowest free slot of the bank of its
 * sort. A record that mentions it says whether this is the last time, and
 * then the slot is free again. An expression whose only use finds it on top
 * of a stack goes over this stack and needs no reference. So a reader holds
 * only what is still needed. Slot 0 of the names is the anonymous name and
 * slot 0 of the levels is zero; both stay for the whole file.
 *
 * In the table, N, L and E are references to a name, a level and an
 * expression, I is a number, S is a length with as many bytes, and X* is a
 * count with as many X. A letter in brackets is there only if the operation
 * says that the operand is in the bank; otherwise it comes from the stack,
 * the last operand first. An entry goes into the bank if 80 is added to its
 * operation. Names and levels always do.
 *
 *   00                    the end of the records; the stack is empty
 *   01 N S                a name: a component in UTF-8 below a prefix
 *   02 N I                a name: a number below a prefix
 *   03 N                  a level: a parameter
 *   04 L                  its successor
 *   05 L L                the maximum
 *   06 L L                the impredicative maximum
 *   07 I                  a variable
 *   08 L                  a sort
 *   09 N L*               a constant
 *   0A F N [E] [E] [E]    a let with type, value and body; F has 1 for a let
 *                         that does not depend on its value, and 2, 4 and 8
 *                         for operands in the bank
 *   0B S                  a natural number, in decimal digits
 *   0C S                  a string, in UTF-8
 *   0D S                  an array of bytes
 *   0E N S                a name: a number of 2^63 or more below a prefix, in
 *                         decimal digits of which the first is not 0
 *   20 [E] [E]            an application: +4 into the bank, +2 the function
 *                         and +1 the argument from the bank
 *   28 B N [E] [E]        a function: B is the kind of the binder (default,
 *   30 B N [E] [E]        implicit, strict implicit, instance), and a
 *                         product: +4 into the bank, +2 the type and +1 the
 *                         body from the bank
 *   38 N I [E]            a field: +2 into the bank, +1 the value from it
 *   3C 3D 3E 3F           variables 0 and 1 onto the stack, into the bank
 *   40 S S                the format and the release of Lean; the first
 *                         record and only that one
 *   41 F (I) D E N*       a definition: F has 1 for unsafe and 2 for
 *                         partial, 4 for an abbreviation and 8 for a height,
 *                         which then follows
 *   42 F D E N*           a theorem: F is 1 if a constant names it
 *   43 F D E N*           an opaque constant: F is 1 if it is unsafe
 *   44 F D                an axiom, with the same F
 *   45 F D                type, constructor, lift and ind of the quotient
 *   46 I I I              the numbers of families, constructors and
 *                         recursors, which follow:
 *     F (G) I I I D N* N*     a family: F has 1 for unsafe, 2 for recursive
 *                             and 8 for reflexive, or 4 if G says what its
 *                             values may be used for; the numbers of
 *                             parameters, indices and nested families
 *     F I I I D N             a constructor: the numbers of parameters, its
 *                             place, the number of fields; its family
 *     F I I I I D N* R*       a recursor: F has 1 for unsafe and 2 for K;
 *                             the numbers of parameters, indices, motives
 *                             and minor premises; an equation R is N I E
 *
 * D is the name, the parameters N* and the type E of a declaration, E after
 * it the value, and N* the declarations made together with it. 0F to 1F and
 * 47 to 4F are free for later versions. */
#include "lean_record.h"

LeanSource *lean_qdag_open(LeanKernel *, FILE *, const LeanReceiver *);

/* Reads an export in either form and writes PATH in the compact one. The
 * file appears only when it is complete and has been read again with the
 * same result. The number of its records is in k->line. */
bool lean_qdag_convert(LeanKernel *, FILE *input, const char *path);

#endif
