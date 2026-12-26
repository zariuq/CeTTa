#ifndef CETTA_PETTA_ARITHMETIC_H
#define CETTA_PETTA_ARITHMETIC_H

#include "atom.h"
#include "call_outcome.h"
#include "symbol.h"

#include <stdbool.h>
#include <stdint.h>

/*
 * PeTTa's arithmetic is SWI-Prolog's is/2: metta.pl defines every numeric
 * operation as `R is A op B` behind its arith_arg/1 check.  This module is
 * that evaluator, native: integers widen to big integers instead of
 * overflowing, an exact integer quotient stays an integer, any float
 * operand makes the result a float, a rational operand keeps it exact, and
 * the named constants (pi, e, inf, nan, epsilon, cputime, random_float)
 * evaluate.  Errors are SWI's error(Formal, Context) terms, read as
 * (Error Formal Context) with Formal and Context Prolog compounds (not
 * lists), except arith_arg/1's, which is PeTTa's own
 * (petta_semantics_arithmetic_operand_error):
 *
 *   a string or expression operand   type_error(evaluable, X), context _
 *     of an operation
 *   one that is/2 is called with     type_error(character, X) in is/2
 *     itself and that is not one character, whose code it has
 *   any other symbol                 type_error(evaluable, Name/0) in is/2
 *   an unbound operand               instantiation_error in is/2
 *   a zero divisor                   evaluation_error(zero_divisor) in F/2
 *   a non-integer operand of mod     type_error(integer, X) in mod/2
 *   a NaN, infinite or subnormal     evaluation_error(undefined |
 *     float result                     float_overflow | float_underflow) in is/2
 *
 * SWI's float flags decide the last two rows; PettaArithmeticFlags carries
 * them, with SWI's defaults unless a program changed them in the embedded
 * engine.  "in is/2" is context(system:(is)/2, _) for a call of is/2
 * itself.  metta.pl compiles its operations' arithmetic inline, so for an
 * operation's evaluation the errors listed "in is/2" name the operation's
 * own clause, context(Op/Arity, _) with no module: (+ $x 1) raises
 * instantiation_error in context(+/3, _), as SWI-PeTTa's '+'/3 does.  An
 * evaluable function's own errors keep its context.
 *
 * Which operand's error is raised: arith_arg/1 reads the operands first
 * to last; then is/2 evaluates a function's arguments last to first, so
 * (+ b a) raises a's error, and a comparison its operands first to last,
 * so (< b a) raises b's.
 */

typedef struct {
    /* float_overflow=infinity: an infinite result stands. */
    bool overflow_infinity;
    /* float_zero_div=infinity: X/0.0 is a signed infinity. */
    bool zero_div_infinity;
    /* float_undefined=nan: an undefined result is NaN. */
    bool undefined_nan;
    /* float_underflow=error: a subnormal result raises. */
    bool underflow_error;
    /* prefer_rationals=true: an inexact integer quotient is a rational. */
    bool prefer_rationals;
} PettaArithmeticFlags;

/* The flags in force: the embedded engine's when one runs (a program sets
 * them there with set_prolog_flag/2), else SWI's defaults. */
PettaArithmeticFlags petta_arithmetic_flags(void);

/* Read by petta_arithmetic_flags when the embedded engine is linked. */
bool petta_libpl_arithmetic_flags(PettaArithmeticFlags *flags)
    __attribute__((weak));

/* The clause an evaluation runs in: an operation's, the symbol OP of
 * ARITY, or, with SYMBOL_ID_NONE, is/2 called itself.  The name is read
 * only when an error needs it. */
typedef struct {
    SymbolId op;
    int64_t arity;
} PettaArithmeticClause;

/* Evaluate Function(Args...) as is/2 does, or, with no function, the single
 * operand args[0], in CLAUSE (NULL: is/2 itself).  The functions are those
 * PeTTa's operations use: + - * / mod // ** min max abs sqrt exp log sin
 * cos tan asin acos atan truncate ceil floor round.  *out is the value or
 * the raised error; false only when the arena or the function is unusable. */
bool petta_arithmetic_evaluate(Arena *arena,
                               const PettaArithmeticClause *clause,
                               const char *function,
                               Atom **args, uint32_t nargs,
                               CettaCallOutcome *out);

/* Compare args[0] with args[1] by Relation (< > =< >= =:= =\=), as SWI's
 * arithmetic comparison does, in CLAUSE (NULL: is/2 itself): true or false,
 * or the error evaluating an operand raised. */
bool petta_arithmetic_compare(Arena *arena,
                              const PettaArithmeticClause *clause,
                              const char *relation,
                              Atom **args, CettaCallOutcome *out);

#endif
