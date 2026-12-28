#ifndef CETTA_LEAN_ARITHMETIC_H
#define CETTA_LEAN_ARITHMETIC_H

#include "lean_kernel.h"
#include "big_integer.h"

enum { NONE, PRED, ADD, SUB, MUL, POW, SHL, BEQ, BLE, DIV, MOD, SHR, LAND, LOR, XOR,
       LOG2, GCD, MOD_CORE, NAT_OPS };

bool lean_power_nonzero(LeanKernel *, LeanTerm, LeanTerm);
const char *lean_blocked_nat(LeanKernel *, LeanTerm, LeanTerm);

static inline uint32_t lean_arithmetic_arity(unsigned op) {
    return op == PRED || op == LOG2 ? 1u : 2u;
}

/* For these operations the value at (a, 0) is a. Permission to demand
 * the first argument grants no reduction without its own evidence. */
static inline bool lean_right_unit_zero(unsigned op) {
    return op == ADD || op == SUB || op == SHL || op == SHR || op == LOR ||
           op == XOR || op == MOD || op == MOD_CORE || op == GCD;
}

static inline bool lean_zero_numeral(LeanKernel *k, LeanTerm x) {
    return x == mono(k, k->nat_zero) || (tag(k, x) == L_NAT && first(k, x) == small(k, 0));
}

bool lean_naturals_installed(LeanKernel *);
bool lean_strings_installed(LeanKernel *);

/* Witnesses for a decreasing recursion over a pair of naturals. Consumers
 * still have to check the open equations at these terms. */
typedef struct {
    LeanTerm cond, eager, lt, eq, decision, initial, decrease, loop;
} LeanNatLoop;

bool lean_bitwise_witness(LeanKernel *, const LeanDecl *, LeanNatLoop *);
bool lean_gcd_witness(LeanKernel *, const LeanDecl *, LeanNatLoop *);
bool lean_logarithm_witness(LeanKernel *, const LeanDecl *, LeanTerm *choice, LeanTerm *loop);
bool lean_decode_nat(LeanKernel *, LeanTerm, CettaBigInteger *);
LeanTerm lean_encode_nat(LeanKernel *, const CettaBigInteger *);
bool lean_compute_nat(LeanKernel *, unsigned, LeanTerm, const CettaBigInteger *, const CettaBigInteger *,
                      CettaBigInteger *, LeanTerm *);
#endif
