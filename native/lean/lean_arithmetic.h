#ifndef CETTA_LEAN_ARITHMETIC_H
#define CETTA_LEAN_ARITHMETIC_H

#include "lean_kernel.h"
#include "big_integer.h"

enum { NONE, PRED, ADD, SUB, MUL, POW, SHL, BEQ, BLE, DIV, MOD, SHR, LAND, LOR, XOR };

bool lean_decode_nat(LeanKernel *, LeanTerm, CettaBigInteger *);
bool lean_compute_nat(LeanKernel *, unsigned, const CettaBigInteger *, const CettaBigInteger *,
                      CettaBigInteger *, LeanTerm *);
#endif
