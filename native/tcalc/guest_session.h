#ifndef CETTA_TCALC_GUEST_SESSION_H
#define CETTA_TCALC_GUEST_SESSION_H

#include "atom.h"

/* Seals identify the issuing guest session. A bare integer is never a
   theorem, context or syntax operand. */
Atom *tcalc_guest_call(Arena *arena, const char *operation, Atom **args, uint32_t count);

#endif
