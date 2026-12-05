#ifndef CETTA_TCALC_GUEST_SESSION_H
#define CETTA_TCALC_GUEST_SESSION_H

#include "atom.h"
#include "tc_guest.h"

struct MgTheory;
struct MgThm;

/* Seals identify the issuing guest session. A bare integer is never a
   theorem, context or syntax operand. */
Atom *tcalc_guest_call(Arena *arena, const char *operation, Atom **args, uint32_t count);

/* The theory capsule supplies the authority. A successful export transfers one
   retained reference to the caller. */
Atom *tcalc_guest_attach_mg(Arena *arena, struct MgTheory *theory);
Atom *tcalc_guest_cite_mg(Arena *arena, Atom *session, struct MgThm *theorem);
TcGuestStatus tcalc_guest_export_mg(Atom *proof, struct MgThm **theorem);

#endif
