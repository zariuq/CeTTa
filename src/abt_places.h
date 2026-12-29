#ifndef CETTA_ABT_PLACES_H
#define CETTA_ABT_PLACES_H

#include "abt.h"
#include "../native/mam/cetta_mam_place.h"

/* Instantiate a binder prefix held by the shared head machine. Inputs
 * are Atom addresses in the caller's context, innermost first. Their
 * lexical frame must outlive the resulting term. */
Atom *abt_instantiate_places(const AbtSignature *signature, Arena *arena,
                             const CettaMamPlace *slots, unsigned count, Atom *term);

#endif
