#ifndef CETTA_TCALC_GUEST_MANIFEST_H
#define CETTA_TCALC_GUEST_MANIFEST_H

#include "tc_guest.h"

/* A host configures the initial theory, independently of any MeTTa terms.
   The provider receives exactly the bytes whose hashes were checked. */
TcGuestStatus tcalc_guest_open_native(const TcGuestProvider *provider, const char *profile, void **owner);

#endif
