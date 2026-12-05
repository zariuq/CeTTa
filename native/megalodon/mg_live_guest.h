#ifndef CETTA_MEGALODON_LIVE_GUEST_H
#define CETTA_MEGALODON_LIVE_GUEST_H

#include "mg_session.h"
#include "native/tcalc/tc_guest.h"

/* Attach to the caller's live theory. The owner serializes all access to a
   guest, including import/export and close. These functions acquire the
   theory lock themselves; call them outside it. A successful export gives
   the caller a retained reference to the original checked theorem. */
const TcGuestProvider *mg_live_guest_provider(void);
TcGuestStatus mg_live_guest_open(MgTheory *theory, void **owner);
TcGuestStatus mg_live_guest_import(void *owner, MgThm *theorem, uint32_t *id);
TcGuestStatus mg_live_guest_export(void *owner, uint32_t id, MgThm **theorem);

#endif
