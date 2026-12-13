#ifndef TC_DK_GUEST_H
#define TC_DK_GUEST_H

#include "tc_guest.h"
#include <stdbool.h>

/* Resolve a Dedukti operation label for dynamically typed frontends. */
bool tcg_dk_operation(const char *label, size_t length, TcGuestAction *action, TcGuestOpcode *opcode);

#endif
