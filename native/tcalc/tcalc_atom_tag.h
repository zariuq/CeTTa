#ifndef CETTA_TCALC_ATOM_TAG_H
#define CETTA_TCALC_ATOM_TAG_H

#include "atom.h"
#include "tcalc_binder.h"

/* Stable private constructors shared by Space and module values.
 * A builder instruction or an ordinary symbol has no such tag. */
static inline bool tc_atom_tag(int64_t operation, CettaInternalTag *tag) {
    switch (operation) {
    case TC_BINDER_LAMBDA: *tag = CETTA_INTERNAL_TAG_TCALC_LAMBDA; return true;
    case TC_BINDER_INDEX: *tag = CETTA_INTERNAL_TAG_TCALC_BOUND; return true;
    case TC_BINDER_NAME: *tag = CETTA_INTERNAL_TAG_TCALC_NAME; return true;
    case TC_BINDER_APPLY: *tag = CETTA_INTERNAL_TAG_TCALC_APPLY; return true;
    case TC_BINDER_QUOTE: *tag = CETTA_INTERNAL_TAG_TCALC_QUOTE; return true;
    case TC_BINDER_DROP: *tag = CETTA_INTERNAL_TAG_TCALC_DROP; return true;
    default: return false;
    }
}

#endif
