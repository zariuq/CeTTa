#ifndef CETTA_HOL_PHYSICAL_H
#define CETTA_HOL_PHYSICAL_H

#include "hol_graph_store.h"
#include "hol_internal.h"

/* A positive effect carries the private compiled theorem reference into the
   already-reserved public occurrence. Publication itself cannot allocate. */
typedef void (*HolPhysicalPublish)(void *owner, HolRef result);
HolStatus hol_physical_fire(HolKernel *k, HolGraphRule rule, uint32_t pc,
                            const uint32_t *ids, const HolRef *refs, size_t count,
                            HolPhysicalPublish publish, void *owner, bool *matched);

#endif
