#ifndef CETTA_SOURCE_REGION_MODULE_V1_H
#define CETTA_SOURCE_REGION_MODULE_V1_H
#include "src/library.h"
/* Interactive submissions for declaration readers. Framed input permits
 * an explicit :begin ... :end block and cancellation between lines. */
Atom *cetta_read_submission_v1(Arena *, bool raw_enabled, bool framed, bool balanced);
Atom *cetta_source_region_dispatch_v1(CettaLibraryContext *,Arena *,Atom *,Atom **,uint32_t);
#endif
