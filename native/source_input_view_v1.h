#ifndef CETTA_SOURCE_INPUT_VIEW_V1_H
#define CETTA_SOURCE_INPUT_VIEW_V1_H
#include "src/atom.h"
#include "source_execution_provider_v2.h"
struct CettaLibraryContext;
Atom *cetta_source_input_view_dispatch_v1(struct CettaLibraryContext *,Arena *,Atom *,Atom **,uint32_t);
void *cetta_source_input_view_retain_v1(struct CettaLibraryContext *, Atom *owner);
void cetta_source_input_view_release_v1(void *capture);
/* Open projections hold the capture until close. Their callbacks deliver
 * provisional values and witnesses until the cursor reports DONE. */
extern const CettaSourceInputPortV1 cetta_source_input_port_v1;
extern const CettaSourceInputPortV2 cetta_source_input_port_v2;
#endif
