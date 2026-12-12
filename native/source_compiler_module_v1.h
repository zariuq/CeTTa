#ifndef CETTA_SOURCE_COMPILER_MODULE_V1_H
#define CETTA_SOURCE_COMPILER_MODULE_V1_H
#include "src/atom.h"
#include "ranked_comparison_provider_v1.h"
struct CettaLibraryContext;
Atom *cetta_source_compiler_dispatch_v1(struct CettaLibraryContext *, Arena *, Atom *, Atom **, uint32_t);
/* A native guest can borrow the observation entry of an owned compiler
 * image for one synchronous call. The text compiler ABI stays pure. */
const CettaRankedComparisonProviderV1 *cetta_source_compiler_ranked_comparison_v1(
    struct CettaLibraryContext *, Atom *owner);
const CettaRankedComparisonProviderV2 *cetta_source_compiler_ranked_comparison_v2(
    struct CettaLibraryContext *, Atom *owner);
const CettaRankedNamedProviderV1 *cetta_source_compiler_ranked_named_v1(
    struct CettaLibraryContext *, Atom *owner);
const CettaRankedStreamProviderV1 *cetta_source_compiler_ranked_stream_v1(
    struct CettaLibraryContext *, Atom *owner);
const CettaRankedHeadProviderV1 *cetta_source_compiler_ranked_head_v1(
    struct CettaLibraryContext *, Atom *owner);
const CettaRankedConversionProviderV1 *cetta_source_compiler_ranked_conversion_v1(
    struct CettaLibraryContext *, Atom *owner);
#endif
