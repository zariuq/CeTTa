#ifndef CETTA_SOURCE_EXECUTION_PROVIDER_V2_H
#define CETTA_SOURCE_EXECUTION_PROVIDER_V2_H

#include "source_execution_provider_v1.h"

typedef struct {
    uint64_t instance_id;
    uint64_t prefix_epoch;
    uint64_t ceiling;
} CettaSourcePrefixV2;

typedef bool (*CettaSourceWitnessV2)(void *, const CettaSourceScalarV1 *, size_t,
    const uint64_t *, size_t);

typedef struct {
    const CettaSourceInputPortV1 *base;
    bool (*prefix)(void *capture, CettaSourcePrefixV2 *);
    bool (*visit_suffix)(void *capture, CettaSourcePrefixV2 before,
        const char *const *heads, size_t count, CettaSourceFactV1 visit, void *receiver);
    void *(*open_delta)(void *capture, CettaSourcePrefixV2 before,
        const CettaSourcePatternV1 *patterns, size_t count,
        const uint32_t *variables, size_t width);
    CettaSourceExecutionStatusV1 (*advance_witnesses)(void *projection, uint64_t budget,
        CettaSourceWitnessV2 visit, void *receiver, uint64_t *used);
} CettaSourceInputPortV2;

/* Optional companion for a provider that can reuse completed input reads.
 * The session belongs to one open compiler handle. Its runs can overlap.
 * An invocation holds the compiler and capture through completion. Its
 * close, advance and reply operations are those of BASE. */
typedef struct {
    uint32_t abi_version;
    const CettaSourceExecutionV1 *base;
    void *(*create_session)(void);
    void (*close_session)(void *);
    CettaSourceExecutionStatusV1 (*start)(void *session, const char *wire, size_t length,
        const char *separator, const CettaSourceInputPortV2 *, void *capture, void **run);
} CettaSourceExecutionV2;

typedef const CettaSourceExecutionV2 *(*CettaSourceExecutionEntryV2)(void);

#endif
