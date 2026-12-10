#ifndef CETTA_RANKED_COMPARISON_PROVIDER_V1_H
#define CETTA_RANKED_COMPARISON_PROVIDER_V1_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* A synchronous observation borrows a stable read view. Cursors and their
 * strings stay valid until observe returns. The caller retains the view and
 * its dispatch authority. The provider can propose evidence for replay. */
typedef struct {
    const void *object;
    uint32_t coordinate;
} CettaRankedTermV1;

typedef enum {
    CETTA_RANKED_CONSTRUCTOR_V1,
    CETTA_RANKED_BOUND_V1,
    CETTA_RANKED_NAME_V1,
    CETTA_RANKED_INDEX_V1,
} CettaRankedShapeV1;

typedef struct {
    CettaRankedShapeV1 shape;
    const char *sort;
    const char *label;
    size_t length;
    size_t arity;
    uint64_t ordinal;
} CettaRankedNodeV1;

typedef enum {
    CETTA_RANKED_FOUND_V1,
    CETTA_RANKED_FOLDED_V1,
    CETTA_RANKED_READ_UNAVAILABLE_V1,
} CettaRankedLookupV1;

typedef struct {
    const void *context;
    bool (*describe)(const void *, CettaRankedTermV1, CettaRankedNodeV1 *);
    bool (*child)(const void *, CettaRankedTermV1, size_t, CettaRankedTermV1 *);
    CettaRankedLookupV1 (*definition)(const void *, const char *head, size_t length,
                                      uint64_t name, uint64_t *rank, CettaRankedTermV1 *);
    bool (*interrupted)(const void *);
} CettaRankedViewV1;

typedef enum {
    CETTA_RANKED_READY_V1,
    CETTA_RANKED_EXHAUSTED_V1,
    CETTA_RANKED_UNAVAILABLE_V1,
    CETTA_RANKED_WRONG_LAYOUT_V1,
    CETTA_RANKED_RESOURCE_V1,
} CettaRankedStatusV1;

typedef struct {
    bool equal;
    char *trace;
    size_t length;
} CettaRankedObservationV1;

typedef struct {
    uint32_t abi_version;
    CettaRankedStatusV1 (*observe)(const CettaRankedViewV1 *, const char *sort,
        CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work,
        CettaRankedObservationV1 *out);
    void (*release)(void *);
} CettaRankedComparisonProviderV1;

typedef const CettaRankedComparisonProviderV1 *(*CettaRankedComparisonEntryV1)(void);

typedef struct {
    CettaRankedObservationV1 observation;
    uint64_t work_used;
} CettaRankedObservationV2;

/* The measured entry reports consumed work for every outcome. The caller
 * can then reuse one allowance across several observations. */
typedef struct {
    uint32_t abi_version;
    CettaRankedStatusV1 (*observe)(const CettaRankedViewV1 *, const char *sort,
        CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work,
        bool include_trace, CettaRankedObservationV2 *out);
    void (*release)(void *);
} CettaRankedComparisonProviderV2;

typedef const CettaRankedComparisonProviderV2 *(*CettaRankedComparisonEntryV2)(void);

typedef enum {
    CETTA_RANKED_HEAD_BETA_V1,
    CETTA_RANKED_HEAD_TYPE_BETA_V1,
    CETTA_RANKED_HEAD_UNFOLD_V1,
} CettaRankedHeadRuleV1;

typedef struct {
    CettaRankedHeadRuleV1 rule;
    size_t spine_depth;
    uint64_t name, rank;
} CettaRankedHeadStepV1;

/* A forward head receipt contains each ordered application-spine firing.
 * One callback borrows the complete receipt and can replay it immediately
 * in the receiving theory. The meter includes preparation of the receipt. */
typedef bool (*CettaRankedHeadReceiveV1)(void *, const CettaRankedHeadStepV1 *,
                                       size_t count, uint64_t work_used);

typedef struct {
    uint32_t abi_version;
    CettaRankedStatusV1 (*observe)(const CettaRankedViewV1 *, const char *sort,
        CettaRankedTermV1 source, uint64_t work, CettaRankedHeadReceiveV1 receive,
        void *receiver, uint64_t *work_used);
} CettaRankedHeadProviderV1;

typedef const CettaRankedHeadProviderV1 *(*CettaRankedHeadEntryV1)(void);

typedef enum {
    CETTA_RANKED_NO_BINDER_V1,
    CETTA_RANKED_TERM_BINDER_V1,
    CETTA_RANKED_TYPE_BINDER_V1,
} CettaRankedBinderV1;

typedef enum {
    CETTA_RANKED_CONVERSION_HEAD_V1,
    CETTA_RANKED_CONVERSION_FIELD_V1,
    CETTA_RANKED_CONVERSION_FUNCTION_V1,
    CETTA_RANKED_CONVERSION_ETA_V1,
    CETTA_RANKED_CONVERSION_RETURN_V1,
} CettaRankedConversionOpV1;

typedef struct {
    CettaRankedConversionOpV1 op;
    union {
        struct { CettaRankedHeadStepV1 step; bool right; } head;
        struct { size_t slot; CettaRankedBinderV1 binder; } field;
        struct { CettaRankedBinderV1 binder; bool right; } eta;
        size_t return_count;
    } action;
} CettaRankedConversionStepV1;

/* A positive observation proposes operations on two scoped roots. Field,
 * function and eta enter the same position of both roots. A head firing
 * acts on one side. The receiver checks the firings and final equality
 * against its own roots, scope and declarations. The array stays borrowed
 * through the callback. Its checks preserve the borrowed input view until
 * observe returns. */
typedef bool (*CettaRankedConversionReceiveV1)(void *, const CettaRankedConversionStepV1 *,
                                             size_t count, uint64_t work_used);

typedef struct {
    uint32_t abi_version;
    CettaRankedStatusV1 (*observe)(const CettaRankedViewV1 *, const char *sort,
        CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work,
        CettaRankedConversionReceiveV1 receive, void *receiver,
        bool *equal, uint64_t *work_used);
} CettaRankedConversionProviderV1;

typedef const CettaRankedConversionProviderV1 *(*CettaRankedConversionEntryV1)(void);

/* A host names its physical child slots by constructor-local port names.
 * The port gives the child sort and, for a body, the sort bound there.
 * These names and slots stay fixed throughout the borrowed observation. */
typedef struct {
    size_t slot;
    const char *sort;
    const char *binder_sort;
} CettaRankedPortV1;

typedef bool (*CettaRankedPortLookupV1)(const void *context, const char *sort,
    const char *constructor, const char *port, CettaRankedPortV1 *out);

typedef struct {
    CettaRankedViewV1 storage;
    CettaRankedPortLookupV1 port;
} CettaRankedNamedViewV1;

/* One named interface for the three observations. Conversion field steps
 * use receiving slots. Spines follow the semantic function port. A provider
 * with no head or conversion projection leaves those methods null. */
typedef struct {
    uint32_t abi_version;
    CettaRankedStatusV1 (*compare)(const CettaRankedNamedViewV1 *, const char *sort,
        CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work,
        bool include_trace, CettaRankedObservationV2 *out);
    CettaRankedStatusV1 (*head)(const CettaRankedNamedViewV1 *, const char *sort,
        CettaRankedTermV1 source, uint64_t work, CettaRankedHeadReceiveV1 receive,
        void *receiver, uint64_t *work_used);
    CettaRankedStatusV1 (*conversion)(const CettaRankedNamedViewV1 *, const char *sort,
        CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work,
        CettaRankedConversionReceiveV1 receive, void *receiver,
        bool *equal, uint64_t *work_used);
    void (*release)(void *);
} CettaRankedNamedProviderV1;

typedef const CettaRankedNamedProviderV1 *(*CettaRankedNamedEntryV1)(void);

/* Work in this callback is cumulative producer work. A declining consumer
 * receives no further steps. The projection still determines its own
 * terminal status and reports the total producer work on return. */
typedef bool (*CettaRankedStreamStepV1)(void *, CettaRankedConversionStepV1, uint64_t work);

typedef struct {
    void *state;
    uint64_t search_work;
    CettaRankedStatusV1 (*visit)(void *state, CettaRankedStreamStepV1, void *receiver,
                                 uint64_t *work_used);
} CettaRankedStreamV1;

/* The stream is borrowed only during receive. Visit it once. A null step
 * callback measures and validates projection without using its evidence.
 * Head evidence uses forward head instructions from the same alphabet. */
typedef bool (*CettaRankedStreamReceiveV1)(void *, const CettaRankedStreamV1 *);

typedef struct {
    uint32_t abi_version;
    CettaRankedStatusV1 (*head)(const CettaRankedNamedViewV1 *, const char *sort,
        CettaRankedTermV1 source, uint64_t work, CettaRankedStreamReceiveV1 receive,
        void *receiver, uint64_t *work_used);
    CettaRankedStatusV1 (*conversion)(const CettaRankedNamedViewV1 *, const char *sort,
        CettaRankedTermV1 left, CettaRankedTermV1 right, uint64_t work,
        CettaRankedStreamReceiveV1 receive, void *receiver, bool *equal, uint64_t *work_used);
} CettaRankedStreamProviderV1;

typedef const CettaRankedStreamProviderV1 *(*CettaRankedStreamEntryV1)(void);

#endif
