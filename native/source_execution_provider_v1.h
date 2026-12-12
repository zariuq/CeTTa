#ifndef CETTA_SOURCE_EXECUTION_PROVIDER_V1_H
#define CETTA_SOURCE_EXECUTION_PROVIDER_V1_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

typedef enum {
    CETTA_SOURCE_STRING_V1,
    CETTA_SOURCE_INTEGER_V1,
} CettaSourceScalarKindV1;

typedef struct {
    CettaSourceScalarKindV1 kind;
    const char *bytes;
    size_t length;
    int64_t integer;
} CettaSourceScalarV1;

typedef struct {
    bool variable;
    uint32_t slot;
    CettaSourceScalarV1 literal;
} CettaSourceFieldV1;

typedef struct {
    const char *head;
    const CettaSourceFieldV1 *fields;
    size_t width;
    const uint64_t *columns;
    size_t column_count;
} CettaSourcePatternV1;

typedef bool (*CettaSourceFactV1)(void *, size_t, const CettaSourceScalarV1 *, size_t);
typedef bool (*CettaSourceBindingV1)(void *, const CettaSourceScalarV1 *, size_t);

typedef enum {
    CETTA_SOURCE_PAUSED_V1,
    CETTA_SOURCE_DONE_V1,
    CETTA_SOURCE_DECLINED_V1,
    CETTA_SOURCE_UNAVAILABLE_V1,
} CettaSourceExecutionStatusV1;

/* A provider borrows scalars from a captured input. Their bytes stay live
 * until the provider closes its invocation. A projection cursor owns its
 * patterns and reports the work units it charged while advancing. */
typedef struct {
    bool (*visit)(void *capture, const char *const *heads, size_t count,
                  CettaSourceFactV1 visit, void *receiver);
    void *(*open)(void *capture, const CettaSourcePatternV1 *patterns, size_t count,
                  const uint32_t *variables, size_t width);
    CettaSourceExecutionStatusV1 (*advance)(void *projection, uint64_t budget,
        CettaSourceBindingV1 visit, void *receiver, uint64_t *used);
    void (*close)(void *projection);
} CettaSourceInputPortV1;

/* Companion to the pure source compiler. Start selects an implementation
 * against the checked program wire and captured input. A complete reply is
 * the same observation record as a prepared language port. */
typedef struct {
    uint32_t abi_version;
    const char *observation;
    CettaSourceExecutionStatusV1 (*start)(const char *wire, size_t length,
        const char *separator, const CettaSourceInputPortV1 *, void *capture, void **run);
    CettaSourceExecutionStatusV1 (*advance)(void *run, uint64_t budget, uint64_t *used,
                                            char **reply, size_t *length);
    void (*close)(void *run);
    void (*release_reply)(void *reply);
} CettaSourceExecutionV1;

typedef const CettaSourceExecutionV1 *(*CettaSourceExecutionEntryV1)(void);

/* A pure source query can also reside in an owning execution. Its counted
 * arguments are borrowed for start only. It receives no Space handle.
 * A paused result spends the offered allowance and may include a new
 * publication. An advance with zero allowance may deliver an already
 * determined result and spends no work. */
typedef struct {
    uint32_t abi_version;
    CettaSourceExecutionStatusV1 (*start)(const char *operation,
        const char *const *arguments, const size_t *lengths, size_t count, void **run);
    CettaSourceExecutionStatusV1 (*advance)(void *run, uint64_t budget, uint64_t *used,
                                           char **reply, size_t *length);
    void (*close)(void *run);
    void (*release_reply)(void *reply);
} CettaSourceCallExecutionV1;

typedef const CettaSourceCallExecutionV1 *(*CettaSourceCallExecutionEntryV1)(void);

#endif
