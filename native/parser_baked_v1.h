#ifndef CETTA_PARSER_BAKED_V1_H
#define CETTA_PARSER_BAKED_V1_H

#include <stddef.h>
#include <stdint.h>

typedef struct {
    const char *name;
    const uint8_t *bytes;
    size_t length;
} CettaBakedParserV1;

/* These are the same portable artifacts accepted by the file loader. */
const CettaBakedParserV1 *cetta_parser_baked_v1_find(const char *name);

/* Source languages are identified by their complete parser descriptor,
 * not a display name: production rows, class rows, start and selection.
 * The linked catalogue is a build artifact, never supplied by a caller. */
typedef struct {
    size_t lengths[4];
    const char *digests[4];
    const uint8_t *bytes;
    size_t length;
    const char *digest;
} CettaBakedSourcePlanV1;
const CettaBakedSourcePlanV1 *cetta_baked_source_plan_v1_find(
    const char *const fields[4], const size_t lengths[4]);

#endif
