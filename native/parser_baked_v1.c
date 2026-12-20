#include "native/parser_baked_v1.h"
#include "src/native_sha256.h"

#include <string.h>

#if !defined(CETTA_NO_STDLIB) && !defined(CETTA_PARSER_COMPILER)
#include CETTA_PARSER_BAKED_HEADER
#endif

const CettaBakedParserV1 *cetta_parser_baked_v1_find(const char *name) {
#if !defined(CETTA_NO_STDLIB) && !defined(CETTA_PARSER_COMPILER)
    if (name)
        for (size_t i = 0u; i < CETTA_BAKED_PARSER_COUNT_V1; ++i)
            if (!strcmp(name, cetta_baked_parsers_v1[i].name))
                return &cetta_baked_parsers_v1[i];
#else
    (void)name;
#endif
    return NULL;
}

const CettaBakedSourcePlanV1 *cetta_baked_source_plan_v1_find(
        const char *const fields[4], const size_t lengths[4]) {
#ifdef CETTA_BAKED_SOURCE_PLANS_V1
    for (size_t i = 0; i < sizeof(cetta_baked_source_plans_v1)/sizeof(*cetta_baked_source_plans_v1); ++i) {
        const CettaBakedSourcePlanV1 *entry = &cetta_baked_source_plans_v1[i];
        if (memcmp(entry->lengths, lengths, sizeof(entry->lengths))) continue;
        size_t k = 0;
        for (; k < 4; ++k) {
            char hex[65];
            cetta_native_sha256_hex((const uint8_t *)fields[k], lengths[k], hex);
            if (strcmp(hex, entry->digests[k])) break;
        }
        if (k == 4) return entry;
    }
#else
    (void)fields; (void)lengths;
#endif
    return NULL;
}
