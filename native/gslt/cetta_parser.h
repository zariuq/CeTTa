/* Optional host projection of the shared .module forest. */
#ifndef CETTA_GSLT_CETTA_PARSER_H
#define CETTA_GSLT_CETTA_PARSER_H

#include "native/parser_token_runtime_v1.h"

typedef struct {
    /* A null entry requests the authored syntax tree. */
    const char *entry;
    bool used, compiled;
} CettaGsltProjection;

/* Either a unique labelled tree, the declared program requested
 * by the compiler or NULL to keep the authored parser. The scan
 * belongs to this exact lexer and input. */
Atom *cetta_gslt_project(Arena *arena, const CettaLanguageDefCoreV1 *language,
    const CettaLdParserProfileV1 *profile, const CettaLdParserPackV1 *compiled,
    const CettaParserTokenScanV1 *scan, const uint8_t *bytes, size_t length,
    const Atom *authored, uint32_t depth, uint32_t work, CettaGsltProjection *view);

#endif
