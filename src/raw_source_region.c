#include "raw_source_region.h"
#include "utf8.h"

#include <stdatomic.h>
#include <string.h>
#include <stdlib.h>

static atomic_bool region_named_seen;

bool cetta_raw_source_named_seen(void) {
    return atomic_load_explicit(&region_named_seen, memory_order_relaxed);
}

/* Every name that is read passes through here, one byte at a time. */
static inline bool region_name_byte(uint8_t c) {
    switch (c) {
    case '#': case '"': case '$': case ';': case '(': case ')':
    case '[': case ']': case '{': case '}': case 0x7fu:
        return false;
    default:
        return c > ' ';
    }
}

/* Where the region with this body stops in a source that ends at its first
 * NUL: behind the fence that closes it, or at the NUL. */
static size_t region_limit(const uint8_t *source, size_t body_start, size_t depth) {
    size_t i = body_start;
    while (source[i]) {
        if (source[i++] != '"') continue;
        size_t signs = 0u;
        while (signs < depth && source[i + signs] == '#') ++signs;
        if (signs == depth) return i + signs;
    }
    return i;
}

/* Whether a region begins at START: its name, its fence and where its body
 * begins, all but the end. */
static bool region_opens(const uint8_t *source, size_t length, size_t start,
                         CettaRawSourceRegion *region) {
    *region = (CettaRawSourceRegion){.start = start, .error_offset = start};
    if (!source) return false;
    size_t i = start;
    while (i < length && region_name_byte(source[i])) ++i;
    region->name_end = i;
    while (i < length && source[i] == '#') ++i;
    size_t depth = i - region->name_end;
    if (region->name_end == start || !depth || i == length || source[i] != '"')
        return false;
    region->fence_depth = depth;
    region->body_start = i + 1u;
    return true;
}

/* The body of an open region from *AT on. If its end is not found, *AT is
 * where to look for it when more of the source has come. */
static CettaRawSourceStatus region_body(const uint8_t *source, size_t length,
                                        size_t *at, CettaRawSourceRegion *region) {
    size_t depth = region->fence_depth;
    for (size_t i = *at; i < length;) {
        *at = i;
        if (source[i] == '"') {
            size_t j = i + 1u;
            while (j < length && j - i - 1u < depth && source[j] == '#') ++j;
            if (j - i - 1u == depth) {
                region->body_end = i;
                region->end = j;
                region->error_offset = j;
                if (!cetta_raw_source_is_text(source, region))
                    atomic_store_explicit(&region_named_seen, true, memory_order_relaxed);
                return CETTA_RAW_COMPLETE;
            }
            if (j == length) {
                region->error_offset = length;
                return CETTA_RAW_INCOMPLETE;
            }
        }
        uint32_t scalar, width;
        if (!cetta_utf8_decode_one(source, length, i, &scalar, &width)) {
            region->error_offset = i;
            return cetta_utf8_incomplete_prefix(source + i, length - i)
                ? CETTA_RAW_INCOMPLETE : CETTA_RAW_INVALID_UTF8;
        }
        i += width;
    }
    *at = length;
    region->error_offset = length;
    return CETTA_RAW_INCOMPLETE;
}

CettaRawSourceStatus cetta_raw_source_scan(
    const uint8_t *source, size_t length, size_t start,
    CettaRawSourceRegion *region) {
    if (!region || !region_opens(source, length, start, region))
        return CETTA_RAW_NOT_PRESENT;
    size_t at = region->body_start;
    if (length == SIZE_MAX) length = region_limit(source, at, region->fence_depth);
    return region_body(source, length, &at, region);
}

bool cetta_raw_source_is_text(const uint8_t *source, const CettaRawSourceRegion *region) {
    return region->name_end - region->start == 1u && source[region->start] == 'r';
}

/* The names of .module files: the letters that begin one, then those that
 * only continue it. */
static const uint32_t REGION_NAME_BEGINS[][2] = {
    {'A', 'Z'}, {'_', '_'}, {'a', 'z'}, {192, 214}, {216, 246}, {248, 383},
    {913, 927}, {929, 930}, {932, 937}, {945, 954}, {956, 1019}, {7936, 8190},
    {8448, 8527}, {119964, 120223},
};
static const uint32_t REGION_NAME_CONTINUES[][2] = {
    {'\'', '\''}, {'0', '9'}, {7522, 7530}, {8242, 8242}, {8320, 8329},
    {8336, 8348}, {11388, 11388},
};
#define REGION_IN(ranges, scalar) region_in(ranges, sizeof(ranges) / sizeof(ranges[0]), scalar)
static bool region_in(const uint32_t (*ranges)[2], size_t count, uint32_t scalar) {
    for (size_t i = 0; i < count; ++i)
        if (scalar >= ranges[i][0] && scalar <= ranges[i][1]) return true;
    return false;
}

/* The place of a name in a table of ROOM places, a power of two. A place holds
 * the number of a name, counted from 1, or 0; one of them is always free. */
static size_t region_name_place(const uint8_t *body, const CettaRawSourceName *names,
                                const size_t *places, size_t room,
                                size_t at, size_t length) {
    uint64_t hash = UINT64_C(14695981039346656037);
    for (size_t i = 0u; i < length; ++i)
        hash = (hash ^ body[at + i]) * UINT64_C(1099511628211);
    size_t place = (size_t)(hash ^ (hash >> 32)) & (room - 1u);
    while (places[place]) {
        CettaRawSourceName known = names[places[place] - 1u];
        if (known.length == length && !memcmp(body + known.at, body + at, length)) break;
        place = (place + 1u) & (room - 1u);
    }
    return place;
}

/* Room for twice as many names, and a table with two places for each. */
static bool region_names_grow(const uint8_t *body, CettaRawSourceName **names, size_t count,
                              size_t *capacity, size_t **places) {
    size_t next = *capacity ? *capacity * 2u : 8u;
    CettaRawSourceName *grown = realloc(*names, next * sizeof(*grown));
    if (!grown) return false;
    *names = grown;
    size_t *table = calloc(next * 2u, sizeof(*table));
    if (!table) return false;
    for (size_t i = 0u; i < count; ++i)
        table[region_name_place(body, grown, table, next * 2u, grown[i].at, grown[i].length)] = i + 1u;
    free(*places);
    *places = table;
    *capacity = next;
    return true;
}

bool cetta_raw_source_variables(const uint8_t *body, size_t length,
                                CettaRawSourceName **names, size_t *count) {
    size_t capacity = 0u, *places = NULL;
    *names = NULL;
    *count = 0u;
    for (size_t i = 0u; i < length;) {
        if (body[i++] != '$') continue;
        size_t end = i;
        uint32_t scalar, width;
        while (end < length && cetta_utf8_decode_one(body, length, end, &scalar, &width) &&
               (REGION_IN(REGION_NAME_BEGINS, scalar) ||
                (end > i && REGION_IN(REGION_NAME_CONTINUES, scalar))))
            end += width;
        if (end > i) {
            if (*count == capacity && !region_names_grow(body, names, *count, &capacity, &places)) {
                free(*names);
                free(places);
                *names = NULL;
                *count = 0u;
                return false;
            }
            size_t place = region_name_place(body, *names, places, capacity * 2u, i, end - i);
            if (!places[place]) {
                (*names)[*count] = (CettaRawSourceName){.at = i, .length = end - i};
                places[place] = ++*count;
            }
        }
        i = end;
    }
    free(places);
    return true;
}

const CettaRawSourceReader cetta_raw_source_reader = {
    cetta_raw_source_scan, cetta_raw_source_is_text, cetta_raw_source_variables};

bool cetta_raw_source_depth(const uint8_t *body, size_t length,
                            size_t preferred, size_t *depth) {
    if ((!body && length) || !depth) return false;
    size_t selected = preferred ? preferred : 1u;
    for (size_t i = 0; i < length;) {
        uint32_t scalar, width;
        if (!cetta_utf8_decode_one(body, length, i, &scalar, &width)) return false;
        if (scalar == '"') {
            size_t j = i + 1u;
            while (j < length && body[j] == '#') ++j;
            /* A run of k hashes after a quote collides with every depth
             * from 1 through k, including a prefix of a longer run. */
            size_t needed = j - i;
            if (needed > selected) selected = needed;
            i = j;
        } else {
            i += width;
        }
    }
    *depth = selected;
    return true;
}

bool cetta_raw_source_render(const uint8_t *body, size_t length,
                             size_t preferred, uint8_t *output,
                             size_t capacity, size_t *written) {
    size_t depth;
    if (!written || !cetta_raw_source_depth(body, length, preferred, &depth) ||
        length > SIZE_MAX - 3u || depth > (SIZE_MAX - length - 3u) / 2u)
        return false;
    size_t total = length + 3u + 2u * depth;
    if (output && capacity < total) return false;
    *written = total;
    if (!output) return true;
    output[0] = 'r';
    memset(output + 1u, '#', depth);
    output[depth + 1u] = '"';
    if (length) memcpy(output + depth + 2u, body, length);
    output[depth + 2u + length] = '"';
    memset(output + depth + 3u + length, '#', depth);
    return true;
}

static bool document_opens(CettaSourceDocument *document, uint8_t bracket) {
    if (document->depth == document->capacity) {
        size_t next = document->capacity ? document->capacity * 2u : 16u;
        uint8_t *grown = next > document->capacity ? realloc(document->open, next) : NULL;
        if (!grown) return false;
        document->open = grown;
        document->capacity = next;
    }
    document->open[document->depth++] = bracket;
    return true;
}

/* The rest of a string that is open at document->at. */
static CettaSourceDocumentStatus document_string(CettaSourceDocument *document,
    const uint8_t *source, size_t length, size_t *error) {
    size_t i = document->at;
    while (i < length && source[i] != '"') {
        if (source[i] == '\\' && ++i == length) break;
        uint32_t scalar, width;
        if (!cetta_utf8_decode_one(source, length, i, &scalar, &width)) {
            *error = i;
            return cetta_utf8_incomplete_prefix(source + i, length - i)
                ? CETTA_SOURCE_DOCUMENT_INCOMPLETE : CETTA_SOURCE_DOCUMENT_INVALID;
        }
        i += width;
        document->at = i;
    }
    if (i == length) {
        *error = length;
        return CETTA_SOURCE_DOCUMENT_INCOMPLETE;
    }
    document->at = i + 1u;
    document->inside = CETTA_SOURCE_IN_TEXT;
    return CETTA_SOURCE_DOCUMENT_COMPLETE;
}

/* The rest of a region that is open at document->at. */
static CettaSourceDocumentStatus document_region(CettaSourceDocument *document,
    const uint8_t *source, size_t length, CettaRawSourceVisitor visit,
    void *context, size_t *error) {
    CettaRawSourceRegion region = document->region;
    CettaRawSourceStatus status = region_body(source, length, &document->at, &region);
    if (status == CETTA_RAW_COMPLETE) {
        document->at = region.end;
        document->inside = CETTA_SOURCE_IN_TEXT;
    } else {
        *error = region.error_offset;
        region.body_end = region.end = length;
    }
    if (visit && !visit(context, &region, status))
        return CETTA_SOURCE_DOCUMENT_ALLOCATION_FAILED;
    return status == CETTA_RAW_COMPLETE ? CETTA_SOURCE_DOCUMENT_COMPLETE
        : status == CETTA_RAW_INCOMPLETE ? CETTA_SOURCE_DOCUMENT_INCOMPLETE
        : CETTA_SOURCE_DOCUMENT_INVALID;
}

CettaSourceDocumentStatus cetta_source_document_read(
    CettaSourceDocument *document, const uint8_t *source, size_t length,
    bool raw_enabled, CettaRawSourceVisitor visit, void *context, size_t *error) {
    size_t unused;
    if (!error) error = &unused;
    *error = 0u;
    if (!source && length) return CETTA_SOURCE_DOCUMENT_INVALID;
    /* A word can begin at document->at. The word that touches the end of the
     * source is read again when more has come. */
    size_t i = document->at;
    while (i < length || document->inside != CETTA_SOURCE_IN_TEXT) {
        if (document->inside != CETTA_SOURCE_IN_TEXT) {
            CettaSourceDocumentStatus status = document->inside == CETTA_SOURCE_IN_STRING
                ? document_string(document, source, length, error)
                : document_region(document, source, length, visit, context, error);
            if (status != CETTA_SOURCE_DOCUMENT_COMPLETE) return status;
            i = document->at;
            continue;
        }
        *error = i;
        uint8_t c = source[i];
        if (c == ';') {
            document->at = i;
            while (i < length && source[i] != '\n') ++i;
            if (i < length) document->at = i;
        } else if (c == ' ' || c == '\t' || c == '\r' || c == '\n') {
            document->at = ++i;
        } else if (raw_enabled && i == document->at &&
                   region_opens(source, length, i, &document->region)) {
            document->inside = CETTA_SOURCE_IN_REGION;
            document->at = document->region.body_start;
        } else if (c == '"') {
            document->inside = CETTA_SOURCE_IN_STRING;
            document->at = i + 1u;
        } else if (c == '(' || c == '[') {
            if (!document_opens(document, c)) return CETTA_SOURCE_DOCUMENT_ALLOCATION_FAILED;
            document->at = ++i;
        } else if (c == ')' || c == ']') {
            if (!document->depth || document->open[document->depth - 1u] != (c == ')' ? '(' : '['))
                return CETTA_SOURCE_DOCUMENT_INVALID;
            document->depth--;
            document->at = ++i;
        } else {
            uint32_t scalar, width;
            if (!cetta_utf8_decode_one(source, length, i, &scalar, &width))
                return cetta_utf8_incomplete_prefix(source + i, length - i)
                    ? CETTA_SOURCE_DOCUMENT_INCOMPLETE : CETTA_SOURCE_DOCUMENT_INVALID;
            i += width;
        }
    }
    *error = length;
    return document->depth ? CETTA_SOURCE_DOCUMENT_INCOMPLETE : CETTA_SOURCE_DOCUMENT_COMPLETE;
}

void cetta_source_document_close(CettaSourceDocument *document) {
    free(document->open);
    *document = (CettaSourceDocument){0};
}

CettaSourceDocumentStatus cetta_source_document_scan(
    const uint8_t *source, size_t length, bool raw_enabled,
    CettaRawSourceVisitor visit, void *context, size_t *error) {
    CettaSourceDocument document = {0};
    CettaSourceDocumentStatus status = cetta_source_document_read(
        &document, source, length, raw_enabled, visit, context, error);
    cetta_source_document_close(&document);
    return status;
}
