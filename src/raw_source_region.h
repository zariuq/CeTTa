#ifndef CETTA_RAW_SOURCE_REGION_H
#define CETTA_RAW_SOURCE_REGION_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* Recognition at an already identified token boundary. Offsets are bytes in
 * the original buffer; the body is never unescaped, copied or dedented.
 * A reader must opt in to this lexical extension. */
typedef enum {
    CETTA_RAW_NOT_PRESENT,
    CETTA_RAW_COMPLETE,
    CETTA_RAW_INCOMPLETE,
    CETTA_RAW_INVALID_UTF8
} CettaRawSourceStatus;

typedef struct {
    size_t start;
    size_t name_end;
    size_t body_start;
    size_t body_end;
    size_t end;
    size_t fence_depth;
    size_t error_offset;
} CettaRawSourceRegion;

/* An opener is a name, one or more # characters, then ". The name r stands
 * for plain text, any other for a text in the language of that name; it holds
 * no blank, bracket, quote, ; or $. Once recognized, an unfinished body cannot
 * fall back to an ordinary word. A partial UTF-8 scalar at the buffer end is
 * incomplete; a malformed scalar is invalid. A name without an opener remains
 * ordinary host text. A source of LENGTH SIZE_MAX ends at its first NUL; only
 * the name and the region are read to find this out, never the whole source. */
CettaRawSourceStatus cetta_raw_source_scan(
    const uint8_t *source, size_t length, size_t start,
    CettaRawSourceRegion *region);

bool cetta_raw_source_is_text(const uint8_t *source, const CettaRawSourceRegion *region);
/* Whether this process has scanned a text in a named language: until then no
 * form that it read holds one. */
bool cetta_raw_source_named_seen(void);

/* A text in a named language is read as (NAME# "BODY" $x ...): the name with
 * its fence, the body and the variables that stand in it as $x, each once, in
 * the order in which they first stand there. What they mean there is the
 * language's own matter; as long as the name means none, the region stays
 * this expression. */
typedef struct {
    size_t at; /* without its $ */
    size_t length;
} CettaRawSourceName;

/* These variables of a body; their names are names of .module files. The
 * caller frees *NAMES. */
bool cetta_raw_source_variables(const uint8_t *body, size_t length,
                                CettaRawSourceName **names, size_t *count);

/* What a reader with this lexical extension calls. A program whose reader does
 * not opt in needs none of it. */
typedef struct {
    CettaRawSourceStatus (*scan)(const uint8_t *, size_t, size_t, CettaRawSourceRegion *);
    bool (*is_text)(const uint8_t *, const CettaRawSourceRegion *);
    bool (*variables)(const uint8_t *, size_t, CettaRawSourceName **, size_t *);
} CettaRawSourceReader;
extern const CettaRawSourceReader cetta_raw_source_reader;

/* Choose the smallest collision-free depth at least max(1, preferred).
 * The body must be UTF-8; embedded NUL and CRLF are preserved. */
bool cetta_raw_source_depth(const uint8_t *body, size_t length,
                            size_t preferred, size_t *depth);

/* With output == NULL, return the required byte count. Otherwise capacity
 * must cover that count. No terminating NUL is appended. Failure writes no
 * output. The body and output must not overlap. */
bool cetta_raw_source_render(const uint8_t *body, size_t length,
                             size_t preferred, uint8_t *output,
                             size_t capacity, size_t *written);

typedef enum {
    CETTA_SOURCE_DOCUMENT_COMPLETE,
    CETTA_SOURCE_DOCUMENT_INCOMPLETE,
    CETTA_SOURCE_DOCUMENT_INVALID,
    CETTA_SOURCE_DOCUMENT_ALLOCATION_FAILED
} CettaSourceDocumentStatus;
typedef bool (*CettaRawSourceVisitor)(void *, const CettaRawSourceRegion *,CettaRawSourceStatus);
/* Lexical submission framing and editor discovery. Complete here means all
 * lexical fences/brackets are closed; the active reader still validates
 * syntax. Strings and comments are never searched for nested raw openers. */
CettaSourceDocumentStatus cetta_source_document_scan(const uint8_t *,size_t,
    bool raw_enabled,CettaRawSourceVisitor,void *,size_t *error_offset);

/* The same for a source that grows, as a submission does line by line. The
 * document starts as {0} and is given the whole source each time; it goes on
 * where it stopped, so that all reads together take one pass, and answers as
 * a scan of this source would. After an invalid source it cannot go on. A
 * region that is still open is visited at each read. */
typedef struct {
    size_t at; /* what stands before it has been read */
    enum {CETTA_SOURCE_IN_TEXT, CETTA_SOURCE_IN_STRING, CETTA_SOURCE_IN_REGION} inside;
    CettaRawSourceRegion region;
    uint8_t *open; /* the brackets that are open */
    size_t depth;
    size_t capacity;
} CettaSourceDocument;
CettaSourceDocumentStatus cetta_source_document_read(CettaSourceDocument *,
    const uint8_t *,size_t,bool raw_enabled,CettaRawSourceVisitor,void *,size_t *error_offset);
void cetta_source_document_close(CettaSourceDocument *);

#endif
