#ifndef CETTA_STRING_OPS_H
#define CETTA_STRING_OPS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "text_places.h"

/* Byte and codepoint operations on strings, which are bytes plus a length.
 * Byte operations take any bytes.  Codepoint operations read strict UTF-8,
 * or, the _in forms with `generalized` set, generalized UTF-8 (a lone
 * surrogate in UTF-8's bit pattern is one code point: the text of a language
 * whose strings are code point sequences, strict UTF-8 on every text without
 * one); on malformed input they report the byte offset of the first invalid
 * sequence instead of guessing.  Nothing here indexes characters in O(1). */

/* Exact byte occurrences in increasing order. Both spans are borrowed
 * and may include zero bytes. An empty pattern matches at every byte
 * boundary, including the end. A cursor can be copied to resume a scan.
 * A full scan costs linear time and constant additional space. */
typedef struct {
    const char *text, *pattern;
    size_t length, width, at;
    size_t cut, shift, border, known;
} CettaByteMatches;

CettaByteMatches cetta_byte_matches(const char *text, size_t length,
                                    const char *pattern, size_t width);
const char *cetta_byte_match_next(CettaByteMatches *matches, bool overlap);

/* A growable byte buffer, NUL-terminated for C interoperation. */
typedef struct {
    char *bytes;
    size_t len;
    size_t cap;
} CettaByteBuffer;

void cetta_byte_buffer_init(CettaByteBuffer *buffer);
bool cetta_byte_buffer_append(CettaByteBuffer *buffer, const char *bytes,
                              size_t len);
bool cetta_byte_buffer_append_byte(CettaByteBuffer *buffer, uint8_t byte);
void cetta_byte_buffer_free(CettaByteBuffer *buffer);

/* The same appends for callers that have no way to report running out of
 * memory: they end the process through cetta_oom instead of failing.  A code
 * point is written in UTF-8's bit pattern, a surrogate included (generalized
 * UTF-8, the text of a language whose strings are code point sequences); one
 * beyond U+10FFFF writes nothing. */
void cetta_byte_buffer_put(CettaByteBuffer *buffer, const char *bytes, size_t len);
void cetta_byte_buffer_put_byte(CettaByteBuffer *buffer, uint8_t byte);
void cetta_byte_buffer_put_cstr(CettaByteBuffer *buffer, const char *text);
void cetta_byte_buffer_put_codepoint(CettaByteBuffer *buffer, uint32_t codepoint);
void cetta_byte_buffer_printf(CettaByteBuffer *buffer, const char *format, ...)
    __attribute__((format(printf, 2, 3)));

/* The number of scalar values in `text`.  False, with *bad_offset the offset
 * of the first invalid sequence, when `text` is not UTF-8. */
bool cetta_utf8_count(const char *text, size_t len, size_t *count,
                      size_t *bad_offset);
bool cetta_utf8_count_in(const char *text, size_t len, size_t *count,
                         size_t *bad_offset, bool generalized);

/* The byte offset of the code point `steps` code points after the one that
 * begins at offset `at`, or `len` when the text ends first.  A code point
 * begins at each byte that continues no sequence; the text is not validated. */
size_t cetta_utf8_advance(const char *text, size_t len, size_t at, size_t steps);

/* Positions in a text, counted in code points: where the text has places, each of
 * these reads no more than CETTA_TEXT_STRIDE code points once they are written.
 * The text is not validated: a code point begins at its first byte and at each
 * byte that continues no sequence. */
size_t cetta_text_length(CettaText text);
/* The offset of the code point at POSITION, or the text's length if it ends before. */
size_t cetta_text_offset(CettaText text, size_t position);
/* The number of code points that begin before OFFSET. */
size_t cetta_text_position(CettaText text, size_t offset);

/* The scalar values of `text`, each as the offset and width of its bytes. */
typedef struct {
    size_t offset;
    uint32_t width;
    uint32_t scalar;
} CettaUtf8Unit;

/* The units of valid UTF-8, into an allocated array the caller frees; false
 * with *bad_offset set when `text` is not UTF-8. */
bool cetta_utf8_units(const char *text, size_t len, CettaUtf8Unit **units,
                      size_t *count, size_t *bad_offset);
bool cetta_utf8_units_in(const char *text, size_t len, CettaUtf8Unit **units,
                         size_t *count, size_t *bad_offset, bool generalized);

/* The character classes of the C locale, over scalar values: alpha, digit,
 * alnum, lower, upper, space, blank, punct, print, graph, cntrl and xdigit as
 * POSIX defines them there, word (alnum or '_') and ascii.  Every class is
 * ASCII: a scalar beyond U+007F is in none of them. */
typedef enum {
    CETTA_CHAR_CLASS_ALPHA,
    CETTA_CHAR_CLASS_DIGIT,
    CETTA_CHAR_CLASS_ALNUM,
    CETTA_CHAR_CLASS_LOWER,
    CETTA_CHAR_CLASS_UPPER,
    CETTA_CHAR_CLASS_WORD,
    CETTA_CHAR_CLASS_SPACE,
    CETTA_CHAR_CLASS_BLANK,
    CETTA_CHAR_CLASS_PUNCT,
    CETTA_CHAR_CLASS_PRINT,
    CETTA_CHAR_CLASS_GRAPH,
    CETTA_CHAR_CLASS_CNTRL,
    CETTA_CHAR_CLASS_XDIGIT,
    CETTA_CHAR_CLASS_ASCII
} CettaCharClass;

bool cetta_char_class_from_name(const char *name, CettaCharClass *out);
bool cetta_char_class_holds(CettaCharClass cls, uint32_t scalar);

/* Whether the scalars of `text` are spelled by two classes: the first scalar
 * is in `initial` (so the text is not empty) and every later one is in
 * `rest`.  A NULL class admits every scalar; with `initial` NULL, `rest`
 * constrains every scalar, the first included, and the empty text qualifies.
 * False with *bad_offset set when `text` is not UTF-8. */
bool cetta_utf8_spelled(const char *text, size_t len,
                        const CettaCharClass *initial,
                        const CettaCharClass *rest,
                        bool *holds, size_t *bad_offset);
bool cetta_utf8_spelled_in(const char *text, size_t len,
                           const CettaCharClass *initial,
                           const CettaCharClass *rest,
                           bool *holds, size_t *bad_offset, bool generalized);

/* The quoting schemes.  CETTA_QUOTING_METTA is the body of a MeTTa string
 * literal as the HE printer writes it.  CETTA_QUOTING_JSON is the body of a
 * JSON string (RFC 8259).  CETTA_QUOTING_TPTP_SINGLE and _DOUBLE are the
 * bodies of TPTP single-quoted atoms and double-quoted distinct objects, in
 * which a backslash escapes the next character. */
typedef enum {
    CETTA_QUOTING_METTA,
    CETTA_QUOTING_JSON,
    CETTA_QUOTING_TPTP_SINGLE,
    CETTA_QUOTING_TPTP_DOUBLE
} CettaQuotingScheme;

bool cetta_quoting_scheme_from_name(const char *name, CettaQuotingScheme *out);

/* The escaped body of `text` under a scheme, appended to `out`.  JSON and
 * TPTP escape UTF-8 text: false with *bad_offset set when `text` is not
 * UTF-8.  The MeTTa scheme escapes any bytes. */
bool cetta_string_escape(CettaQuotingScheme scheme, const char *text,
                         size_t len, CettaByteBuffer *out, size_t *bad_offset);

/* The text an escaped body denotes, appended to `out`.  False with
 * *bad_offset the offset of the first escape the scheme does not define. */
bool cetta_string_unescape(CettaQuotingScheme scheme, const char *text,
                           size_t len, CettaByteBuffer *out,
                           size_t *bad_offset);

#endif
