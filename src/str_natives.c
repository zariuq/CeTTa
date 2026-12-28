#define _GNU_SOURCE
#include "str_natives.h"

#include "native_sha256.h"

#include "string_ops.h"
#include "unicode_category15.h"
#include "python_lower15.h"
#include "python_case15.h"
#include "str_stream.h"
#include "utf8.h"

#include <ctype.h>
#include <limits.h>
#include <locale.h>
#include <math.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static Atom *str_expects(CettaStrRefusal *refusal, const char *expected) {
    refusal->expected = expected;
    return NULL;
}

static Atom *str_refuses(CettaStrRefusal *refusal, const char *reason,
                         size_t offset) {
    refusal->reason = reason;
    refusal->offset = offset;
    return NULL;
}

static bool str_placed_text(const Atom *arg, CettaText *text) {
    if (!arg)
        return false;
    if (arg->kind == ATOM_GROUNDED && arg->ground.gkind == GV_STRING)
        *text = atom_string_text(arg);
    else if (arg->kind == ATOM_SYMBOL) {
        SymbolId id = atom_symbol_current_id(arg);
        *text = id == SYMBOL_ID_NONE
            ? (CettaText){atom_symbol_bytes(arg), atom_symbol_length(arg), NULL}
            : symbol_text(g_symbols, id);
    } else
        return false;
    return true;
}

static bool str_text(const Atom *arg, const char **bytes, size_t *len) {
    CettaText text;
    if (!str_placed_text(arg, &text))
        return false;
    *bytes = text.bytes;
    *len = text.len;
    return true;
}

static bool str_string(Atom *arg, const char **bytes, size_t *len) {
    return arg && arg->kind == ATOM_GROUNDED &&
           arg->ground.gkind == GV_STRING && str_text(arg, bytes, len);
}

static bool str_offset(Atom *arg, size_t *out) {
    if (!arg || arg->kind != ATOM_GROUNDED || arg->ground.gkind != GV_INT ||
        arg->ground.ival < 0)
        return false;
    *out = (size_t)arg->ground.ival;
    return true;
}

static Atom *str_from_buffer(Arena *a, CettaByteBuffer *buffer) {
    Atom *result = atom_string_n(a, buffer->bytes ? buffer->bytes : "",
                                 buffer->len);
    cetta_byte_buffer_free(buffer);
    return result;
}

static void str_append(CettaByteBuffer *out, const char *bytes, size_t len) {
    if (!cetta_byte_buffer_append(out, bytes, len))
        cetta_oom(out->len + len + 1u);
}

/* ── bytes ─────────────────────────────────────────────────────────────── */

static Atom *str_byte_length(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    return atom_int(a, (int64_t)len);
}

/* The bytes from start up to end; an offset outside the text is refused. */
static Atom *str_byte_slice(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len, start, stop;
    if (!str_text(args[0], &text, &len) || !str_offset(args[1], &start) ||
        !str_offset(args[2], &stop))
        return str_expects(r, "expected text, non-negative start, non-negative end");
    if (start > stop || stop > len)
        return str_refuses(r, "StrSliceOutsideTextV1", len);
    return atom_string_n(a, text + start, stop - start);
}

/* (str:codepoint-slice TEXT START STOP): the code points of TEXT from START up
 * to STOP, offsets in code points (a lone surrogate of generalized UTF-8 is
 * one), each clipped to the text's end. */
static Atom *str_codepoint_slice(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    CettaText text;
    size_t start, stop;
    if (!str_placed_text(args[0], &text) || !str_offset(args[1], &start) ||
        !str_offset(args[2], &stop))
        return str_expects(r, "expected text, non-negative start, non-negative end");
    if (stop < start) stop = start;
    size_t from = cetta_text_offset(text, start);
    size_t at = cetta_utf8_advance(text.bytes, text.len, from, stop - start);
    return atom_string_n(a, text.bytes + from, at - from);
}

static Atom *str_concat(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *lhs, *rhs;
    size_t lhs_len, rhs_len;
    if (!str_text(args[0], &lhs, &lhs_len) || !str_text(args[1], &rhs, &rhs_len))
        return str_expects(r, "expected two text arguments");
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    str_append(&out, lhs, lhs_len);
    str_append(&out, rhs, rhs_len);
    return str_from_buffer(a, &out);
}

static Atom *str_join(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *sep;
    size_t sep_len;
    Atom *const *items = NULL;
    CettaExprLen count = 0u;
    if (!str_text(args[0], &sep, &sep_len) ||
        !atom_sequence_view(args[1], &items, &count))
        return str_expects(r, "expected separator and expression of text");
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    for (CettaExprLen i = 0u; i < count; i++) {
        const char *piece;
        size_t piece_len;
        if (!str_text(items[i], &piece, &piece_len)) {
            cetta_byte_buffer_free(&out);
            return str_expects(r, "expected separator and expression of text");
        }
        if (i > 0u)
            str_append(&out, sep, sep_len);
        str_append(&out, piece, piece_len);
    }
    return str_from_buffer(a, &out);
}

static void str_push_piece(Atom ***pieces, uint32_t *count, uint32_t *cap,
                           Atom *piece) {
    if (*count >= *cap) {
        *cap = *cap ? *cap * 2u : 8u;
        *pieces = cetta_realloc(*pieces, sizeof(Atom *) * *cap);
    }
    (*pieces)[(*count)++] = piece;
}

static Atom *str_split(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *sep, *text;
    size_t sep_len, text_len;
    if (!str_text(args[0], &sep, &sep_len) || !str_text(args[1], &text, &text_len))
        return str_expects(r, "expected separator and text");
    if (sep_len == 0u)
        return str_expects(r, "separator must be non-empty");
    Atom **pieces = NULL;
    uint32_t count = 0u, cap = 0u;
    size_t start = 0u;
    CettaByteMatches matches = cetta_byte_matches(text, text_len, sep, sep_len);
    for (;;) {
        const char *found = cetta_byte_match_next(&matches, false);
        size_t stop = found ? (size_t)(found - text) : text_len;
        str_push_piece(&pieces, &count, &cap,
                       atom_string_n(a, text + start, stop - start));
        if (!found)
            break;
        start = stop + sep_len;
    }
    Atom *result = atom_expr(a, pieces, count);
    free(pieces);
    return result;
}

static Atom *str_split_whitespace(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    Atom **pieces = NULL;
    uint32_t count = 0u, cap = 0u;
    size_t i = 0u;
    while (i < len) {
        while (i < len && isspace((unsigned char)text[i]))
            i++;
        if (i >= len)
            break;
        size_t start = i;
        while (i < len && !isspace((unsigned char)text[i]))
            i++;
        str_push_piece(&pieces, &count, &cap, atom_string_n(a, text + start, i - start));
    }
    Atom *result = atom_expr(a, pieces, count);
    free(pieces);
    return result;
}

static Atom *str_find(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *haystack, *needle;
    size_t haystack_len, needle_len;
    if (!str_text(args[0], &haystack, &haystack_len) ||
        !str_text(args[1], &needle, &needle_len))
        return str_expects(r, "expected text and search text");
    CettaByteMatches matches = cetta_byte_matches(haystack, haystack_len, needle, needle_len);
    const char *found = cetta_byte_match_next(&matches, true);
    if (!found)
        return atom_expr2(a, atom_symbol(a, "TextNotFound"), args[1]);
    return atom_int(a, (int64_t)(found - haystack));
}

static Atom *str_starts_with(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text, *prefix;
    size_t text_len, prefix_len;
    if (!str_text(args[0], &text, &text_len) || !str_text(args[1], &prefix, &prefix_len))
        return str_expects(r, "expected text and prefix");
    return prefix_len <= text_len && memcmp(text, prefix, prefix_len) == 0
        ? atom_true(a) : atom_false(a);
}

static Atom *str_ends_with(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text, *suffix;
    size_t text_len, suffix_len;
    if (!str_text(args[0], &text, &text_len) || !str_text(args[1], &suffix, &suffix_len))
        return str_expects(r, "expected text and suffix");
    return suffix_len <= text_len &&
           memcmp(text + text_len - suffix_len, suffix, suffix_len) == 0
        ? atom_true(a) : atom_false(a);
}

static Atom *str_trim(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    size_t start = 0u, stop = len;
    while (start < len && isspace((unsigned char)text[start]))
        start++;
    while (stop > start && isspace((unsigned char)text[stop - 1u]))
        stop--;
    return atom_string_n(a, text + start, stop - start);
}

static pthread_once_t str_fixed_locale_once = PTHREAD_ONCE_INIT;
static locale_t str_fixed_locale;

static void str_fixed_locale_init(void) {
    str_fixed_locale = newlocale(LC_NUMERIC_MASK, "C", (locale_t)0);
}

/* Python's '%.*f' % (digits, value). printf in the C locale rounds the exact
 * binary value correctly, as Python's own conversion does; Python spells NaN
 * without a sign. */
static Atom *str_format_fixed(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    Atom *number = args[0], *count = args[1];
    double value;
    if (number->kind == ATOM_GROUNDED && number->ground.gkind == GV_FLOAT)
        value = number->ground.fval;
    else if (number->kind == ATOM_GROUNDED && number->ground.gkind == GV_INT)
        value = (double)number->ground.ival;
    else
        return str_expects(r, "expected a float or integer and a digit count");
    if (count->kind != ATOM_GROUNDED || count->ground.gkind != GV_INT ||
        count->ground.ival < 0 || count->ground.ival > INT_MAX)
        return str_expects(r, "expected a float or integer and a digit count");
    int digits = (int)count->ground.ival;
    if (isnan(value)) return atom_string(a, "nan");
    if (isinf(value)) return atom_string(a, value < 0 ? "-inf" : "inf");
    /* The shortest text '%.*f' can make has the sign of a negative value
     * (negative zero included), one integer digit, and the point with every
     * fraction digit. When even that cannot fit a string, refuse before the
     * length probe, which would generate all the digits first. */
    uint64_t shortest = (signbit(value) ? 1u : 0u) + 1u + (digits ? 1u + (uint64_t)digits : 0u);
    if (shortest > CETTA_STRING_BYTES_MAX)
        return str_expects(r, "expected a digit count whose text fits a string");
    pthread_once(&str_fixed_locale_once, str_fixed_locale_init);
    if (!str_fixed_locale) return str_expects(r, "expected a C numeric locale");
    locale_t previous = uselocale(str_fixed_locale);
    int length = snprintf(NULL, 0, "%.*f", digits, value);
    char *text = length >= 0 && (uint64_t)length <= CETTA_STRING_BYTES_MAX
        ? malloc((size_t)length + 1u) : NULL;
    if (text) snprintf(text, (size_t)length + 1u, "%.*f", digits, value);
    (void)uselocale(previous);
    if (!text) return str_expects(r, "expected a digit count whose text fits a string");
    Atom *result = atom_string_n(a, text, (size_t)length);
    free(text);
    return result;
}

/* -1, 0 or 1 by byte order, a proper prefix first. */
static Atom *str_compare(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *left, *right;
    size_t left_len, right_len;
    if (!str_text(args[0], &left, &left_len) || !str_text(args[1], &right, &right_len))
        return str_expects(r, "expected two text arguments");
    return atom_int(a, cetta_bytes_compare(left, left_len, right, right_len));
}

/* ── codepoints ────────────────────────────────────────────────────────── */

static Atom *str_codepoint_count(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len, count = 0u, bad = 0u;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    if (!cetta_utf8_count_in(text, len, &count, &bad, true))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    return atom_int(a, (int64_t)count);
}

/* The first malformed UTF-8 sequence of a text, as decoders that report
 * maximal subparts locate it: the offset where the sequence starts, the end of
 * its longest valid prefix, the byte at the start, and why it stops (an
 * invalid start byte, an invalid continuation byte, or the end of the data).
 * Overlong forms, surrogates and values above U+10FFFF stop at their second
 * byte. Well-formed text gives StrUtf8WellFormedV1. */
static Atom *str_utf8_error_at(Arena *a, size_t start, size_t end, uint8_t byte,
                               const char *reason) {
    Atom *items[5] = {atom_symbol(a, "StrUtf8ErrorV1"), atom_int(a, (int64_t)start),
                      atom_int(a, (int64_t)end), atom_int(a, (int64_t)byte),
                      atom_symbol(a, reason)};
    return atom_expr(a, items, 5u);
}

static Atom *str_utf8_error(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    const uint8_t *bytes = (const uint8_t *)text;
    size_t at = 0u;
    while (at < len) {
        uint8_t lead = bytes[at];
        if (lead < 0x80u) { at++; continue; }
        size_t need;
        uint8_t low = 0x80u, high = 0xbfu;
        if (lead >= 0xc2u && lead <= 0xdfu) need = 1u;
        else if (lead == 0xe0u) { need = 2u; low = 0xa0u; }
        else if ((lead >= 0xe1u && lead <= 0xecu) || lead == 0xeeu || lead == 0xefu) need = 2u;
        else if (lead == 0xedu) { need = 2u; high = 0x9fu; }
        else if (lead == 0xf0u) { need = 3u; low = 0x90u; }
        else if (lead >= 0xf1u && lead <= 0xf3u) need = 3u;
        else if (lead == 0xf4u) { need = 3u; high = 0x8fu; }
        else return str_utf8_error_at(a, at, at + 1u, lead, "invalid-start-byte");
        size_t next = at + 1u;
        for (size_t k = 0u; k < need; k++, next++) {
            if (next >= len)
                return str_utf8_error_at(a, at, next, lead, "unexpected-end-of-data");
            uint8_t follow = bytes[next];
            bool valid = k == 0u ? follow >= low && follow <= high
                                 : follow >= 0x80u && follow <= 0xbfu;
            if (!valid)
                return str_utf8_error_at(a, at, next, lead, "invalid-continuation-byte");
        }
        at = next;
    }
    return atom_symbol(a, "StrUtf8WellFormedV1");
}

/* The run of cetta_unicode_category15 a code point is in. */
static size_t str_category_run(uint32_t code) {
    size_t low = 0u, high = CETTA_UNICODE_CATEGORY15_RUNS;
    while (high - low > 1u) {
        size_t middle = low + (high - low) / 2u;
        if (cetta_unicode_category15_starts[middle] <= code) low = middle;
        else high = middle;
    }
    return low;
}

/* The Unicode 15.0.0 General_Category of a code point, given as an integer
 * or as a text of one scalar, spelled as Python 3.12's unicodedata.category
 * spells it: "Lu", "Nd", "Cn". Surrogates, which no text holds, are Cs. */
static Atom *str_unicode_category(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    uint32_t code, width;
    if (args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_INT) {
        if (args[0]->ground.ival < 0 || args[0]->ground.ival > 0x10ffff)
            return str_expects(r, "expected a code point from 0 to 1114111");
        code = (uint32_t)args[0]->ground.ival;
    } else if (!str_text(args[0], &text, &len) ||
               !cetta_utf8_decode_one((const uint8_t *)text, len, 0u, &code, &width) ||
               width != len) {
        return str_expects(r, "expected a code point or a text of one scalar");
    }
    return atom_string(a, cetta_unicode_category15_names[cetta_unicode_category15_values[str_category_run(code)]]);
}

/* The code points of a Python text, as integers. Its bytes are UTF-8
 * extended as the surrogatepass error handler extends it, so a lone
 * surrogate is one code point, as len() counts it; json:parse-python writes
 * strings that way. Other malformed bytes are refused. */
static Atom *str_python_codepoints(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len, count = 0u;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    for (size_t at = 0u; at < len; count++) {
        uint32_t code, width;
        if (!cetta_utf8_decode_surrogatepass((const uint8_t *)text, len, at, &code, &width))
            return str_refuses(r, "StrMalformedUtf8V1", at);
        at += width;
    }
    Atom **items = malloc((count ? count : 1u) * sizeof(*items));
    if (!items)
        return str_expects(r, "memory for the code points");
    size_t index = 0u;
    for (size_t at = 0u; at < len; index++) {
        uint32_t code = 0u, width = 1u;
        (void)cetta_utf8_decode_surrogatepass((const uint8_t *)text, len, at, &code, &width);
        items[index] = atom_int(a, (int64_t)code);
        at += width;
    }
    Atom *result = atom_expr(a, items, count);
    free(items);
    return result;
}

/* The Python text of a list of code points, surrogates included, written as
 * UTF-8 extended by surrogatepass. */
static Atom *str_from_python_codepoints(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    Atom *const *items = NULL;
    CettaExprLen count = 0u;
    if (!atom_sequence_view(args[0], &items, &count))
        return str_expects(r, "expected a list of codepoints");
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    for (CettaExprLen k = 0u; k < count; k++) {
        Atom *item = items[k];
        if (!item || item->kind != ATOM_GROUNDED || item->ground.gkind != GV_INT ||
            item->ground.ival < 0 || item->ground.ival > 0x10ffff) {
            cetta_byte_buffer_free(&out);
            return str_refuses(r, "StrNotACodepointV1", (size_t)k);
        }
        uint8_t encoded[4];
        size_t width = cetta_utf8_encode((uint32_t)item->ground.ival, encoded);
        str_append(&out, (const char *)encoded, width);
    }
    return str_from_buffer(a, &out);
}

/* str.isprintable() of a code point: no category C* and no Z* but the space. */
static bool str_python_printable(uint32_t code) {
    if (code < 0x7fu) return code >= 0x20u;
    char major = cetta_unicode_category15_names[cetta_unicode_category15_values[str_category_run(code)]][0];
    return major != 'C' && major != 'Z';
}

/* CPython 3.12's repr() of a text over Unicode 15.0.0: in single quotes unless
 * it holds one and no double quote; the quote and the backslash escaped, tab,
 * newline and carriage return as \t \n \r, and every other character that is not
 * printable as \xhh, \uhhhh or \Uhhhhhhhh. The text is read as
 * str_python_codepoints reads it. */
static Atom *str_python_repr(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    char quote = len && memchr(text, '\'', len) && !memchr(text, '"', len) ? '"' : '\'';
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    str_append(&out, &quote, 1u);
    size_t kept = 0u;
    for (size_t at = 0u; at < len;) {
        uint32_t code, width;
        if (!cetta_utf8_decode_surrogatepass((const uint8_t *)text, len, at, &code, &width)) {
            cetta_byte_buffer_free(&out);
            return str_refuses(r, "StrMalformedUtf8V1", at);
        }
        char escape[12];
        int size = 0;
        if (code == (uint32_t)quote || code == '\\') size = snprintf(escape, sizeof(escape), "\\%c", (char)code);
        else if (code == '\t') size = snprintf(escape, sizeof(escape), "\\t");
        else if (code == '\n') size = snprintf(escape, sizeof(escape), "\\n");
        else if (code == '\r') size = snprintf(escape, sizeof(escape), "\\r");
        else if (str_python_printable(code)) size = 0;
        else if (code <= 0xffu) size = snprintf(escape, sizeof(escape), "\\x%02x", (unsigned)code);
        else if (code <= 0xffffu) size = snprintf(escape, sizeof(escape), "\\u%04x", (unsigned)code);
        else size = snprintf(escape, sizeof(escape), "\\U%08x", (unsigned)code);
        if (size > 0) {
            str_append(&out, text + kept, at - kept);
            str_append(&out, escape, (size_t)size);
            kept = at + width;
        }
        at += width;
    }
    str_append(&out, text + kept, len - kept);
    str_append(&out, &quote, 1u);
    return str_from_buffer(a, &out);
}

/* Percent-encoding (RFC 3986, section 2.1) as urllib.parse.quote has it: the
 * UTF-8 bytes of the text, each but the unreserved characters and the ASCII ones
 * of SAFE as %XX. */
static Atom *str_percent_encode(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text, *safe;
    size_t len, safe_len;
    if (!str_text(args[0], &text, &len) || !str_text(args[1], &safe, &safe_len))
        return str_expects(r, "expected text and the characters to keep");
    bool keep[256] = {false};
    for (int c = 0; c < 128; c++)
        keep[c] = (c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') ||
                  c == '-' || c == '.' || c == '_' || c == '~';
    for (size_t k = 0u; k < safe_len; k++)
        if (!((unsigned char)safe[k] & 0x80u)) keep[(unsigned char)safe[k]] = true;
    for (size_t at = 0u; at < len;) {
        uint32_t code, width;
        if (!cetta_utf8_decode_one((const uint8_t *)text, len, at, &code, &width))
            return str_refuses(r, "StrMalformedUtf8V1", at);
        at += width;
    }
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    for (size_t at = 0u; at < len; at++) {
        unsigned char byte = (unsigned char)text[at];
        char escape[4] = {'%', "0123456789ABCDEF"[byte >> 4], "0123456789ABCDEF"[byte & 15u], 0};
        if (keep[byte]) str_append(&out, text + at, 1u);
        else str_append(&out, escape, 3u);
    }
    return str_from_buffer(a, &out);
}

static int str_hex_digit(char c) {
    return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10
         : c >= 'A' && c <= 'F' ? c - 'A' + 10 : -1;
}

/* urllib.parse.unquote: each %XX its byte, any other % kept, and U+FFFD for each
 * maximal subpart that is not UTF-8. */
static Atom *str_percent_decode(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    CettaByteBuffer bytes, out;
    cetta_byte_buffer_init(&bytes);
    cetta_byte_buffer_init(&out);
    for (size_t at = 0u; at < len; at++) {
        int high = text[at] == '%' && at + 2u < len ? str_hex_digit(text[at + 1u]) : -1;
        int low = high >= 0 ? str_hex_digit(text[at + 2u]) : -1;
        char byte = low >= 0 ? (char)(high * 16 + low) : text[at];
        str_append(&bytes, &byte, 1u);
        if (low >= 0) at += 2u;
    }
    const uint8_t *raw = (const uint8_t *)bytes.bytes;
    for (size_t at = 0u; at < bytes.len;) {
        uint32_t code, width;
        if (cetta_utf8_decode_one(raw, bytes.len, at, &code, &width)) {
            str_append(&out, bytes.bytes + at, width);
            at += width;
        } else {
            str_append(&out, "\xef\xbf\xbd", 3u);
            at += cetta_utf8_maximal_subpart(raw, bytes.len, at);
        }
    }
    cetta_byte_buffer_free(&bytes);
    return str_from_buffer(a, &out);
}

static bool lower15_has(const uint32_t *starts, size_t count, uint32_t code) {
    size_t low = 0u, high = count;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (starts[middle] <= code) low = middle + 1u;
        else high = middle;
    }
    return low % 2u == 1u;
}

/* The full lowercase mapping of a code point other than U+03A3: its width,
 * and its code points in out (the code point itself when it has none). */
static uint8_t lower15_map(uint32_t code, uint32_t out[CETTA_PYTHON_LOWER15_WIDTH]) {
    size_t low = 0u, high = CETTA_PYTHON_LOWER15_MAPPINGS;
    while (low < high) {
        size_t middle = low + (high - low) / 2u;
        if (cetta_python_lower15_from[middle] < code) low = middle + 1u;
        else high = middle;
    }
    if (low < CETTA_PYTHON_LOWER15_MAPPINGS && cetta_python_lower15_from[low] == code) {
        uint8_t width = cetta_python_lower15_widths[low];
        for (uint8_t k = 0u; k < width; k++) out[k] = cetta_python_lower15_to[low][k];
        return width;
    }
    out[0] = code;
    return 1u;
}

/* Whether the first code point at or after `at` that is not case-ignorable is
 * cased; false at the end of the text. Malformed bytes end the scan; the
 * caller refuses them when it reaches them. */
static bool lower15_cased_follows(const char *text, size_t len, size_t at) {
    while (at < len) {
        uint32_t code, width;
        if (!cetta_utf8_decode_surrogatepass((const uint8_t *)text, len, at, &code, &width))
            return false;
        if (!lower15_has(cetta_python_lower15_ignorable_starts, CETTA_PYTHON_LOWER15_IGNORABLE_STARTS, code))
            return lower15_has(cetta_python_lower15_cased_starts, CETTA_PYTHON_LOWER15_CASED_STARTS, code);
        at += width;
    }
    return false;
}

/* CPython 3.12's str.lower of a Python text (UTF-8 extended by surrogatepass,
 * as str:python-codepoints reads it): full lowercase mappings over Unicode
 * 15.0.0, one code point to several included, and the Final_Sigma context of
 * U+03A3, as CPython's handle_capital_sigma decides it: final sigma when the
 * nearest code point before it that is not case-ignorable is cased and the
 * nearest one after it is not. Lone surrogates are kept. Not casefold.
 *
 * Two passes over the text, with no decoded copy: the first validates and
 * sizes the answer, the second writes it. Whether the code point before is
 * cased is carried along; for U+03A3 the scan forward stops at the first code
 * point that is not case-ignorable, so each run of case-ignorable code points
 * is scanned for at most one sigma and the work stays linear. An answer that
 * cannot fit a string is refused before anything is allocated for it. */
static Atom *str_python_lower(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    uint64_t total = 0u;
    char *out = NULL;
    size_t written = 0u;
    for (int pass = 0; pass < 2; pass++) {
        bool cased_before = false;
        for (size_t at = 0u; at < len;) {
            uint32_t code, width;
            if (!cetta_utf8_decode_surrogatepass((const uint8_t *)text, len, at, &code, &width))
                return str_refuses(r, "StrMalformedUtf8V1", at);
            uint32_t mapped[CETTA_PYTHON_LOWER15_WIDTH];
            uint8_t count = 1u;
            if (code == 0x03A3u)
                mapped[0] = cased_before && !lower15_cased_follows(text, len, at + width) ? 0x03C2u : 0x03C3u;
            else
                count = lower15_map(code, mapped);
            for (uint8_t m = 0u; m < count; m++) {
                uint8_t encoded[4];
                size_t bytes = cetta_utf8_encode(mapped[m], encoded);
                if (pass == 0) {
                    total += bytes;
                } else {
                    memcpy(out + written, encoded, bytes);
                    written += bytes;
                }
            }
            if (!lower15_has(cetta_python_lower15_ignorable_starts, CETTA_PYTHON_LOWER15_IGNORABLE_STARTS, code))
                cased_before = lower15_has(cetta_python_lower15_cased_starts, CETTA_PYTHON_LOWER15_CASED_STARTS, code);
            at += width;
        }
        if (pass == 0) {
            if (total > CETTA_STRING_BYTES_MAX)
                return str_expects(r, "expected a text whose lowercase fits a string");
            out = malloc((size_t)total + 1u);
            if (!out)
                return str_expects(r, "memory for the lowercase text");
        }
    }
    Atom *result = atom_string_n(a, out, written);
    free(out);
    return result;
}

/* A Python text (UTF-8 extended by surrogatepass, as str:python-codepoints
 * and str:python-lower read it) with each code point mapped on its own, to as
 * many as three. Lone surrogates are kept; other malformed bytes are refused
 * with StrMalformedUtf8V1. */
static Atom *str_python_case(Arena *a, Atom *const *args, CettaStrRefusal *r,
                             const CettaPythonCase15 *rows, size_t count) {
    const char *text;
    size_t len;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    size_t written = 0u;
    char *out = len < SIZE_MAX / CETTA_PYTHON_CASE15_GROWTH ? malloc(CETTA_PYTHON_CASE15_GROWTH * len + 1u) : NULL;
    for (size_t at = 0u; out && at < len;) {
        uint32_t code, width;
        if (!cetta_utf8_decode_surrogatepass((const uint8_t *)text, len, at, &code, &width)) {
            free(out);
            return str_refuses(r, "StrMalformedUtf8V1", at);
        }
        at += width;
        size_t low = 0u, high = count;
        while (low < high) {
            size_t middle = low + (high - low) / 2u;
            if (rows[middle].from < code) low = middle + 1u;
            else high = middle;
        }
        uint32_t mapped[3] = {code, 0u, 0u};
        if (low < count && rows[low].from == code) memcpy(mapped, rows[low].to, sizeof(mapped));
        for (size_t k = 0u; k < 3u && (k == 0u || mapped[k]); k++)
            written += cetta_utf8_encode(mapped[k], (uint8_t *)out + written);
    }
    Atom *result = out && written <= CETTA_STRING_BYTES_MAX ? atom_string_n(a, out, written) : NULL;
    free(out);
    return result ? result : str_expects(r, "expected a text whose mapping fits a string");
}

/* CPython 3.12's str.casefold and str.upper (Unicode 15.0.0). */
static Atom *str_python_casefold(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_python_case(a, args, r, cetta_python_casefold15, CETTA_PYTHON_CASEFOLD15_ROWS);
}

static Atom *str_python_upper(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_python_case(a, args, r, cetta_python_upper15, CETTA_PYTHON_UPPER15_ROWS);
}

static Atom *str_unicode_version(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    (void)args;
    (void)r;
    return atom_string(a, cetta_unicode_category15_version);
}

/* The codepoints of a text as a list value of one-codepoint strings, so that
 * [$c | $rest] matches over its characters. */
static Atom *str_codepoints(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len, count = 0u, bad = 0u;
    CettaUtf8Unit *units = NULL;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    if (!cetta_utf8_units_in(text, len, &units, &count, &bad, true))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    Atom **items = arena_alloc(a, sizeof(Atom *) * (count ? count : 1u));
    for (size_t k = 0u; k < count; k++)
        items[k] = atom_string_n(a, text + units[k].offset, units[k].width);
    free(units);
    return atom_list(a, items, (CettaExprLen)count);
}

/* One string from a list or expression of codepoints, each a one-codepoint
 * string or an integer scalar value, in one allocation. */
static Atom *str_from_codepoints(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    Atom *const *items = NULL;
    CettaExprLen count = 0u;
    if (!atom_sequence_view(args[0], &items, &count))
        return str_expects(r, "expected a list of codepoints");
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    for (CettaExprLen k = 0u; k < count; k++) {
        Atom *item = items[k];
        size_t one = 0u;
        if (item && item->kind == ATOM_GROUNDED && item->ground.gkind == GV_INT &&
            item->ground.ival >= 0 && item->ground.ival <= 0x10ffff &&
            cetta_utf8_scalar_valid((uint32_t)item->ground.ival)) {
            uint8_t encoded[4];
            size_t width = cetta_utf8_encode((uint32_t)item->ground.ival, encoded);
            str_append(&out, (const char *)encoded, width);
        } else if (item && item->kind == ATOM_GROUNDED &&
                   item->ground.gkind == GV_STRING &&
                   cetta_utf8_count(item->ground.sval, item->ground.slen, &one, NULL) &&
                   one == 1u) {
            str_append(&out, item->ground.sval, item->ground.slen);
        } else {
            cetta_byte_buffer_free(&out);
            return str_refuses(r, "StrNotACodepointV1", (size_t)k);
        }
    }
    return str_from_buffer(a, &out);
}

/* ── spelling ──────────────────────────────────────────────────────────── */

static Atom *str_spelled(Arena *a, Atom *text_arg, const CettaCharClass *initial,
                         const CettaCharClass *rest, CettaStrRefusal *r) {
    const char *text;
    size_t len, bad = 0u;
    bool holds = false;
    if (!str_text(text_arg, &text, &len))
        return str_expects(r, "expected text argument");
    if (!cetta_utf8_spelled_in(text, len, initial, rest, &holds, &bad, true))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    return holds ? atom_true(a) : atom_false(a);
}

static bool str_class(Atom *arg, CettaCharClass *out) {
    return arg && arg->kind == ATOM_SYMBOL &&
           cetta_char_class_from_name(atom_name_cstr(arg), out);
}

/* Whether every codepoint of a text is in a class; the empty text is. */
static Atom *str_all_in(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    CettaCharClass cls;
    if (!str_class(args[0], &cls))
        return str_expects(r, "expected a character class and text");
    return str_spelled(a, args[1], NULL, &cls, r);
}

/* Whether the first codepoint of a text is in a class; the empty text has
 * none. */
static Atom *str_initial_in(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    CettaCharClass cls;
    if (!str_class(args[0], &cls))
        return str_expects(r, "expected a character class and text");
    return str_spelled(a, args[1], &cls, NULL, r);
}

static const CettaCharClass str_class_alnum = CETTA_CHAR_CLASS_ALNUM;
static const CettaCharClass str_class_lower = CETTA_CHAR_CLASS_LOWER;
static const CettaCharClass str_class_upper = CETTA_CHAR_CLASS_UPPER;
static const CettaCharClass str_class_word = CETTA_CHAR_CLASS_WORD;

static Atom *str_alphanumeric(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_spelled(a, args[0], NULL, &str_class_alnum, r);
}

static Atom *str_lower_initial(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_spelled(a, args[0], &str_class_lower, NULL, r);
}

static Atom *str_upper_initial(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_spelled(a, args[0], &str_class_upper, NULL, r);
}

/* A lower word is a lower-case letter followed by word characters, and an
 * upper word an upper-case one: the spellings of TPTP's lower_word and
 * upper_word. */
static Atom *str_lower_word(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_spelled(a, args[0], &str_class_lower, &str_class_word, r);
}

static Atom *str_upper_word(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_spelled(a, args[0], &str_class_upper, &str_class_word, r);
}

/* ── conversions ───────────────────────────────────────────────────────── */

/* A symbol spelled by a string: nonempty UTF-8 without NUL. */
static Atom *str_to_symbol(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len, bad = 0u;
    if (!str_string(args[0], &text, &len))
        return str_expects(r, "expected a string");
    const char *nul = memchr(text, '\0', len);
    if (len == 0u)
        return str_refuses(r, "StrEmptySymbolV1", 0u);
    if (nul)
        return str_refuses(r, "StrNulInSymbolV1", (size_t)(nul - text));
    if (!cetta_utf8_count(text, len, NULL, &bad))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    return atom_symbol_data(a, text);
}

static Atom *str_from_symbol(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    if (!args[0] || args[0]->kind != ATOM_SYMBOL)
        return str_expects(r, "expected a symbol");
    const char *name = atom_name_cstr(args[0]);
    return atom_string(a, name ? name : "");
}

/* A number from its whole decimal spelling: an integer of any size, or a
 * float with a point or an exponent, rounded to the nearest double.  Any
 * other text, trailing text, and a float beyond the finite doubles are
 * refused. */
static Atom *str_to_number(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    if (!str_string(args[0], &text, &len))
        return str_expects(r, "expected a string");
    size_t i = 0u;
    bool negative = i < len && text[i] == '-';
    if (i < len && (negative || text[i] == '+'))
        i++;
    size_t digits_start = i;
    uint64_t magnitude = 0u;
    uint64_t limit = negative
        ? (uint64_t)INT64_MAX + UINT64_C(1)
        : (uint64_t)INT64_MAX;
    bool fits_int64 = true;
    while (i < len && text[i] >= '0' && text[i] <= '9') {
        uint64_t digit = (uint64_t)(text[i] - '0');
        if (fits_int64) {
            if (magnitude > (limit - digit) / UINT64_C(10))
                fits_int64 = false;
            else
                magnitude = magnitude * UINT64_C(10) + digit;
        }
        i++;
    }
    if (i > digits_start && i == len) {
        if (fits_int64) {
            int64_t value = negative
                ? magnitude == (uint64_t)INT64_MAX + UINT64_C(1)
                    ? INT64_MIN : -(int64_t)magnitude
                : (int64_t)magnitude;
            return atom_int(a, value);
        }
        char *copy = arena_alloc(a, len + 1u);
        memcpy(copy, text, len);
        copy[len] = '\0';
        return atom_bigint(a, copy[0] == '+' ? copy + 1 : copy);
    }
    bool saw_digit = i > digits_start;
    if (i < len && text[i] == '.') {
        i++;
        while (i < len && text[i] >= '0' && text[i] <= '9') {
            i++;
            saw_digit = true;
        }
    }
    if (saw_digit && i < len && (text[i] == 'e' || text[i] == 'E')) {
        size_t exponent = i + 1u;
        if (exponent < len && (text[exponent] == '-' || text[exponent] == '+'))
            exponent++;
        size_t exponent_digits = exponent;
        while (exponent < len && text[exponent] >= '0' && text[exponent] <= '9')
            exponent++;
        if (exponent > exponent_digits)
            i = exponent;
    }
    if (!saw_digit || i != len)
        return str_refuses(r, "StrNotANumberV1", i);
    char *copy = arena_alloc(a, len + 1u);
    memcpy(copy, text, len);
    copy[len] = '\0';
    double value = strtod(copy, NULL);
    if (isinf(value))
        return str_refuses(r, "StrNumberOutOfRangeV1", 0u);
    return atom_float(a, value);
}

static Atom *str_from_number(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    if (!args[0] || args[0]->kind != ATOM_GROUNDED ||
        (args[0]->ground.gkind != GV_INT && args[0]->ground.gkind != GV_FLOAT &&
         args[0]->ground.gkind != GV_BIGINT && args[0]->ground.gkind != GV_RATIONAL))
        return str_expects(r, "expected a number");
    return atom_string(a, atom_to_parseable_string(a, args[0]));
}

/* ── sets ──────────────────────────────────────────────────────────────── */

static int str_atom_order(const void *left, const void *right) {
    return atom_string_compare(*(Atom *const *)left, *(Atom *const *)right);
}

/* A string set built once: its distinct members in byte order, a value that
 * can be bound and shared; membership searches it without rebuilding it. */
static Atom *str_set(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    Atom *const *items = NULL;
    CettaExprLen count = 0u;
    if (!atom_sequence_view(args[0], &items, &count))
        return str_expects(r, "expected a list of strings");
    Atom **members = arena_alloc(a, sizeof(Atom *) * (count ? count : 1u));
    for (CettaExprLen k = 0u; k < count; k++) {
        if (!items[k] || items[k]->kind != ATOM_GROUNDED ||
            items[k]->ground.gkind != GV_STRING)
            return str_expects(r, "expected a list of strings");
        members[k] = items[k];
    }
    qsort(members, count, sizeof(Atom *), str_atom_order);
    CettaExprLen distinct = 0u;
    for (CettaExprLen k = 0u; k < count; k++) {
        if (distinct == 0u || !atom_string_equal(members[distinct - 1u], members[k]))
            members[distinct++] = members[k];
    }
    return atom_expr2(a, atom_symbol(a, "StrSetV1"), atom_list(a, members, distinct));
}

static Atom *str_set_member(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    Atom *const *members = NULL;
    CettaExprLen count = 0u;
    Atom *set = args[0];
    if (!set || set->kind != ATOM_EXPR || set->expr.len != 2u ||
        !atom_is_symbol(set->expr.elems[0], "StrSetV1") ||
        !atom_is_list(set->expr.elems[1]) ||
        !atom_sequence_view(set->expr.elems[1], &members, &count) ||
        !str_text(args[1], &text, &len))
        return str_expects(r, "expected a string set and text");
    CettaExprLen low = 0u, high = count;
    while (low < high) {
        CettaExprLen middle = low + (high - low) / 2u;
        Atom *member = members[middle];
        if (!member || member->kind != ATOM_GROUNDED || member->ground.gkind != GV_STRING)
            return str_expects(r, "expected a string set and text");
        int order = cetta_bytes_compare(member->ground.sval, member->ground.slen,
                                        text, len);
        if (order == 0)
            return atom_true(a);
        if (order < 0)
            low = middle + 1u;
        else
            high = middle;
    }
    return atom_false(a);
}

/* ── quoting ───────────────────────────────────────────────────────────── */

static Atom *str_quote(Arena *a, Atom *const *args, CettaStrRefusal *r, bool escape) {
    const char *text;
    size_t len, bad = 0u;
    CettaQuotingScheme scheme;
    if (!args[0] || args[0]->kind != ATOM_SYMBOL ||
        !cetta_quoting_scheme_from_name(atom_name_cstr(args[0]), &scheme) ||
        !str_string(args[1], &text, &len))
        return str_expects(r, "expected a quoting scheme and a string");
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    bool ok = escape ? cetta_string_escape(scheme, text, len, &out, &bad)
                     : cetta_string_unescape(scheme, text, len, &out, &bad);
    if (!ok) {
        cetta_byte_buffer_free(&out);
        return str_refuses(r, escape ? "StrUnrepresentableV1" : "StrInvalidEscapeV1", bad);
    }
    return str_from_buffer(a, &out);
}

static Atom *str_escape(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_quote(a, args, r, true);
}

static Atom *str_unescape(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_quote(a, args, r, false);
}

/* The SHA-256 digest of the text's bytes, as 64 lowercase hex digits. */
static Atom *str_sha256(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    char digest[65];
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    cetta_native_sha256_hex((const uint8_t *)text, len, digest);
    return atom_string(a, digest);
}

/* A length-framed SHA-256 fold. Snapshotting the state makes all prefix
 * digests linear in input bytes, without rebuilding earlier concatenations.
 * Each record contributes its byte length as U64 big endian, then its bytes. */
static Atom *str_sha256_chain(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *seed;
    size_t seed_len;
    Atom *const *records = NULL; CettaExprLen count = 0u;
    if (!str_text(args[0], &seed, &seed_len) || !atom_sequence_view(args[1], &records, &count))
        return str_expects(r, "expected initial text and an expression of text records");
    uint64_t total = seed_len;
    if (total > UINT64_MAX / 8u) return str_refuses(r, "StrCapacityV1", 0u);
    for (CettaExprLen i = 0; i < count; ++i) {
        const char *bytes; size_t len;
        if (!str_text(records[i], &bytes, &len))
            return str_expects(r, "expected text record");
        if (total > UINT64_MAX / 8u - 8u || len > UINT64_MAX / 8u - 8u - total)
            return str_refuses(r, "StrCapacityV1", i);
        total += 8u + len;
    }
    if ((size_t)count > SIZE_MAX / sizeof(Atom *))
        return str_refuses(r, "StrCapacityV1", 0u);
    Atom **rows = count ? malloc(count * sizeof(*rows)) : NULL;
    if (count && !rows) return str_refuses(r, "StrCapacityV1", 0u);
    CettaNativeSha256 state, copy;
    cetta_native_sha256_init(&state);
    cetta_native_sha256_update(&state, (const uint8_t *)seed, seed_len);
    char digest[65];
    copy = state; cetta_native_sha256_finish_hex(&copy, digest);
    Atom *initial = atom_string(a, digest);
    for (CettaExprLen i = 0; i < count; ++i) {
        const char *bytes = NULL; size_t len = 0u;
        if (!str_text(records[i], &bytes, &len)) {
            free(rows); return str_expects(r, "expected text record");
        }
        uint64_t width = len; uint8_t header[8];
        for (size_t j = 0; j < 8u; ++j) { header[7u-j] = (uint8_t)width; width >>= 8u; }
        cetta_native_sha256_update(&state, header, sizeof(header));
        cetta_native_sha256_update(&state, (const uint8_t *)bytes, len);
        copy = state; cetta_native_sha256_finish_hex(&copy, digest);
        Atom *prefix = atom_string(a, digest);
        cetta_native_sha256_hex((const uint8_t *)bytes, len, digest);
        Atom *row[] = {atom_int(a, (int64_t)len), atom_string(a, digest), prefix};
        rows[i] = atom_expr(a, row, 3u);
    }
    Atom *all = atom_expr(a, rows, (uint32_t)count);
    free(rows);
    return atom_expr3(a, atom_symbol(a, "Sha256ChainV1"), initial, all);
}

/* ASCII letters in lower case; every other byte unchanged. */
static Atom *str_lower(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    char *out = arena_alloc(a, len + 1u);
    for (size_t i = 0u; i < len; i++)
        out[i] = text[i] >= 'A' && text[i] <= 'Z' ? (char)(text[i] + 32) : text[i];
    out[len] = '\0';
    return atom_string_n(a, out, len);
}

/* The width of the character at text[i]: a well-formed UTF-8 sequence, or one
 * byte for a byte that does not begin one.  Unlike the codepoint operations,
 * the char operations take any bytes, so a cut never fails on stray input. */
static size_t str_char_width(const char *text, size_t len, size_t i) {
    unsigned char c = (unsigned char)text[i];
    size_t width = c < 0x80u ? 1u : (c >> 5) == 6u ? 2u
        : (c >> 4) == 14u ? 3u : (c >> 3) == 30u ? 4u : 1u;
    for (size_t k = 1u; k < width; k++)
        if (i + k >= len || (((unsigned char)text[i + k]) & 0xc0u) != 0x80u)
            return 1u;
    return width;
}

static Atom *str_char_length(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len, count = 0u;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    for (size_t i = 0u; i < len; i += str_char_width(text, len, i))
        count++;
    return atom_int(a, (int64_t)count);
}

/* Characters start up to end; offsets past the text are clamped to it. */
static Atom *str_char_slice(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len, start, stop, count = 0u, from = 0u, to = 0u, i = 0u;
    if (!str_text(args[0], &text, &len) || !str_offset(args[1], &start) ||
        !str_offset(args[2], &stop))
        return str_expects(r, "expected text, non-negative start, non-negative end");
    if (stop < start)
        stop = start;
    from = to = len;
    for (;;) {
        if (count == start && from == len)
            from = i;
        if (count == stop) {
            to = i;
            break;
        }
        if (i >= len)
            break;
        i += str_char_width(text, len, i);
        count++;
    }
    if (from > to)
        from = to;
    return atom_string_n(a, text + from, to - from);
}

/* Text envelopes, not evaluated syntax. Quotes and backslash escapes shield
 * parentheses. A stray close parenthesis is outside text; an unfinished form
 * or quote leaves the whole input unchanged. No comments or reader macros are
 * interpreted. Whitespace is the Unicode 15 Python str.isspace set. */
static bool str_python_space(uint32_t c) {
    return (c >= 9u && c <= 13u) || (c >= 0x1cu && c <= 0x20u) ||
        c == 0x85u || c == 0xa0u || c == 0x1680u ||
        (c >= 0x2000u && c <= 0x200au) || c == 0x2028u ||
        c == 0x2029u || c == 0x202fu || c == 0x205fu || c == 0x3000u;
}

/* Unicode encodes each set of decimal digits as ten consecutive code points
 * from zero, so a digit's value is its place in its run, modulo ten. */
size_t cetta_python_number_ascii(const char *text, size_t len, char *out) {
    size_t written = 0u;
    for (size_t at = 0u; at < len;) {
        uint32_t code, width;
        if (!cetta_utf8_decode_one((const uint8_t *)text, len, at, &code, &width)) {
            out[written++] = '?';
            break;
        }
        at += width;
        if (code < 127u || str_python_space(code)) {
            out[written++] = code < 127u ? (char)code : ' ';
            continue;
        }
        size_t run = str_category_run(code);
        if (strcmp(cetta_unicode_category15_names[cetta_unicode_category15_values[run]], "Nd") != 0) {
            out[written++] = '?';
            break;
        }
        out[written++] = (char)('0' + (code - cetta_unicode_category15_starts[run]) % 10u);
    }
    return written;
}

/* Python's strip over Unicode scalars; default whitespace differs from the
 * C-locale byte trim. A character set is a set, never a prefix or suffix. */
static Atom *str_strip_python(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text, *characters = NULL; size_t len, characters_len = 0u;
    bool whitespace = atom_is_symbol(args[1], "PythonWhitespace");
    if (!str_text(args[0], &text, &len) ||
        (!whitespace && !str_text(args[1], &characters, &characters_len)))
        return str_expects(r, "expected text and whitespace or a character set");
    for (size_t at = 0; at < characters_len;) {
        uint32_t c, width;
        if (!cetta_utf8_decode_one((const uint8_t *)characters, characters_len, at, &c, &width))
            return str_refuses(r, "StrMalformedUtf8V1", at);
        at += width;
    }
    size_t first = len, last = len;
    for (size_t at = 0; at < len;) {
        uint32_t c, width;
        if (!cetta_utf8_decode_one((const uint8_t *)text, len, at, &c, &width))
            return str_refuses(r, "StrMalformedUtf8V1", at);
        bool member = whitespace && str_python_space(c);
        if (characters_len) {
            CettaByteMatches matches = cetta_byte_matches(characters, characters_len, text + at, width);
            member = cetta_byte_match_next(&matches, false) != NULL;
        }
        if (!member) { if (first == len) first = at; last = at + width; }
        at += width;
    }
    return atom_string_n(a, text + first, last - first);
}

static size_t str_envelope_skip_space(const char *text, size_t at, size_t end) {
    while (at < end) {
        uint32_t c, width;
        if (!cetta_utf8_decode_one((const uint8_t *)text, end, at, &c, &width) ||
            !str_python_space(c)) break;
        at += width;
    }
    return at;
}

/* 1: a complete form, 0: end, -1: unfinished text. Bytes are prevalidated. */
static int str_envelope_next(const char *text, size_t *cursor, size_t end,
                              size_t *start, size_t *stop) {
    size_t depth = 0u;
    bool quoted = false;
    while (*cursor < end) {
        size_t at = (*cursor)++;
        char c = text[at];
        if (quoted) {
            if (c == '\\') { if (*cursor < end) ++*cursor; }
            else if (c == '"') quoted = false;
        } else if (c == '"') quoted = true;
        else if (c == '(') {
            if (!depth) *start = at;
            depth++;
        } else if (c == ')' && depth && --depth == 0u) {
            *stop = *cursor;
            return 1;
        }
    }
    return depth || quoted ? -1 : 0;
}

static bool str_envelope_children(const char *text, size_t at, size_t end) {
    for (;;) {
        at = str_envelope_skip_space(text, at, end);
        if (at == end) return true;
        if (text[at] != '(') return false;
        size_t start = 0u, stop = 0u;
        if (str_envelope_next(text, &at, end, &start, &stop) != 1) return false;
    }
}

typedef struct { size_t at, end, depth; } StrEnvelopeFrame;

static Atom *str_unwrap_envelopes(Arena *arena, Atom *const *args,
                                   CettaStrRefusal *r) {
    const char *text, *head;
    size_t len, head_len, limit, bad;
    if (!str_text(args[0], &text, &len) || !str_text(args[1], &head, &head_len) ||
        !str_offset(args[2], &limit))
        return str_expects(r, "expected text, envelope head and nonnegative depth");
    if (!cetta_utf8_count(text, len, NULL, &bad) ||
        !cetta_utf8_count(head, head_len, NULL, &bad))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    if (!head_len) return str_expects(r, "expected a nonempty envelope head");
    for (size_t at = 0u; at < head_len;) {
        uint32_t c, width;
        if (!cetta_utf8_decode_one((const uint8_t *)head, head_len, at, &c, &width))
            return str_refuses(r, "StrMalformedUtf8V1", at);
        if (str_python_space(c) || c == '(' || c == ')' || c == '"')
            return str_expects(r, "expected a single envelope head word");
        at += width;
    }
    size_t at = 0u, start = 0u, stop = 0u;
    int status;
    while ((status = str_envelope_next(text, &at, len, &start, &stop)) == 1) {}
    if (status < 0 || !limit) return atom_string_n(arena, text, len);

    size_t capacity = 8u, count = 1u, emitted = 0u;
    StrEnvelopeFrame *frames = malloc(capacity * sizeof(*frames));
    CettaByteBuffer output;
    cetta_byte_buffer_init(&output);
    bool ok = frames && cetta_byte_buffer_append_byte(&output, '(');
    bool changed = false;
    if (frames) frames[0] = (StrEnvelopeFrame){0u, len, 0u};
    while (ok && count) {
        StrEnvelopeFrame *frame = &frames[count - 1u];
        if (str_envelope_next(text, &frame->at, frame->end, &start, &stop) != 1) {
            count--;
            continue;
        }
        size_t child_at = str_envelope_skip_space(text, start + 1u, stop - 1u);
        bool named = head_len <= stop - 1u - child_at &&
            memcmp(text + child_at, head, head_len) == 0 &&
            (child_at + head_len == stop - 1u ||
             str_envelope_skip_space(text, child_at + head_len, stop - 1u) > child_at + head_len);
        bool container = child_at < stop - 1u && text[child_at] == '(';
        if (named) child_at = str_envelope_skip_space(text, child_at + head_len, stop - 1u);
        if (frame->depth < limit && (named || container) &&
            str_envelope_children(text, child_at, stop - 1u)) {
            size_t depth = frame->depth + 1u;
            changed |= named;
            if (count == capacity) {
                if (capacity > SIZE_MAX / 2u / sizeof(*frames)) { ok = false; break; }
                size_t next = capacity * 2u;
                StrEnvelopeFrame *grown = realloc(frames, next * sizeof(*frames));
                if (!grown) { ok = false; break; }
                frames = grown; capacity = next;
            }
            frames[count++] = (StrEnvelopeFrame){child_at, stop - 1u, depth};
        } else {
            ok = (!emitted || cetta_byte_buffer_append_byte(&output, ' ')) &&
                 cetta_byte_buffer_append(&output, text + start, stop - start);
            emitted++;
        }
    }
    free(frames);
    if (ok) ok = cetta_byte_buffer_append_byte(&output, ')');
    if (!ok) {
        cetta_byte_buffer_free(&output);
        return str_refuses(r, "StrCapacityV1", 0u);
    }
    if (changed) return str_from_buffer(arena, &output);
    cetta_byte_buffer_free(&output);
    return atom_string_n(arena, text, len);
}

static Atom *str_codepoint_values(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len, count = 0u, bad = 0u;
    CettaUtf8Unit *units = NULL;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    if (!cetta_utf8_units_in(text, len, &units, &count, &bad, true))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    Atom **items = arena_alloc(a, sizeof(Atom *) * (count ? count : 1u));
    for (size_t k = 0u; k < count; k++)
        items[k] = atom_int(a, (int64_t)units[k].scalar);
    free(units);
    return atom_list(a, items, (CettaExprLen)count);
}

static bool str_u64_arg(Atom *arg, uint64_t *out) {
    if (!arg || arg->kind != ATOM_GROUNDED)
        return false;
    if (arg->ground.gkind == GV_INT) {
        if (arg->ground.ival < 0)
            return false;
        *out = (uint64_t)arg->ground.ival;
        return true;
    }
    if (arg->ground.gkind != GV_BIGINT)
        return false;
#if CETTA_BUILD_WITH_GMP
    mpz_t z;
    mpz_init(z);
    bool ok = atom_bigint_get_mpz(arg, z) && mpz_sgn(z) >= 0 && mpz_sizeinbase(z, 2) <= 64u;
    if (ok) {
        uint64_t v = 0u;
        size_t words = 0u;
        mpz_export(&v, &words, -1, sizeof(v), 0, 0, z);
        *out = words ? v : 0u;
    }
    mpz_clear(z);
    return ok;
#else
    const char *text = atom_bigint_cstr(arg);
    if (!text || !*text || *text == '-' || *text == '+')
        return false;
    uint64_t v = 0u;
    for (const char *c = text; *c; c++) {
        if (*c < '0' || *c > '9')
            return false;
        uint64_t digit = (uint64_t)(*c - '0');
        if (v > (UINT64_MAX - digit) / 10u)
            return false;
        v = v * 10u + digit;
    }
    *out = v;
    return true;
#endif
}

#define STR_SIP_ROTATE(x, b) (uint64_t)(((x) << (b)) | ((x) >> (64 - (b))))
#define STR_SIP_HALF_ROUND(a, b, c, d, s, t) \
    a += b; c += d;                          \
    b = STR_SIP_ROTATE(b, s) ^ a;            \
    d = STR_SIP_ROTATE(d, t) ^ c;            \
    a = STR_SIP_ROTATE(a, 32);
#define STR_SIP_ROUND(v0, v1, v2, v3)                \
    STR_SIP_HALF_ROUND(v0, v1, v2, v3, 13, 16);      \
    STR_SIP_HALF_ROUND(v2, v1, v0, v3, 17, 21);

static uint64_t str_siphash13_bytes(uint64_t k0, uint64_t k1, const uint8_t *in, size_t len) {
    uint64_t b = (uint64_t)len << 56;
    uint64_t v0 = k0 ^ 0x736f6d6570736575ULL;
    uint64_t v1 = k1 ^ 0x646f72616e646f6dULL;
    uint64_t v2 = k0 ^ 0x6c7967656e657261ULL;
    uint64_t v3 = k1 ^ 0x7465646279746573ULL;
    while (len >= 8u) {
        uint64_t mi = 0u;
        for (size_t k = 0u; k < 8u; k++)
            mi |= (uint64_t)in[k] << (8u * k);
        in += 8u;
        len -= 8u;
        v3 ^= mi;
        STR_SIP_ROUND(v0, v1, v2, v3);
        v0 ^= mi;
    }
    uint64_t t = 0u;
    for (size_t k = 0u; k < len; k++)
        t |= (uint64_t)in[k] << (8u * k);
    b |= t;
    v3 ^= b;
    STR_SIP_ROUND(v0, v1, v2, v3);
    v0 ^= b;
    v2 ^= 0xff;
    STR_SIP_ROUND(v0, v1, v2, v3);
    STR_SIP_ROUND(v0, v1, v2, v3);
    STR_SIP_ROUND(v0, v1, v2, v3);
    return (v0 ^ v1) ^ (v2 ^ v3);
}

static Atom *str_siphash13(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    uint64_t k0 = 0u, k1 = 0u;
    const char *text;
    size_t len, count = 0u, bad = 0u;
    CettaUtf8Unit *units = NULL;
    if (!str_u64_arg(args[0], &k0) || !str_u64_arg(args[1], &k1))
        return str_expects(r, "expected two keys from 0 to 2^64 - 1 and a text");
    if (!str_text(args[2], &text, &len))
        return str_expects(r, "expected two keys from 0 to 2^64 - 1 and a text");
    if (!cetta_utf8_units_in(text, len, &units, &count, &bad, true))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    if (count == 0u) {
        free(units);
        return atom_int(a, 0);
    }
    uint32_t max = 0u;
    for (size_t k = 0u; k < count; k++)
        if (units[k].scalar > max)
            max = units[k].scalar;
    size_t width = max < 0x100u ? 1u : max < 0x10000u ? 2u : 4u;
    uint8_t *buf = malloc(count * width);
    if (!buf) {
        free(units);
        return str_expects(r, "expected a text that fits in memory");
    }
    for (size_t k = 0u; k < count; k++)
        for (size_t j = 0u; j < width; j++)
            buf[k * width + j] = (uint8_t)(units[k].scalar >> (8u * j));
    uint64_t h = str_siphash13_bytes(k0, k1, buf, count * width);
    free(buf);
    free(units);
#if CETTA_BUILD_WITH_GMP
    mpz_t z;
    mpz_init(z);
    mpz_import(z, 1, -1, sizeof(h), 0, 0, &h);
    return atom_bigint_take_mpz(a, z);
#else
    char digits[24];
    snprintf(digits, sizeof digits, "%llu", (unsigned long long)h);
    return atom_bigint(a, digits);
#endif
}

static Atom *str_byte_values(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text argument");
    Atom **items = arena_alloc(a, sizeof(Atom *) * (len ? len : 1u));
    for (size_t k = 0u; k < len; k++)
        items[k] = atom_int(a, (int64_t)(unsigned char)text[k]);
    return atom_list(a, items, (CettaExprLen)len);
}

static Atom *str_from_bytes(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    Atom *const *items = NULL;
    CettaExprLen count = 0u;
    if (!atom_sequence_view(args[0], &items, &count))
        return str_expects(r, "expected a list of byte values");
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    for (CettaExprLen k = 0u; k < count; k++) {
        Atom *item = items[k];
        if (!item || item->kind != ATOM_GROUNDED || item->ground.gkind != GV_INT ||
            item->ground.ival < 0 || item->ground.ival > 255) {
            cetta_byte_buffer_free(&out);
            return str_refuses(r, "StrNotAByteV1", (size_t)k);
        }
        char byte = (char)(uint8_t)item->ground.ival;
        str_append(&out, &byte, 1u);
    }
    return str_from_buffer(a, &out);
}

static Atom *str_from_codepoints_generalized(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    Atom *const *items = NULL;
    CettaExprLen count = 0u;
    if (!atom_sequence_view(args[0], &items, &count))
        return str_expects(r, "expected a list of codepoints");
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    for (CettaExprLen k = 0u; k < count; k++) {
        Atom *item = items[k];
        if (!(item && item->kind == ATOM_GROUNDED && item->ground.gkind == GV_INT &&
              item->ground.ival >= 0 && item->ground.ival <= 0x10ffff)) {
            cetta_byte_buffer_free(&out);
            return str_refuses(r, "StrNotACodepointV1", (size_t)k);
        }
        uint8_t encoded[4];
        size_t width = cetta_utf8_encode((uint32_t)item->ground.ival, encoded);
        str_append(&out, (const char *)encoded, width);
    }
    return str_from_buffer(a, &out);
}

typedef struct {
    uint32_t first;
    uint64_t props;
} CettaUnicodeRange;

typedef struct {
    uint32_t cp;
    uint16_t at;
    uint8_t len;
} CettaUnicodeMapping;

#include "generated/unicode_tables_v1.generated.h"

#define UNICODE_COUNT(table) (sizeof(table) / sizeof((table)[0]))

static size_t unicode_range(uint32_t cp) {
    size_t lo = 0u, hi = UNICODE_COUNT(cetta_unicode_ranges);
    while (hi - lo > 1u) {
        size_t mid = lo + (hi - lo) / 2u;
        if (cetta_unicode_ranges[mid].first <= cp)
            lo = mid;
        else
            hi = mid;
    }
    return lo;
}

static uint64_t unicode_props(uint32_t cp) {
    return cetta_unicode_ranges[unicode_range(cp)].props;
}

int cetta_str_decimal_value(uint32_t cp) {
    if (cp < 128u)
        return cp >= '0' && cp <= '9' ? (int)(cp - '0') : -1;
    size_t i = unicode_range(cp);
    if (!(cetta_unicode_ranges[i].props & CETTA_UNICODE_ND))
        return -1;
    /* A run may contain several adjacent sets of ten digits, and a
     * property other than general category may split a run. */
    while (i && (cetta_unicode_ranges[i - 1].props & CETTA_UNICODE_ND))
        --i;
    return (int)((cp - cetta_unicode_ranges[i].first) % 10u);
}

static const CettaUnicodeMapping *unicode_mapping(const CettaUnicodeMapping *table,
                                                  size_t n, uint32_t cp) {
    size_t lo = 0u, hi = n;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2u;
        if (table[mid].cp < cp)
            lo = mid + 1u;
        else
            hi = mid;
    }
    return lo < n && table[lo].cp == cp ? &table[lo] : NULL;
}

static bool unicode_final_sigma(const CettaUtf8Unit *s, size_t n, size_t k) {
    size_t j;
    uint64_t p = 0u;
    for (j = k; j > 0u; j--) {
        p = unicode_props(s[j - 1u].scalar);
        if (!(p & CETTA_UNICODE_CASE_IGNORABLE))
            break;
    }
    if (j == 0u || !(p & CETTA_UNICODE_CASED))
        return false;
    for (j = k + 1u; j < n; j++) {
        p = unicode_props(s[j].scalar);
        if (!(p & CETTA_UNICODE_CASE_IGNORABLE))
            break;
    }
    return j == n || !(p & CETTA_UNICODE_CASED);
}

static void str_append_scalar(CettaByteBuffer *out, uint32_t scalar) {
    uint8_t encoded[4];
    size_t width = cetta_utf8_encode(scalar, encoded);
    str_append(out, (const char *)encoded, width);
}

static Atom *str_case_map(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *kind, *text;
    size_t kind_len, len, count = 0u, bad = 0u;
    if (!str_text(args[0], &kind, &kind_len) || !str_text(args[1], &text, &len))
        return str_expects(r, "expected a case kind and a text");
    const CettaUnicodeMapping *table;
    size_t n;
    bool lower = false;
    if (kind_len == 5u && memcmp(kind, "lower", 5u) == 0) {
        table = cetta_unicode_lower; n = UNICODE_COUNT(cetta_unicode_lower); lower = true;
    } else if (kind_len == 5u && memcmp(kind, "upper", 5u) == 0) {
        table = cetta_unicode_upper; n = UNICODE_COUNT(cetta_unicode_upper);
    } else if (kind_len == 5u && memcmp(kind, "title", 5u) == 0) {
        table = cetta_unicode_title; n = UNICODE_COUNT(cetta_unicode_title);
    } else if (kind_len == 4u && memcmp(kind, "fold", 4u) == 0) {
        table = cetta_unicode_fold; n = UNICODE_COUNT(cetta_unicode_fold);
    } else {
        return str_expects(r, "expected lower, upper, title or fold");
    }
    CettaUtf8Unit *units = NULL;
    if (!cetta_utf8_units_in(text, len, &units, &count, &bad, true))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    for (size_t k = 0u; k < count; k++) {
        uint32_t cp = units[k].scalar;
        if (lower && cp == 0x3a3u) {
            str_append_scalar(&out, unicode_final_sigma(units, count, k) ? 0x3c2u : 0x3c3u);
            continue;
        }
        const CettaUnicodeMapping *m = unicode_mapping(table, n, cp);
        if (!m) {
            str_append(&out, text + units[k].offset, units[k].width);
            continue;
        }
        for (uint8_t i = 0u; i < m->len; i++)
            str_append_scalar(&out, cetta_unicode_pool[m->at + i]);
    }
    free(units);
    return str_from_buffer(a, &out);
}

static Atom *str_props_test(Arena *a, Atom *const *args, CettaStrRefusal *r, bool all) {
    const char *text;
    size_t len, count = 0u, bad = 0u;
    if (!args[0] || args[0]->kind != ATOM_GROUNDED || args[0]->ground.gkind != GV_INT ||
        args[0]->ground.ival < 0 || !str_text(args[1], &text, &len))
        return str_expects(r, "expected a property mask and a text");
    uint64_t mask = (uint64_t)args[0]->ground.ival;
    CettaUtf8Unit *units = NULL;
    if (!cetta_utf8_units_in(text, len, &units, &count, &bad, true))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    bool result = all;
    for (size_t k = 0u; k < count; k++) {
        bool has = (unicode_props(units[k].scalar) & mask) != 0u;
        if (has != all) {
            result = !all;
            break;
        }
    }
    free(units);
    return result ? atom_true(a) : atom_false(a);
}

static Atom *str_props_all(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_props_test(a, args, r, true);
}

static Atom *str_props_any(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_props_test(a, args, r, false);
}

static Atom *str_code_props(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    if (!args[0] || args[0]->kind != ATOM_GROUNDED || args[0]->ground.gkind != GV_INT ||
        args[0]->ground.ival < 0 || args[0]->ground.ival > 0x10ffff)
        return str_expects(r, "expected a code point");
    return atom_int(a, (int64_t)unicode_props((uint32_t)args[0]->ground.ival));
}

static Atom *str_props_ranges(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    if (!args[0] || args[0]->kind != ATOM_GROUNDED || args[0]->ground.gkind != GV_INT)
        return str_expects(r, "expected a property mask");
    uint64_t mask = (uint64_t)args[0]->ground.ival;
    size_t n = UNICODE_COUNT(cetta_unicode_ranges), len = 0u;
    Atom **items = arena_alloc(a, 2u * n * sizeof(Atom *));
    bool open = false;
    for (size_t i = 0u; i < n; i++) {
        bool has = (cetta_unicode_ranges[i].props & mask) != 0u;
        uint32_t first = cetta_unicode_ranges[i].first;
        if (has && !open) { items[len++] = atom_int(a, (int64_t)first); open = true; }
        if (!has && open) { items[len++] = atom_int(a, (int64_t)first - 1); open = false; }
    }
    if (open) items[len++] = atom_int(a, 0x10ffff);
    return atom_expr(a, items, (uint32_t)len);
}

static const CettaUnicodeMapping *str_case_table(bool upper, size_t *n) {
    *n = upper ? UNICODE_COUNT(cetta_unicode_upper) : UNICODE_COUNT(cetta_unicode_lower);
    return upper ? cetta_unicode_upper : cetta_unicode_lower;
}

size_t cetta_str_case_first_count(bool upper) {
    size_t n;
    (void)str_case_table(upper, &n);
    return n;
}

bool cetta_str_case_first_at(bool upper, size_t i, uint32_t *code_point, uint32_t *first) {
    size_t n;
    const CettaUnicodeMapping *table = str_case_table(upper, &n);
    if (i >= n || !table[i].len) return false;
    *code_point = table[i].cp;
    *first = cetta_unicode_pool[table[i].at];
    return true;
}

static Atom *str_case_firsts(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *kind = args[0] && args[0]->kind == ATOM_GROUNDED && args[0]->ground.gkind == GV_STRING
        ? args[0]->ground.sval : NULL;
    if (!kind || (strcmp(kind, "lower") && strcmp(kind, "upper")))
        return str_expects(r, "expected \"lower\" or \"upper\"");
    bool upper = !strcmp(kind, "upper");
    size_t n = cetta_str_case_first_count(upper), len = 0u;
    Atom **items = arena_alloc(a, (2u * n + 1u) * sizeof(Atom *));
    for (size_t i = 0u; i < n; i++) {
        uint32_t cp, first;
        if (!cetta_str_case_first_at(upper, i, &cp, &first) || first == cp) continue;
        items[len++] = atom_int(a, (int64_t)cp);
        items[len++] = atom_int(a, (int64_t)first);
    }
    return atom_expr(a, items, (uint32_t)len);
}

static int str_side(Atom *arg) {
    const char *side;
    size_t len;
    if (!str_text(arg, &side, &len))
        return 0;
    if (len == 4u && memcmp(side, "left", 4u) == 0) return 1;
    if (len == 5u && memcmp(side, "right", 5u) == 0) return 2;
    if (len == 4u && memcmp(side, "both", 4u) == 0) return 3;
    return 0;
}

static bool str_unit_in(uint32_t scalar, const CettaUtf8Unit *set, size_t n) {
    for (size_t i = 0u; i < n; i++)
        if (set[i].scalar == scalar)
            return true;
    return false;
}

static Atom *str_trim_by(Arena *a, Atom *const *args, CettaStrRefusal *r, bool props) {
    const char *text, *chars = NULL;
    size_t len, chars_len = 0u, count = 0u, n_set = 0u, bad = 0u;
    uint64_t mask = 0u;
    int side = str_side(args[1]);
    if (props) {
        if (!args[0] || args[0]->kind != ATOM_GROUNDED || args[0]->ground.gkind != GV_INT ||
            args[0]->ground.ival < 0)
            side = 0;
        else
            mask = (uint64_t)args[0]->ground.ival;
    } else if (!str_text(args[0], &chars, &chars_len)) {
        side = 0;
    }
    if (!side || !str_text(args[2], &text, &len))
        return str_expects(r, props ? "expected a property mask, a side and a text"
                                    : "expected characters, a side and a text");
    CettaUtf8Unit *units = NULL, *set = NULL;
    if (!cetta_utf8_units_in(text, len, &units, &count, &bad, true))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    if (!props && !cetta_utf8_units_in(chars, chars_len, &set, &n_set, &bad, true)) {
        free(units);
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    }
    size_t lo = 0u, hi = count;
    if (side & 1)
        while (lo < hi && (props ? (unicode_props(units[lo].scalar) & mask) != 0u
                                 : str_unit_in(units[lo].scalar, set, n_set)))
            lo++;
    if (side & 2)
        while (hi > lo && (props ? (unicode_props(units[hi - 1u].scalar) & mask) != 0u
                                 : str_unit_in(units[hi - 1u].scalar, set, n_set)))
            hi--;
    size_t from = lo < count ? units[lo].offset : len;
    size_t to = hi > 0u && hi > lo ? units[hi - 1u].offset + units[hi - 1u].width : from;
    free(units);
    free(set);
    return atom_string_n(a, text + from, to - from);
}

static Atom *str_trim_props(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_trim_by(a, args, r, true);
}

static Atom *str_trim_chars(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_trim_by(a, args, r, false);
}

static Atom *str_split_props_by(Arena *a, Atom *const *args, CettaStrRefusal *r, bool from_end) {
    const char *text;
    size_t len, count = 0u, bad = 0u;
    if (!args[0] || args[0]->kind != ATOM_GROUNDED || args[0]->ground.gkind != GV_INT ||
        args[0]->ground.ival < 0 || !args[1] || args[1]->kind != ATOM_GROUNDED ||
        args[1]->ground.gkind != GV_INT || !str_text(args[2], &text, &len))
        return str_expects(r, "expected a property mask, a split count and a text");
    uint64_t mask = (uint64_t)args[0]->ground.ival;
    int64_t limit = args[1]->ground.ival;
    CettaUtf8Unit *units = NULL;
    if (!cetta_utf8_units_in(text, len, &units, &count, &bad, true))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    Atom **items = arena_alloc(a, sizeof(Atom *) * (count + 1u));
    size_t n = 0u;
#define STR_IN(k) ((unicode_props(units[(k)].scalar) & mask) != 0u)
    if (!from_end) {
        size_t i = 0u;
        int64_t splits = 0;
        while (i < count) {
            while (i < count && STR_IN(i)) i++;
            if (i == count) break;
            if (limit >= 0 && splits == limit) {
                items[n++] = atom_string_n(a, text + units[i].offset, len - units[i].offset);
                break;
            }
            size_t j = i;
            while (j < count && !STR_IN(j)) j++;
            size_t end = j < count ? units[j].offset : len;
            items[n++] = atom_string_n(a, text + units[i].offset, end - units[i].offset);
            splits++;
            i = j;
        }
    } else {
        size_t i = count;
        int64_t splits = 0;
        while (i > 0u) {
            while (i > 0u && STR_IN(i - 1u)) i--;
            if (i == 0u) break;
            size_t end = units[i - 1u].offset + units[i - 1u].width;
            if (limit >= 0 && splits == limit) {
                items[n++] = atom_string_n(a, text, end);
                break;
            }
            size_t j = i;
            while (j > 0u && !STR_IN(j - 1u)) j--;
            items[n++] = atom_string_n(a, text + units[j].offset, end - units[j].offset);
            splits++;
            i = j;
        }
        for (size_t k = 0u; k < n / 2u; k++) {
            Atom *t = items[k];
            items[k] = items[n - 1u - k];
            items[n - 1u - k] = t;
        }
    }
#undef STR_IN
    free(units);
    return atom_list(a, items, (CettaExprLen)n);
}

static Atom *str_split_props(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_split_props_by(a, args, r, false);
}

static Atom *str_rsplit_props(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_split_props_by(a, args, r, true);
}

static Atom *str_find_index_by(Arena *a, Atom *const *args, CettaStrRefusal *r, bool last) {
    const char *sub, *text;
    size_t sub_len, len, count = 0u, bad = 0u;
    if (!str_text(args[0], &sub, &sub_len) || !str_text(args[1], &text, &len))
        return str_expects(r, "expected a substring and a text");
    CettaByteMatches matches = cetta_byte_matches(text, len, sub, sub_len);
    const char *hit = cetta_byte_match_next(&matches, true);
    if (!hit)
        return atom_int(a, -1);
    if (last)
        for (const char *next; (next = cetta_byte_match_next(&matches, true));)
            hit = next;
    size_t at = (size_t)(hit - text);
    if (!cetta_utf8_count_in(text, at, &count, &bad, true))
        return str_refuses(r, "StrMalformedUtf8V1", bad);
    return atom_int(a, (int64_t)count);
}

static Atom *str_find_index(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_find_index_by(a, args, r, false);
}

static Atom *str_rfind_index(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    return str_find_index_by(a, args, r, true);
}

/* Parse a non-negative (or strictly positive) integer, saturating arbitrary-
 * precision positive big integers to SIZE_MAX (setting *saturated = true) so
 * callers impose no artificial width cap while staying overflow-safe. */
static bool str_wrap_size_arg(Atom *arg, bool require_positive,
                              size_t *out, bool *saturated) {
    *saturated = false;
    if (!arg || arg->kind != ATOM_GROUNDED)
        return false;
    if (arg->ground.gkind == GV_INT) {
        if (require_positive ? (arg->ground.ival <= 0) : (arg->ground.ival < 0))
            return false;
        *out = (size_t)arg->ground.ival;
        return true;
    }
    if (arg->ground.gkind != GV_BIGINT)
        return false;
#if CETTA_BUILD_WITH_GMP
    mpz_t z;
    mpz_init(z);
    bool ok = atom_bigint_get_mpz(arg, z);
    int sgn = ok ? mpz_sgn(z) : -1;
    if (!ok || (require_positive ? (sgn <= 0) : (sgn < 0))) {
        mpz_clear(z);
        return false;
    }
    if (sgn == 0) {
        *out = 0u;
    } else if (mpz_sizeinbase(z, 2) > sizeof(size_t) * 8u) {
        *out = SIZE_MAX;
        *saturated = true;
    } else {
        uint64_t v = 0u;
        size_t words = 0u;
        mpz_export(&v, &words, -1, sizeof(v), 0, 0, z);
        if (v > (uint64_t)SIZE_MAX) {
            *out = SIZE_MAX;
            *saturated = true;
        } else {
            *out = (size_t)v;
        }
    }
    mpz_clear(z);
    return true;
#else
    const char *text = atom_bigint_cstr(arg);
    if (!text || !*text || *text == '-')
        return false;
    if (*text == '+')
        text++;
    if (!*text)
        return false;
    size_t v = 0u;
    bool sat = false;
    for (const char *c = text; *c; c++) {
        if (*c < '0' || *c > '9')
            return false;
        size_t d = (size_t)(*c - '0');
        if (!sat) {
            if (v > (SIZE_MAX - d) / 10u) {
                v = SIZE_MAX;
                sat = true;
            } else {
                v = v * 10u + d;
            }
        }
    }
    if (require_positive && !sat && v == 0u)
        return false;
    *out = v;
    *saturated = sat;
    return true;
#endif
}

typedef struct {
    size_t byte_start;
    size_t byte_end;
    size_t cp_len;
    size_t last_nonspace;
    bool is_ascii_space;
    bool all_py_space;
} StrWrapChunk;

/* Linear O(N) code-point word wrap matching CPython 3.12's
 * textwrap.wrap(text, width=width, tabsize=tabsize, expand_tabs=True,
 * replace_whitespace=True, drop_whitespace=True, break_long_words=True,
 * break_on_hyphens=False). Reads Python surrogatepass UTF-8 (preserving lone
 * surrogates and embedded NUL) and refuses other malformed UTF-8. */
static Atom *str_wrap_codepoints(Arena *a, Atom *const *args, CettaStrRefusal *r) {
    const char *text;
    size_t len, width = 0u, tabsize = 0u;
    bool width_sat = false, tab_sat = false;
    if (!str_text(args[0], &text, &len))
        return str_expects(r, "expected text, positive width and non-negative tabsize");
    if (!str_wrap_size_arg(args[1], true, &width, &width_sat))
        return str_expects(r, "expected a positive integer width");
    if (!str_wrap_size_arg(args[2], false, &tabsize, &tab_sat))
        return str_expects(r, "expected a non-negative integer tabsize");
    (void)width_sat;

    /* Pass 1: validate surrogatepass UTF-8 and size the munged buffer. */
    uint64_t munged_bytes = 0u;
    uint64_t total_cps = 0u;
    uint64_t col = 0u;
    for (size_t at = 0u; at < len;) {
        uint32_t cp = 0u, w = 0u;
        if (!cetta_utf8_decode_surrogatepass((const uint8_t *)text, len, at, &cp, &w))
            return str_refuses(r, "StrMalformedUtf8V1", at);
        uint64_t add_bytes, add_cps;
        if (cp == 0x09u) {
            if (tabsize == 0u && !tab_sat) {
                add_bytes = 0u;
                add_cps = 0u;
            } else if (tab_sat || (uint64_t)tabsize > CETTA_STRING_BYTES_MAX) {
                return str_refuses(r, "StrCapacityV1", 0u);
            } else {
                uint64_t pad = (uint64_t)tabsize - (col % (uint64_t)tabsize);
                add_bytes = pad;
                add_cps = pad;
                col += pad;
            }
        } else if (cp == 0x0au || cp == 0x0du) {
            add_bytes = 1u;
            add_cps = 1u;
            col = 0u;
        } else if (cp == 0x0bu || cp == 0x0cu) {
            add_bytes = 1u;
            add_cps = 1u;
            col += 1u;
        } else {
            add_bytes = (uint64_t)w;
            add_cps = 1u;
            col += 1u;
        }
        if (add_bytes > CETTA_STRING_BYTES_MAX - munged_bytes ||
            add_cps > (uint64_t)SIZE_MAX - total_cps)
            return str_refuses(r, "StrCapacityV1", 0u);
        munged_bytes += add_bytes;
        total_cps += add_cps;
        at += w;
    }
    if (total_cps == 0u)
        return atom_expr(a, NULL, 0u);

    char *buf = malloc((size_t)munged_bytes);
    if (!buf)
        return str_expects(r, "memory for wrapped text");

    /* Pass 2: materialize munged text and alternating ASCII-space / word chunks. */
    StrWrapChunk *chunks = NULL;
    size_t n_chunks = 0u, chunk_cap = 0u;
    size_t buf_pos = 0u;
    col = 0u;
    for (size_t at = 0u; at < len;) {
        uint32_t cp = 0u, w = 0u;
        (void)cetta_utf8_decode_surrogatepass((const uint8_t *)text, len, at, &cp, &w);
        bool is_space = false;
        size_t emit_cps = 0u;
        size_t emit_start = buf_pos;
        if (cp == 0x09u) {
            if (tabsize == 0u && !tab_sat) {
                at += w;
                continue;
            }
            size_t pad = (size_t)((uint64_t)tabsize - (col % (uint64_t)tabsize));
            memset(buf + buf_pos, ' ', pad);
            buf_pos += pad;
            col += (uint64_t)pad;
            is_space = true;
            emit_cps = pad;
        } else if (cp == 0x0au || cp == 0x0du) {
            buf[buf_pos++] = ' ';
            col = 0u;
            is_space = true;
            emit_cps = 1u;
        } else if (cp == 0x0bu || cp == 0x0cu || cp == 0x20u) {
            buf[buf_pos++] = ' ';
            col += 1u;
            is_space = true;
            emit_cps = 1u;
        } else {
            memcpy(buf + buf_pos, text + at, w);
            buf_pos += w;
            col += 1u;
            is_space = false;
            emit_cps = 1u;
        }
        if (n_chunks == 0u || chunks[n_chunks - 1u].is_ascii_space != is_space) {
            if (n_chunks == chunk_cap) {
                size_t next_cap = chunk_cap ? chunk_cap * 2u : 16u;
                if (next_cap < chunk_cap || next_cap > SIZE_MAX / sizeof(*chunks)) {
                    free(buf);
                    free(chunks);
                    return str_refuses(r, "StrCapacityV1", 0u);
                }
                StrWrapChunk *grown = realloc(chunks, next_cap * sizeof(*chunks));
                if (!grown) {
                    free(buf);
                    free(chunks);
                    return str_expects(r, "memory for wrapped chunks");
                }
                chunks = grown;
                chunk_cap = next_cap;
            }
            bool cp_py_space = is_space || str_python_space(cp);
            chunks[n_chunks++] = (StrWrapChunk){
                .byte_start = emit_start,
                .byte_end = buf_pos,
                .cp_len = emit_cps,
                .last_nonspace = cp_py_space ? SIZE_MAX : emit_start,
                .is_ascii_space = is_space,
                .all_py_space = cp_py_space,
            };
        } else {
            StrWrapChunk *cur = &chunks[n_chunks - 1u];
            cur->byte_end = buf_pos;
            cur->cp_len += emit_cps;
            if (!is_space && !str_python_space(cp)) {
                cur->last_nonspace = emit_start;
                cur->all_py_space = false;
            }
        }
        at += w;
    }

    /* Pass 3: greedy line fill + long-chunk split + Unicode edge-space drop. */
    Atom **lines = NULL;
    uint32_t n_lines = 0u, lines_cap = 0u;
    size_t head = 0u;
    while (head < n_chunks) {
        if (n_lines > 0u && chunks[head].all_py_space) {
            head++;
            if (head == n_chunks)
                break;
        }
        size_t line_start = chunks[head].byte_start;
        size_t line_end = line_start;
        size_t prev_end = line_start;
        size_t cur_len = 0u;
        size_t cur_chunks = 0u;
        bool last_blank = false;

        while (head < n_chunks && chunks[head].cp_len <= width - cur_len) {
            prev_end = line_end;
            line_end = chunks[head].byte_end;
            last_blank = chunks[head].all_py_space;
            cur_len += chunks[head].cp_len;
            cur_chunks++;
            head++;
        }

        if (head < n_chunks && chunks[head].cp_len > width) {
            size_t take = width - cur_len;
            StrWrapChunk *c = &chunks[head];
            size_t split_byte = c->byte_start;
            bool prefix_blank = true;
            if (take > 0u) {
                if (c->is_ascii_space) {
                    split_byte = c->byte_start + take;
                } else {
                    for (size_t k = 0u; k < take; k++) {
                        uint32_t cp = 0u, w = 0u;
                        (void)cetta_utf8_decode_surrogatepass(
                            (const uint8_t *)buf, c->byte_end, split_byte, &cp, &w);
                        if (!str_python_space(cp))
                            prefix_blank = false;
                        split_byte += w;
                    }
                }
            }
            prev_end = line_end;
            line_end = split_byte;
            last_blank = prefix_blank;
            cur_len += take;
            cur_chunks++;
            c->byte_start = split_byte;
            c->cp_len -= take;
            c->all_py_space = c->is_ascii_space || c->last_nonspace == SIZE_MAX ||
                              c->last_nonspace < split_byte;
        }

        if (cur_chunks > 0u && last_blank) {
            line_end = prev_end;
            cur_chunks--;
        }

        if (cur_chunks > 0u) {
            if (n_lines == UINT32_MAX) {
                free(lines);
                free(buf);
                free(chunks);
                return str_refuses(r, "StrCapacityV1", 0u);
            }
            str_push_piece(&lines, &n_lines, &lines_cap,
                           atom_string_n(a, buf + line_start, line_end - line_start));
        }
    }

    Atom *result = atom_expr(a, lines, n_lines);
    free(lines);
    free(buf);
    free(chunks);
    return result;
}

static const CettaStrNative str_natives[] = {
    {"unwrap-envelopes", 3u, 0u, str_unwrap_envelopes, CETTA_STR_RESULT_ATOM},
    {"wrap-codepoints", 3u, 0u, str_wrap_codepoints, CETTA_STR_RESULT_STRUCTURE},
    {"utf8-new", 1u, 0u, cetta_str_utf8_new, CETTA_STR_RESULT_STRUCTURE},
    {"utf8-feed", 3u, 1u << 0, cetta_str_utf8_feed, CETTA_STR_RESULT_STRUCTURE},
    {"line-segments", 2u, 0u, cetta_str_line_segments, CETTA_STR_RESULT_STRUCTURE},
    {"line-new", 0u, 0u, cetta_str_line_new, CETTA_STR_RESULT_STRUCTURE},
    {"collect-lines", 3u, (1u << 0) | (1u << 1), cetta_str_collect_lines, CETTA_STR_RESULT_STRUCTURE},
    {"feed-lines", 3u, 1u << 0, cetta_str_feed_lines, CETTA_STR_RESULT_STRUCTURE},
    {"advance-lines", 3u, 1u << 0, cetta_str_advance_lines, CETTA_STR_RESULT_STRUCTURE},
    {"find-ascii-uncased", 2u, 0u, cetta_str_find_ascii_uncased, CETTA_STR_RESULT_STRUCTURE},
    {"byte-length", 1u, 0u, str_byte_length, CETTA_STR_RESULT_ATOM},
    {"byte-slice", 3u, 0u, str_byte_slice, CETTA_STR_RESULT_ATOM},
    {"concat", 2u, 0u, str_concat, CETTA_STR_RESULT_ATOM},
    {"join", 2u, 1u << 1, str_join, CETTA_STR_RESULT_ATOM},
    {"split", 2u, 0u, str_split, CETTA_STR_RESULT_STRUCTURE},
    {"split-whitespace", 1u, 0u, str_split_whitespace, CETTA_STR_RESULT_STRUCTURE},
    {"find", 2u, 0u, str_find, CETTA_STR_RESULT_STRUCTURE},
    {"starts-with", 2u, 0u, str_starts_with, CETTA_STR_RESULT_ATOM},
    {"ends-with", 2u, 0u, str_ends_with, CETTA_STR_RESULT_ATOM},
    {"trim", 1u, 0u, str_trim, CETTA_STR_RESULT_ATOM},
    {"format-fixed", 2u, 0u, str_format_fixed, CETTA_STR_RESULT_ATOM},
    {"compare", 2u, 0u, str_compare, CETTA_STR_RESULT_ATOM},
    {"codepoint-count", 1u, 0u, str_codepoint_count, CETTA_STR_RESULT_ATOM},
    {"utf8-error", 1u, 0u, str_utf8_error, CETTA_STR_RESULT_STRUCTURE},
    {"unicode-category", 1u, 0u, str_unicode_category, CETTA_STR_RESULT_ATOM},
    {"unicode-version", 0u, 0u, str_unicode_version, CETTA_STR_RESULT_ATOM},
    {"python-codepoints", 1u, 0u, str_python_codepoints, CETTA_STR_RESULT_STRUCTURE},
    {"from-python-codepoints", 1u, 1u << 0, str_from_python_codepoints, CETTA_STR_RESULT_ATOM},
    {"python-lower", 1u, 0u, str_python_lower, CETTA_STR_RESULT_ATOM},
    {"python-casefold", 1u, 0u, str_python_casefold, CETTA_STR_RESULT_ATOM},
    {"python-upper", 1u, 0u, str_python_upper, CETTA_STR_RESULT_ATOM},
    {"python-repr", 1u, 0u, str_python_repr, CETTA_STR_RESULT_ATOM},
    {"percent-encode", 2u, 0u, str_percent_encode, CETTA_STR_RESULT_ATOM},
    {"percent-decode", 1u, 0u, str_percent_decode, CETTA_STR_RESULT_ATOM},
    {"codepoints", 1u, 0u, str_codepoints, CETTA_STR_RESULT_STRUCTURE},
    {"from-codepoints", 1u, 1u << 0, str_from_codepoints, CETTA_STR_RESULT_ATOM},
    {"is-all-in", 2u, 0u, str_all_in, CETTA_STR_RESULT_ATOM},
    {"is-initial-in", 2u, 0u, str_initial_in, CETTA_STR_RESULT_ATOM},
    {"is-alphanumeric", 1u, 0u, str_alphanumeric, CETTA_STR_RESULT_ATOM},
    {"is-lower-initial", 1u, 0u, str_lower_initial, CETTA_STR_RESULT_ATOM},
    {"is-upper-initial", 1u, 0u, str_upper_initial, CETTA_STR_RESULT_ATOM},
    {"is-lower-word", 1u, 0u, str_lower_word, CETTA_STR_RESULT_ATOM},
    {"is-upper-word", 1u, 0u, str_upper_word, CETTA_STR_RESULT_ATOM},
    {"string->symbol", 1u, 0u, str_to_symbol, CETTA_STR_RESULT_ATOM},
    {"symbol->string", 1u, 0u, str_from_symbol, CETTA_STR_RESULT_ATOM},
    {"string->number", 1u, 0u, str_to_number, CETTA_STR_RESULT_ATOM},
    {"number->string", 1u, 0u, str_from_number, CETTA_STR_RESULT_ATOM},
    {"set", 1u, 1u << 0, str_set, CETTA_STR_RESULT_STRUCTURE},
    {"is-set-member", 2u, 0u, str_set_member, CETTA_STR_RESULT_ATOM},
    {"escape", 2u, 0u, str_escape, CETTA_STR_RESULT_ATOM},
    {"unescape", 2u, 0u, str_unescape, CETTA_STR_RESULT_ATOM},
    {"sha256", 1u, 0u, str_sha256, CETTA_STR_RESULT_ATOM},
    {"sha256-chain", 2u, 1u << 1, str_sha256_chain, CETTA_STR_RESULT_STRUCTURE},
    {"strip-python", 2u, 0u, str_strip_python, CETTA_STR_RESULT_ATOM},
    {"lower", 1u, 0u, str_lower, CETTA_STR_RESULT_ATOM},
    {"char-length", 1u, 0u, str_char_length, CETTA_STR_RESULT_ATOM},
    {"char-slice", 3u, 0u, str_char_slice, CETTA_STR_RESULT_ATOM},
    {"byte-values", 1u, 0u, str_byte_values, CETTA_STR_RESULT_STRUCTURE},
    {"siphash13", 3u, 0u, str_siphash13, CETTA_STR_RESULT_ATOM},
    {"codepoint-values", 1u, 0u, str_codepoint_values, CETTA_STR_RESULT_STRUCTURE},
    {"from-bytes", 1u, 1u << 0, str_from_bytes, CETTA_STR_RESULT_ATOM},
    {"from-codepoints-generalized", 1u, 1u << 0, str_from_codepoints_generalized, CETTA_STR_RESULT_ATOM},
    {"props-ranges", 1u, 0u, str_props_ranges, CETTA_STR_RESULT_STRUCTURE},
    {"case-firsts", 1u, 0u, str_case_firsts, CETTA_STR_RESULT_STRUCTURE},
    {"codepoint-slice", 3u, 0u, str_codepoint_slice, CETTA_STR_RESULT_ATOM},
    {"case-map", 2u, 0u, str_case_map, CETTA_STR_RESULT_ATOM},
    {"props-all", 2u, 0u, str_props_all, CETTA_STR_RESULT_ATOM},
    {"props-any", 2u, 0u, str_props_any, CETTA_STR_RESULT_ATOM},
    {"code-props", 1u, 0u, str_code_props, CETTA_STR_RESULT_ATOM},
    {"trim-props", 3u, 0u, str_trim_props, CETTA_STR_RESULT_ATOM},
    {"trim-chars", 3u, 0u, str_trim_chars, CETTA_STR_RESULT_ATOM},
    {"split-props", 3u, 0u, str_split_props, CETTA_STR_RESULT_STRUCTURE},
    {"rsplit-props", 3u, 0u, str_rsplit_props, CETTA_STR_RESULT_STRUCTURE},
    {"find-index", 2u, 0u, str_find_index, CETTA_STR_RESULT_ATOM},
    {"rfind-index", 2u, 0u, str_rfind_index, CETTA_STR_RESULT_ATOM},
};

const CettaStrNative *cetta_str_native(const char *name) {
    if (!name)
        return NULL;
    for (size_t i = 0u; i < sizeof(str_natives) / sizeof(str_natives[0]); i++) {
        if (strcmp(name, str_natives[i].name) == 0)
            return &str_natives[i];
    }
    return NULL;
}
