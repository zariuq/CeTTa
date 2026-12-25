#include "string_ops.h"

#include "atom.h"
#include "string_literal.h"
#include "utf8.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Crochemore and Perrin's Two-Way search. Compare suffixes in each
 * alphabet order. The later of their two maxima gives a critical cut.
 * Only the current candidate, its challenger and a period are needed. */
static size_t maximal_suffix(const unsigned char *word, size_t width,
                             bool reverse, size_t *period) {
    size_t best = 0, next = 1, equal = 0, step = 1;
    while (equal < width - next) {
        unsigned a = word[best + equal], b = word[next + equal];
        if (a == b) {
            if (++equal == step) {
                next += step;
                equal = 0;
            }
        } else if ((a < b) != reverse) {
            best = next++;
            equal = 0;
            step = 1;
        } else {
            next += equal + 1;
            equal = 0;
            step = next - best;
        }
    }
    *period = step;
    return best;
}

CettaByteMatches cetta_byte_matches(const char *text, size_t length,
                                    const char *pattern, size_t width) {
    CettaByteMatches scan = {
        .text = text, .pattern = pattern, .length = length, .width = width, .shift = 1
    };
    if (width <= 1 || width > length)
        return scan;
    const unsigned char *word = (const unsigned char *)pattern;
    size_t p, q;
    size_t left = maximal_suffix(word, width, false, &p);
    size_t right = maximal_suffix(word, width, true, &q);
    size_t cut = scan.cut = left > right ? left : right;
    size_t shift = left > right ? p : q;
    if (shift <= width - cut && !memcmp(word, word + shift, cut)) {
        scan.shift = shift;
        scan.border = width - shift;
    } else {
        /* The suffix period does not extend across the cut. The
         * longer factor is a lower bound on the next possible shift. */
        scan.shift = cut > width - cut ? cut : width - cut;
    }
    return scan;
}

const char *cetta_byte_match_next(CettaByteMatches *s, bool overlap) {
    if (!s->text || s->width > s->length)
        return NULL;
    if (!s->width) {
        const char *hit = s->text + s->at;
        if (s->at == s->length)
            s->text = NULL;
        else
            ++s->at;
        return hit;
    }
    size_t last = s->length - s->width;
    while (s->at <= last) {
        size_t i = s->known > s->cut ? s->known : s->cut;
        if (!s->known) {
            /* A mismatch at the cut would advance one byte. */
            const char *base = s->text + s->cut;
            const char *hit = memchr(base + s->at, s->pattern[s->cut], last - s->at + 1);
            if (!hit)
                break;
            s->at = (size_t)(hit - base);
            ++i;
        }
        const char *window = s->text + s->at;
        while (i < s->width && window[i] == s->pattern[i])
            ++i;
        if (i < s->width) {
            s->at += i - s->cut + 1;
            s->known = 0;
            continue;
        }
        /* The right side matched. After a period shift the overlapping
         * prefix is known even if the left side fails. */
        i = s->cut;
        while (i > s->known && window[i - 1] == s->pattern[i - 1])
            --i;
        bool found = i <= s->known;
        bool skip = found && !overlap;
        s->at += skip ? s->width : s->shift;
        s->known = skip ? 0 : s->border;
        if (found)
            return window;
    }
    s->text = NULL;
    return NULL;
}

void cetta_byte_buffer_init(CettaByteBuffer *buffer) {
    buffer->bytes = NULL;
    buffer->len = 0u;
    buffer->cap = 0u;
}

static bool cetta_byte_buffer_reserve(CettaByteBuffer *buffer, size_t extra) {
    if (extra > SIZE_MAX - buffer->len - 1u)
        return false;
    size_t needed = buffer->len + extra + 1u;
    if (needed <= buffer->cap)
        return true;
    size_t cap = buffer->cap ? buffer->cap : 32u;
    while (cap < needed) {
        if (cap > SIZE_MAX / 2u) {
            cap = needed;
            break;
        }
        cap *= 2u;
    }
    char *bytes = realloc(buffer->bytes, cap);
    if (!bytes)
        return false;
    buffer->bytes = bytes;
    buffer->cap = cap;
    return true;
}

bool cetta_byte_buffer_append(CettaByteBuffer *buffer, const char *bytes,
                              size_t len) {
    if (!cetta_byte_buffer_reserve(buffer, len))
        return false;
    if (len)
        memcpy(buffer->bytes + buffer->len, bytes, len);
    buffer->len += len;
    buffer->bytes[buffer->len] = '\0';
    return true;
}

bool cetta_byte_buffer_append_byte(CettaByteBuffer *buffer, uint8_t byte) {
    char c = (char)byte;
    return cetta_byte_buffer_append(buffer, &c, 1u);
}

void cetta_byte_buffer_free(CettaByteBuffer *buffer) {
    free(buffer->bytes);
    cetta_byte_buffer_init(buffer);
}

void cetta_byte_buffer_put(CettaByteBuffer *buffer, const char *bytes, size_t len) {
    if (!cetta_byte_buffer_append(buffer, bytes, len))
        cetta_oom(buffer->len + len + 1u);
}

void cetta_byte_buffer_put_byte(CettaByteBuffer *buffer, uint8_t byte) {
    char c = (char)byte;
    cetta_byte_buffer_put(buffer, &c, 1u);
}

void cetta_byte_buffer_put_cstr(CettaByteBuffer *buffer, const char *text) {
    cetta_byte_buffer_put(buffer, text, strlen(text));
}

void cetta_byte_buffer_put_codepoint(CettaByteBuffer *buffer, uint32_t codepoint) {
    if (codepoint > UINT32_C(0x10ffff))
        return;
    uint8_t encoded[4];
    size_t width = cetta_utf8_encode(codepoint, encoded);
    cetta_byte_buffer_put(buffer, (const char *)encoded, width);
}

void cetta_byte_buffer_printf(CettaByteBuffer *buffer, const char *format, ...) {
    va_list args, again;
    va_start(args, format);
    va_copy(again, args);
    int need = vsnprintf(NULL, 0, format, args);
    va_end(args);
    if (need > 0) {
        if (!cetta_byte_buffer_reserve(buffer, (size_t)need))
            cetta_oom(buffer->len + (size_t)need + 1u);
        vsnprintf(buffer->bytes + buffer->len, (size_t)need + 1u, format, again);
        buffer->len += (size_t)need;
    }
    va_end(again);
}

/* Eight bytes of a text as one word, and the words' bits that tell a byte's
 * class: a byte below 0x80 is a code point of its own; a byte 10xxxxxx
 * continues a sequence, and any other begins one. */
#define UTF8_WORD_HIGH UINT64_C(0x8080808080808080)

static inline uint64_t utf8_word(const uint8_t *bytes) {
    uint64_t word;
    memcpy(&word, bytes, sizeof word);
    return word;
}

/* The word's bytes that continue a sequence, each as a 1 in its byte's low
 * bit; and the sum of such bytes (at most 31 in each). */
static inline uint64_t utf8_word_continuing(uint64_t word) {
    return (word & ~(word << 1) & UTF8_WORD_HIGH) >> 7;
}

static inline unsigned utf8_bytes_sum(uint64_t bytes) {
    return (unsigned)((bytes * UINT64_C(0x0101010101010101)) >> 56);
}

/* How many of 32 bytes, or of 8, begin a code point. */
static inline unsigned utf8_starts_32(const uint8_t *bytes) {
    return 32u - utf8_bytes_sum(utf8_word_continuing(utf8_word(bytes)) +
                                utf8_word_continuing(utf8_word(bytes + 8u)) +
                                utf8_word_continuing(utf8_word(bytes + 16u)) +
                                utf8_word_continuing(utf8_word(bytes + 24u)));
}

static inline unsigned utf8_starts_8(const uint8_t *bytes) {
    return 8u - utf8_bytes_sum(utf8_word_continuing(utf8_word(bytes)));
}

bool cetta_utf8_count_in(const char *text, size_t len, size_t *count,
                         size_t *bad_offset, bool generalized) {
    const uint8_t *bytes = (const uint8_t *)text;
    size_t i = 0u;
    size_t n = 0u;
    while (i < len) {
        uint32_t scalar = 0u;
        uint32_t width = 0u;
        /* bytes below 0x80 are valid code points, each one: four words of them, or one */
        if (len - i >= 32u &&
            ((utf8_word(bytes + i) | utf8_word(bytes + i + 8u) | utf8_word(bytes + i + 16u) |
              utf8_word(bytes + i + 24u)) & UTF8_WORD_HIGH) == 0u) {
            i += 32u;
            n += 32u;
            continue;
        }
        if (len - i >= 8u && (utf8_word(bytes + i) & UTF8_WORD_HIGH) == 0u) {
            i += 8u;
            n += 8u;
            continue;
        }
        if (bytes[i] < 0x80u) {
            i++;
        } else if (cetta_utf8_decode_one_in(bytes, len, i, &scalar, &width, generalized)) {
            i += width;
        } else {
            if (bad_offset)
                *bad_offset = i;
            return false;
        }
        n++;
    }
    if (count)
        *count = n;
    return true;
}

size_t cetta_utf8_advance(const char *text, size_t len, size_t at, size_t steps) {
    const uint8_t *bytes = (const uint8_t *)text;
    if (steps == 0u || at >= len)
        return at < len ? at : len;
    /* the code point STEPS after AT begins at the STEPS-th byte after AT that
     * continues no sequence */
    size_t next = at + 1u;
    while (next < len) {
        /* four words, when even 32 code points in them leave a step to take; else one word,
         * when it holds fewer code points than the steps left; else a byte */
        if (steps > 32u && len - next >= 32u) {
            steps -= utf8_starts_32(bytes + next);
            next += 32u;
            continue;
        }
        if (len - next >= 8u) {
            unsigned starts = utf8_starts_8(bytes + next);
            if (starts < steps) {
                steps -= starts;
                next += 8u;
                continue;
            }
        }
        if ((bytes[next] & 0xc0u) != 0x80u && --steps == 0u)
            return next;
        next++;
    }
    return len;
}

/* The code points from the one that begins at FROM up to offset TO. */
static size_t text_count(CettaText text, size_t from, size_t to) {
    const uint8_t *bytes = (const uint8_t *)text.bytes;
    if (from >= to)
        return 0u;
    size_t n = 1u;
    size_t i = from + 1u;
    for (; to - i >= 32u; i += 32u)
        n += utf8_starts_32(bytes + i);
    for (; to - i >= 8u; i += 8u)
        n += utf8_starts_8(bytes + i);
    for (; i < to; i++)
        n += (bytes[i] & 0xc0u) != 0x80u;
    return n;
}

/* The number of code points of a text with places, which the first who asks
 * writes; whoever else asks meanwhile writes the same. A text of as many bytes
 * needs none, as a position in it is an offset. */
static size_t text_placed(CettaText text) {
    uint32_t written = atomic_load_explicit(&text.places[0], memory_order_acquire);
    if (written)
        return written - 1u;
    size_t n = text_count(text, 0u, text.len);
    if (n != text.len)
        for (size_t k = 1u, at = 0u; k <= n / CETTA_TEXT_STRIDE; k++) {
            at = cetta_utf8_advance(text.bytes, text.len, at, CETTA_TEXT_STRIDE);
            atomic_store_explicit(&text.places[k], (uint32_t)at, memory_order_relaxed);
        }
    atomic_store_explicit(&text.places[0], (uint32_t)n + 1u, memory_order_release);
    return n;
}

static size_t text_place(CettaText text, size_t k) {
    return k ? atomic_load_explicit(&text.places[k], memory_order_relaxed) : 0u;
}

size_t cetta_text_length(CettaText text) {
    return text.places ? text_placed(text) : text_count(text, 0u, text.len);
}

size_t cetta_text_offset(CettaText text, size_t position) {
    size_t at = 0u;
    if (text.places && position >= CETTA_TEXT_STRIDE) {
        size_t n = text_placed(text);
        if (position >= n)
            return text.len;
        if (n == text.len)
            return position;
        at = text_place(text, position / CETTA_TEXT_STRIDE);
        position %= CETTA_TEXT_STRIDE;
    }
    return cetta_utf8_advance(text.bytes, text.len, at, position);
}

size_t cetta_text_position(CettaText text, size_t offset) {
    size_t k = 0u;
    if (text.places && offset >= CETTA_TEXT_STRIDE) {
        size_t n = text_placed(text);
        if (n == text.len)
            return offset;
        /* the last place that is not beyond OFFSET */
        size_t beyond = n / CETTA_TEXT_STRIDE + 1u;
        while (beyond - k > 1u) {
            size_t middle = k + (beyond - k) / 2u;
            if (text_place(text, middle) <= offset)
                k = middle;
            else
                beyond = middle;
        }
    }
    return k * CETTA_TEXT_STRIDE + text_count(text, text_place(text, k), offset);
}

bool cetta_utf8_count(const char *text, size_t len, size_t *count,
                      size_t *bad_offset) {
    return cetta_utf8_count_in(text, len, count, bad_offset, false);
}

bool cetta_utf8_units_in(const char *text, size_t len, CettaUtf8Unit **units,
                         size_t *count, size_t *bad_offset, bool generalized) {
    size_t n = 0u;
    if (!cetta_utf8_count_in(text, len, &n, bad_offset, generalized))
        return false;
    CettaUtf8Unit *out = n ? malloc(sizeof(CettaUtf8Unit) * n) : NULL;
    if (n && !out)
        return false;
    const uint8_t *bytes = (const uint8_t *)text;
    size_t i = 0u;
    for (size_t k = 0u; k < n; k++) {
        uint32_t scalar = bytes[i];
        uint32_t width = 1u;
        if (bytes[i] >= 0x80u)
            (void)cetta_utf8_decode_one_in(bytes, len, i, &scalar, &width, generalized);
        out[k].offset = i;
        out[k].width = width;
        out[k].scalar = scalar;
        i += width;
    }
    *units = out;
    *count = n;
    return true;
}

bool cetta_utf8_units(const char *text, size_t len, CettaUtf8Unit **units,
                      size_t *count, size_t *bad_offset) {
    return cetta_utf8_units_in(text, len, units, count, bad_offset, false);
}

static const struct {
    const char *name;
    CettaCharClass cls;
} char_class_names[] = {
    {"alpha", CETTA_CHAR_CLASS_ALPHA},   {"digit", CETTA_CHAR_CLASS_DIGIT},
    {"alnum", CETTA_CHAR_CLASS_ALNUM},   {"lower", CETTA_CHAR_CLASS_LOWER},
    {"upper", CETTA_CHAR_CLASS_UPPER},   {"word", CETTA_CHAR_CLASS_WORD},
    {"space", CETTA_CHAR_CLASS_SPACE},   {"blank", CETTA_CHAR_CLASS_BLANK},
    {"punct", CETTA_CHAR_CLASS_PUNCT},   {"print", CETTA_CHAR_CLASS_PRINT},
    {"graph", CETTA_CHAR_CLASS_GRAPH},   {"cntrl", CETTA_CHAR_CLASS_CNTRL},
    {"xdigit", CETTA_CHAR_CLASS_XDIGIT}, {"ascii", CETTA_CHAR_CLASS_ASCII},
};

bool cetta_char_class_from_name(const char *name, CettaCharClass *out) {
    if (!name || !out)
        return false;
    for (size_t i = 0u; i < sizeof(char_class_names) / sizeof(char_class_names[0]); i++) {
        if (strcmp(name, char_class_names[i].name) == 0) {
            *out = char_class_names[i].cls;
            return true;
        }
    }
    return false;
}

bool cetta_char_class_holds(CettaCharClass cls, uint32_t c) {
    bool lower = c >= 'a' && c <= 'z';
    bool upper = c >= 'A' && c <= 'Z';
    bool digit = c >= '0' && c <= '9';
    bool graph = c >= 0x21u && c <= 0x7eu;
    switch (cls) {
    case CETTA_CHAR_CLASS_ALPHA: return lower || upper;
    case CETTA_CHAR_CLASS_DIGIT: return digit;
    case CETTA_CHAR_CLASS_ALNUM: return lower || upper || digit;
    case CETTA_CHAR_CLASS_LOWER: return lower;
    case CETTA_CHAR_CLASS_UPPER: return upper;
    case CETTA_CHAR_CLASS_WORD: return lower || upper || digit || c == '_';
    case CETTA_CHAR_CLASS_SPACE: return c == ' ' || (c >= '\t' && c <= '\r');
    case CETTA_CHAR_CLASS_BLANK: return c == ' ' || c == '\t';
    case CETTA_CHAR_CLASS_PUNCT: return graph && !(lower || upper || digit);
    case CETTA_CHAR_CLASS_PRINT: return c == ' ' || graph;
    case CETTA_CHAR_CLASS_GRAPH: return graph;
    case CETTA_CHAR_CLASS_CNTRL: return c < 0x20u || c == 0x7fu;
    case CETTA_CHAR_CLASS_XDIGIT:
        return digit || (c >= 'a' && c <= 'f') || (c >= 'A' && c <= 'F');
    case CETTA_CHAR_CLASS_ASCII: return c <= 0x7fu;
    }
    return false;
}

bool cetta_utf8_spelled_in(const char *text, size_t len,
                           const CettaCharClass *initial,
                           const CettaCharClass *rest,
                           bool *holds, size_t *bad_offset, bool generalized) {
    const uint8_t *bytes = (const uint8_t *)text;
    bool spelled = !initial || len > 0u;
    size_t i = 0u;
    /* Every scalar is decoded, so malformed text is refused even when an
     * earlier scalar has already decided the answer. */
    while (i < len) {
        uint32_t scalar = bytes[i];
        uint32_t width = 1u;
        if (bytes[i] >= 0x80u &&
            !cetta_utf8_decode_one_in(bytes, len, i, &scalar, &width, generalized)) {
            if (bad_offset)
                *bad_offset = i;
            return false;
        }
        const CettaCharClass *cls = i == 0u && initial ? initial : rest;
        spelled = spelled && (!cls || cetta_char_class_holds(*cls, scalar));
        i += width;
    }
    *holds = spelled;
    return true;
}

bool cetta_utf8_spelled(const char *text, size_t len,
                        const CettaCharClass *initial,
                        const CettaCharClass *rest,
                        bool *holds, size_t *bad_offset) {
    return cetta_utf8_spelled_in(text, len, initial, rest, holds, bad_offset, false);
}

bool cetta_quoting_scheme_from_name(const char *name, CettaQuotingScheme *out) {
    if (!name || !out)
        return false;
    if (strcmp(name, "metta") == 0)
        *out = CETTA_QUOTING_METTA;
    else if (strcmp(name, "json") == 0)
        *out = CETTA_QUOTING_JSON;
    else if (strcmp(name, "tptp-single") == 0)
        *out = CETTA_QUOTING_TPTP_SINGLE;
    else if (strcmp(name, "tptp-double") == 0)
        *out = CETTA_QUOTING_TPTP_DOUBLE;
    else
        return false;
    return true;
}

typedef struct {
    CettaByteBuffer *out;
    bool ok;
} EscapeSink;

static void escape_sink_emit(void *context, const char *bytes, size_t len) {
    EscapeSink *sink = context;
    if (sink->ok && !cetta_byte_buffer_append(sink->out, bytes, len))
        sink->ok = false;
}

static bool escape_json(const char *text, size_t len, CettaByteBuffer *out,
                        size_t *bad_offset) {
    const uint8_t *bytes = (const uint8_t *)text;
    size_t i = 0u;
    while (i < len) {
        uint8_t c = bytes[i];
        uint32_t scalar = c;
        uint32_t width = 1u;
        if (c >= 0x80u &&
            !cetta_utf8_decode_one(bytes, len, i, &scalar, &width)) {
            if (bad_offset)
                *bad_offset = i;
            return false;
        }
        const char *escape = NULL;
        char hex[7];
        switch (scalar) {
        case '"': escape = "\\\""; break;
        case '\\': escape = "\\\\"; break;
        case '\b': escape = "\\b"; break;
        case '\f': escape = "\\f"; break;
        case '\n': escape = "\\n"; break;
        case '\r': escape = "\\r"; break;
        case '\t': escape = "\\t"; break;
        default:
            if (scalar < 0x20u) {
                snprintf(hex, sizeof hex, "\\u%04x", (unsigned)scalar);
                escape = hex;
            }
            break;
        }
        if (escape ? !cetta_byte_buffer_append(out, escape, strlen(escape))
                   : !cetta_byte_buffer_append(out, text + i, width))
            return false;
        i += width;
    }
    return true;
}

/* TPTP quoted atoms and distinct objects hold printable ASCII only; the quote
 * and the backslash are escaped by a backslash. */
static bool escape_tptp(const char *text, size_t len, uint8_t quote,
                        CettaByteBuffer *out, size_t *bad_offset) {
    for (size_t i = 0u; i < len; i++) {
        uint8_t c = (uint8_t)text[i];
        if (c < 0x20u || c > 0x7eu) {
            if (bad_offset)
                *bad_offset = i;
            return false;
        }
        if ((c == quote || c == '\\') &&
            !cetta_byte_buffer_append_byte(out, '\\'))
            return false;
        if (!cetta_byte_buffer_append_byte(out, c))
            return false;
    }
    return true;
}

bool cetta_string_escape(CettaQuotingScheme scheme, const char *text,
                         size_t len, CettaByteBuffer *out, size_t *bad_offset) {
    switch (scheme) {
    case CETTA_QUOTING_METTA: {
        EscapeSink sink = {out, true};
        cetta_string_literal_escape(text, len, CETTA_STRING_LITERAL_ESCAPED, false,
                                    escape_sink_emit, &sink);
        return sink.ok;
    }
    case CETTA_QUOTING_JSON:
        return escape_json(text, len, out, bad_offset);
    case CETTA_QUOTING_TPTP_SINGLE:
        return escape_tptp(text, len, '\'', out, bad_offset);
    case CETTA_QUOTING_TPTP_DOUBLE:
        return escape_tptp(text, len, '"', out, bad_offset);
    }
    return false;
}

static int hex_digit(uint8_t c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static bool append_scalar(CettaByteBuffer *out, uint32_t scalar) {
    uint8_t encoded[4];
    size_t width = cetta_utf8_encode(scalar, encoded);
    return cetta_byte_buffer_append(out, (const char *)encoded, width);
}

static bool unescape_metta(const char *text, size_t len, CettaByteBuffer *out,
                           size_t *bad_offset) {
    (void)bad_offset;
    size_t i = 0u;
    while (i < len) {
        uint8_t decoded[4];
        size_t written;
        size_t consumed = cetta_string_literal_decode_unit(
            (const uint8_t *)text + i, len - i, decoded, &written);
        if (!cetta_byte_buffer_append(out, (const char *)decoded, written))
            return false;
        i += consumed;
    }
    return true;
}

static bool unescape_json(const char *text, size_t len, CettaByteBuffer *out,
                          size_t *bad_offset) {
    const uint8_t *bytes = (const uint8_t *)text;
    size_t i = 0u;
    while (i < len) {
        size_t at = i;
        uint8_t c = bytes[i];
        if (c < 0x20u)
            goto bad;
        if (c != '\\') {
            uint32_t scalar = c;
            uint32_t width = 1u;
            if (c >= 0x80u &&
                !cetta_utf8_decode_one(bytes, len, i, &scalar, &width))
                goto bad;
            if (!cetta_byte_buffer_append(out, text + i, width))
                return false;
            i += width;
            continue;
        }
        if (i + 1u >= len)
            goto bad;
        uint8_t kind = bytes[i + 1u];
        uint8_t simple = 0u;
        switch (kind) {
        case '"': simple = '"'; break;
        case '\\': simple = '\\'; break;
        case '/': simple = '/'; break;
        case 'b': simple = '\b'; break;
        case 'f': simple = '\f'; break;
        case 'n': simple = '\n'; break;
        case 'r': simple = '\r'; break;
        case 't': simple = '\t'; break;
        default: break;
        }
        if (simple) {
            if (!cetta_byte_buffer_append_byte(out, simple))
                return false;
            i += 2u;
            continue;
        }
        if (kind != 'u' || i + 6u > len)
            goto bad;
        uint32_t unit = 0u;
        for (size_t k = 0u; k < 4u; k++) {
            int digit = hex_digit(bytes[i + 2u + k]);
            if (digit < 0)
                goto bad;
            unit = (unit << 4) | (uint32_t)digit;
        }
        i += 6u;
        if (unit >= 0xd800u && unit <= 0xdbffu) {
            /* A high surrogate must be followed by its low half. */
            uint32_t low = 0u;
            if (i + 6u > len || bytes[i] != '\\' || bytes[i + 1u] != 'u')
                goto bad;
            for (size_t k = 0u; k < 4u; k++) {
                int digit = hex_digit(bytes[i + 2u + k]);
                if (digit < 0)
                    goto bad;
                low = (low << 4) | (uint32_t)digit;
            }
            if (low < 0xdc00u || low > 0xdfffu)
                goto bad;
            unit = 0x10000u + ((unit - 0xd800u) << 10) + (low - 0xdc00u);
            i += 6u;
        } else if (unit >= 0xdc00u && unit <= 0xdfffu) {
            goto bad;
        }
        if (!append_scalar(out, unit))
            return false;
        continue;
    bad:
        if (bad_offset)
            *bad_offset = at;
        return false;
    }
    return true;
}

/* In TPTP quoted text a backslash stands before the character it escapes. */
static bool unescape_tptp(const char *text, size_t len, CettaByteBuffer *out,
                          size_t *bad_offset) {
    for (size_t i = 0u; i < len; i++) {
        if (text[i] == '\\') {
            if (i + 1u >= len) {
                if (bad_offset)
                    *bad_offset = i;
                return false;
            }
            i++;
        }
        if (!cetta_byte_buffer_append_byte(out, (uint8_t)text[i]))
            return false;
    }
    return true;
}

bool cetta_string_unescape(CettaQuotingScheme scheme, const char *text,
                           size_t len, CettaByteBuffer *out,
                           size_t *bad_offset) {
    switch (scheme) {
    case CETTA_QUOTING_METTA:
        return unescape_metta(text, len, out, bad_offset);
    case CETTA_QUOTING_JSON:
        return unescape_json(text, len, out, bad_offset);
    case CETTA_QUOTING_TPTP_SINGLE:
    case CETTA_QUOTING_TPTP_DOUBLE:
        return unescape_tptp(text, len, out, bad_offset);
    }
    return false;
}
