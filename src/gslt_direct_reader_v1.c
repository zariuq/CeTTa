#include "string_literal.h"
#include "gslt_direct_reader_v1.h"
#include "raw_source_region.h"

#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    const uint8_t *input;
    size_t input_len;
    size_t pos;
    uint32_t shifts;
} GSLTDirectCursorV1;

typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} GSLTDirectBytesV1;

typedef struct {
    const GSLTDirectReaderV1Plan *plan;
    GSLTDirectCursorV1 cursor;
    const GSLTDirectAtomProjectionV1 *projection;
    uint32_t tokens;
    uint32_t reductions;
    char *error_buf;
    size_t error_buf_size;
    /* Per-parse ASCII node-kind dispatch (0=none, else GSLT_DISP_*).
     * Keeping it in the parse state preserves the one-load hot path without
     * assuming that a caller-owned plan pointer has process-lifetime identity. */
    uint8_t ascii_dispatch[256];
    /* The same dispatch for an element of a list. */
    uint8_t list_ascii_dispatch[256];
} GSLTDirectStateV1;

enum {
    GSLT_DISP_NONE = 0,
    GSLT_DISP_STRING,
    GSLT_DISP_VAR,
    GSLT_DISP_EXPR,
    GSLT_DISP_LIST,
    GSLT_DISP_WORD
};

static void gslt_direct_reader_v1_error(char *buf, size_t size,
                                        const char *format, ...) {
    va_list arguments;
    if (!buf || size == 0u)
        return;
    va_start(arguments, format);
    (void)vsnprintf(buf, size, format, arguments);
    va_end(arguments);
}

static void gslt_direct_reader_v1_error_position(
    char *buf, size_t size, const GSLTDirectCursorV1 *cursor) {
    if (!buf || !size || !cursor || (!cursor->input && cursor->input_len))
        return;
    char detail[512];
    snprintf(detail, sizeof(detail), "%s", buf);
    size_t position = cursor->pos, line = 1u, column = 1u;
    const char *offset = strstr(detail, "at byte ");
    if (offset) {
        size_t explicit_position;
        if (sscanf(offset, "at byte %zu", &explicit_position) == 1 &&
            explicit_position <= cursor->input_len)
            position = explicit_position;
    }
    for (size_t i = 0u; i < position && i < cursor->input_len; i++) {
        if (cursor->input[i] == '\n') { line++; column = 1u; }
        else if ((cursor->input[i] & 0xc0u) != 0x80u) column++;
    }
    gslt_direct_reader_v1_error(buf, size, "line %zu, column %zu: %s",
        line, column, detail[0] ? detail : "source syntax rejected");
}

/* The atoms a region is made of, by the callbacks of the surrounding reader. */
typedef struct {
    void *context;
    AtomId (*string)(void *context, const uint8_t *bytes, size_t length);
    AtomId (*word)(void *context, const uint8_t *bytes, size_t length);
    AtomId (*expression)(void *context, const AtomId *children, size_t length);
    AtomId (*variable)(void *context, const uint8_t *bytes, size_t length);
    AtomId (*marked_variable)(void *context, const uint8_t *bytes, size_t length,
                              bool anonymous);
} GSLTDirectRegionAtomsV1;

/* (NAME# "BODY" $x ...), as raw_source_region.h describes it. */
static AtomId gslt_direct_named_region(
    const uint8_t *input, const CettaRawSourceRegion *region,
    const GSLTDirectRegionAtomsV1 *atoms) {
    const uint8_t *body = input + region->body_start;
    size_t length = region->body_end - region->body_start;
    CettaRawSourceName *names;
    size_t count, used = 0u;
    if (!cetta_raw_source_variables(body, length, &names, &count)) return CETTA_ATOM_ID_NONE;
    AtomId *children = cetta_malloc((count + 2u) * sizeof(*children));
    if (!children) {
        free(names);
        return CETTA_ATOM_ID_NONE;
    }
    children[used++] = atoms->word(atoms->context, input + region->start,
                                   region->name_end - region->start + region->fence_depth);
    children[used++] = atoms->string(atoms->context, body, length);
    for (size_t i = 0u; i < count; ++i) {
        const uint8_t *name = body + names[i].at;
        /* An anonymous variable stands for nothing outside its place. */
        if (atoms->marked_variable && names[i].length == 1u && *name == (uint8_t)'_') continue;
        children[used++] = atoms->marked_variable
            ? atoms->marked_variable(atoms->context, name, names[i].length, false)
            : atoms->variable(atoms->context, name, names[i].length);
    }
    free(names);
    AtomId result = atoms->expression(atoms->context, children, used);
    for (size_t i = 0u; i < used; ++i)
        if (children[i] == CETTA_ATOM_ID_NONE) result = CETTA_ATOM_ID_NONE;
    free(children);
    return result;
}

/* A lexical service returns original source spans; the surrounding reader
 * chooses whether it is part of its profile. No guest constructor runs. */
static bool gslt_direct_raw_region(
    bool enabled, GSLTDirectCursorV1 *cursor, const GSLTDirectRegionAtomsV1 *atoms,
    AtomId *result, char *error, size_t error_size) {
    if (!enabled) return false;
    CettaRawSourceRegion region;
    CettaRawSourceStatus status = cetta_raw_source_scan(
        cursor->input, cursor->input_len, cursor->pos, &region);
    if (status == CETTA_RAW_NOT_PRESENT) return false;
    *result = CETTA_ATOM_ID_NONE;
    if (status != CETTA_RAW_COMPLETE) {
        gslt_direct_reader_v1_error(error, error_size,
            "%s at byte %zu", status == CETTA_RAW_INCOMPLETE
                ? "incomplete raw source region" : "invalid UTF-8 in raw source region",
            region.error_offset);
        return true;
    }
    *result = cetta_raw_source_is_text(cursor->input, &region)
        ? atoms->string(atoms->context, cursor->input + region.body_start,
                        region.body_end - region.body_start)
        : gslt_direct_named_region(cursor->input, &region, atoms);
    /* The scanner has validated UTF-8. Count scalar shifts consistently
     * with the rest of the direct reader, retaining the original bytes. */
    for (size_t i = cursor->pos; i < region.end; ++i)
        if ((cursor->input[i] & 0xc0u) != 0x80u) ++cursor->shifts;
    cursor->pos = region.end;
    return true;
}

static bool gslt_direct_reader_v1_cp_in(const uint32_t *points,
                                        uint32_t point_len,
                                        uint32_t codepoint) {
    uint32_t lo = 0u;
    uint32_t hi = point_len;
    while (lo < hi) {
        uint32_t middle = lo + (hi - lo) / 2u;
        if (points[middle] < codepoint)
            lo = middle + 1u;
        else
            hi = middle;
    }
    return lo < point_len && points[lo] == codepoint;
}

static inline bool gslt_direct_reader_v1_class_contains(
    const GSLTDirectScalarClassV1 *scalar_class, uint32_t codepoint) {
    bool found;
    if (!scalar_class || codepoint > UINT32_C(0x10ffff))
        return false;
    if (codepoint < 256u && scalar_class->ascii)
        return scalar_class->ascii[codepoint] != 0u;
    found = gslt_direct_reader_v1_cp_in(
        scalar_class->points, scalar_class->point_len, codepoint);
    return scalar_class->complement ? !found : found;
}

static bool gslt_direct_reader_v1_decode(
    const uint8_t *input, size_t input_len, size_t pos,
    uint32_t *codepoint_out, size_t *width_out) {
    uint8_t first;
    uint32_t codepoint;
    size_t width;

    if (!input || pos >= input_len || !codepoint_out || !width_out)
        return false;
    first = input[pos];
    if (first < UINT8_C(0x80)) {
        *codepoint_out = first;
        *width_out = 1u;
        return true;
    }
    if (first >= UINT8_C(0xc2) && first <= UINT8_C(0xdf)) {
        width = 2u;
        codepoint = first & UINT32_C(0x1f);
    } else if (first >= UINT8_C(0xe0) && first <= UINT8_C(0xef)) {
        width = 3u;
        codepoint = first & UINT32_C(0x0f);
    } else if (first >= UINT8_C(0xf0) && first <= UINT8_C(0xf4)) {
        width = 4u;
        codepoint = first & UINT32_C(0x07);
    } else {
        return false;
    }
    if (width > input_len - pos)
        return false;
    for (size_t index = 1u; index < width; index++) {
        uint8_t byte = input[pos + index];
        if ((byte & UINT8_C(0xc0)) != UINT8_C(0x80))
            return false;
        codepoint = (codepoint << 6u) | (byte & UINT32_C(0x3f));
    }
    if ((width == 2u && codepoint < UINT32_C(0x80)) ||
        (width == 3u && codepoint < UINT32_C(0x800)) ||
        (width == 4u && codepoint < UINT32_C(0x10000)) ||
        codepoint > UINT32_C(0x10ffff) ||
        (codepoint >= UINT32_C(0xd800) &&
         codepoint <= UINT32_C(0xdfff))) {
        return false;
    }
    *codepoint_out = codepoint;
    *width_out = width;
    return true;
}

static bool gslt_direct_reader_v1_peek(
    const GSLTDirectCursorV1 *cursor, uint32_t *codepoint_out,
    size_t *width_out) {
    return cursor && cursor->pos < cursor->input_len &&
           gslt_direct_reader_v1_decode(
               cursor->input, cursor->input_len, cursor->pos,
               codepoint_out, width_out);
}

static bool gslt_direct_reader_v1_next(
    GSLTDirectCursorV1 *cursor, uint32_t *codepoint_out,
    size_t *width_out) {
    size_t width;
    uint32_t codepoint;
    if (!gslt_direct_reader_v1_peek(cursor, &codepoint, &width))
        return false;
    cursor->pos += width;
    cursor->shifts++;
    if (codepoint_out)
        *codepoint_out = codepoint;
    if (width_out)
        *width_out = width;
    return true;
}

static inline void gslt_direct_reader_v1_consume_width(
    GSLTDirectCursorV1 *cursor, size_t width) {
    cursor->pos += width;
    cursor->shifts++;
}

static bool gslt_direct_reader_v1_literal_contains(
    const uint32_t *values, uint32_t value_len, uint32_t codepoint) {
    for (uint32_t index = 0u; index < value_len; index++)
        if (values[index] == codepoint)
            return true;
    return false;
}

static bool gslt_direct_reader_v1_boundary(
    const GSLTDirectBoundaryV1 *boundary,
    const GSLTDirectCursorV1 *cursor) {
    uint32_t codepoint;
    size_t width;
    if (!boundary || !cursor)
        return false;
    if (cursor->pos == cursor->input_len)
        return boundary->allow_eof;
    if (cursor->input[cursor->pos] < UINT8_C(0x80)) {
        codepoint = cursor->input[cursor->pos];
        width = 1u;
    } else if (!gslt_direct_reader_v1_peek(cursor, &codepoint, &width)) {
        return false;
    }
    (void)width;
    if (gslt_direct_reader_v1_literal_contains(
            boundary->literals, boundary->literal_len, codepoint)) {
        return true;
    }
    for (uint32_t index = 0u; index < boundary->class_len; index++)
        if (gslt_direct_reader_v1_class_contains(
                boundary->classes[index], codepoint)) {
            return true;
        }
    return false;
}

static bool gslt_direct_reader_v1_match_literal(
    GSLTDirectCursorV1 *cursor, const uint32_t *literal,
    uint32_t literal_len) {
    GSLTDirectCursorV1 probe;
    if (!cursor || (literal_len > 0u && !literal))
        return false;
    probe = *cursor;
    for (uint32_t index = 0u; index < literal_len; index++) {
        uint32_t codepoint;
        if (!gslt_direct_reader_v1_next(&probe, &codepoint, NULL) ||
            codepoint != literal[index]) {
            return false;
        }
    }
    *cursor = probe;
    return true;
}

static bool gslt_direct_reader_v1_bytes_reserve(
    GSLTDirectBytesV1 *bytes, size_t extra) {
    size_t needed;
    size_t cap;
    if (!bytes || extra > SIZE_MAX - bytes->len)
        return false;
    needed = bytes->len + extra;
    if (needed <= bytes->cap)
        return true;
    cap = bytes->cap ? bytes->cap : 32u;
    while (cap < needed) {
        if (cap > SIZE_MAX / 2u) {
            cap = needed;
            break;
        }
        cap *= 2u;
    }
    uint8_t *data = cetta_realloc(bytes->data, cap);
    if (!data) return false;
    bytes->data = data;
    bytes->cap = cap;
    return true;
}

static bool gslt_direct_reader_v1_bytes_append(
    GSLTDirectBytesV1 *bytes, const uint8_t *source, size_t source_len) {
    if (!gslt_direct_reader_v1_bytes_reserve(bytes, source_len))
        return false;
    if (source_len > 0u)
        memcpy(bytes->data + bytes->len, source, source_len);
    bytes->len += source_len;
    return true;
}

static bool gslt_direct_reader_v1_bytes_append_codepoint(
    GSLTDirectBytesV1 *bytes, uint32_t codepoint) {
    uint8_t encoded[4];
    size_t len;
    if (codepoint > UINT32_C(0x10ffff) ||
        (codepoint >= UINT32_C(0xd800) &&
         codepoint <= UINT32_C(0xdfff))) {
        return false;
    }
    if (codepoint <= UINT32_C(0x7f)) {
        encoded[0] = (uint8_t)codepoint;
        len = 1u;
    } else if (codepoint <= UINT32_C(0x7ff)) {
        encoded[0] = (uint8_t)(UINT32_C(0xc0) | (codepoint >> 6u));
        encoded[1] = (uint8_t)(UINT32_C(0x80) | (codepoint & UINT32_C(0x3f)));
        len = 2u;
    } else if (codepoint <= UINT32_C(0xffff)) {
        encoded[0] = (uint8_t)(UINT32_C(0xe0) | (codepoint >> 12u));
        encoded[1] = (uint8_t)(UINT32_C(0x80) |
                               ((codepoint >> 6u) & UINT32_C(0x3f)));
        encoded[2] = (uint8_t)(UINT32_C(0x80) | (codepoint & UINT32_C(0x3f)));
        len = 3u;
    } else {
        encoded[0] = (uint8_t)(UINT32_C(0xf0) | (codepoint >> 18u));
        encoded[1] = (uint8_t)(UINT32_C(0x80) |
                               ((codepoint >> 12u) & UINT32_C(0x3f)));
        encoded[2] = (uint8_t)(UINT32_C(0x80) |
                               ((codepoint >> 6u) & UINT32_C(0x3f)));
        encoded[3] = (uint8_t)(UINT32_C(0x80) | (codepoint & UINT32_C(0x3f)));
        len = 4u;
    }
    return gslt_direct_reader_v1_bytes_append(bytes, encoded, len);
}

static int gslt_direct_reader_v1_digit(uint32_t codepoint,
                                       uint32_t radix) {
    uint32_t value;
    if (codepoint >= (uint32_t)'0' && codepoint <= (uint32_t)'9')
        value = codepoint - (uint32_t)'0';
    else if (codepoint >= (uint32_t)'a' && codepoint <= (uint32_t)'z')
        value = codepoint - (uint32_t)'a' + 10u;
    else if (codepoint >= (uint32_t)'A' && codepoint <= (uint32_t)'Z')
        value = codepoint - (uint32_t)'A' + 10u;
    else
        return -1;
    return value < radix ? (int)value : -1;
}

static bool gslt_direct_reader_v1_simple_target(
    const GSLTDirectReaderV1Plan *plan, uint32_t source,
    uint32_t *target_out) {
    for (uint32_t index = 0u; index < plan->simple_map_len; index++) {
        if (plan->simple_map[index].source == source) {
            if (target_out)
                *target_out = plan->simple_map[index].target;
            return true;
        }
    }
    return false;
}

static bool gslt_direct_reader_v1_skip(GSLTDirectStateV1 *state) {
    const GSLTDirectReaderV1Plan *plan = state->plan;
    for (;;) {
        uint32_t codepoint;
        size_t width;
        if (state->cursor.pos == state->cursor.input_len)
            return true;
        if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
            codepoint = state->cursor.input[state->cursor.pos];
            width = 1u;
        } else if (!gslt_direct_reader_v1_peek(
                       &state->cursor, &codepoint, &width)) {
            gslt_direct_reader_v1_error(
                state->error_buf, state->error_buf_size,
                "compiled reader encountered malformed UTF-8");
            return false;
        }
        if (gslt_direct_reader_v1_class_contains(
                plan->whitespace, codepoint)) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            continue;
        }
        if (codepoint != plan->comment_marker)
            return true;
        gslt_direct_reader_v1_consume_width(&state->cursor, width);
        while (state->cursor.pos < state->cursor.input_len) {
            if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
                codepoint = state->cursor.input[state->cursor.pos];
                width = 1u;
            } else if (!gslt_direct_reader_v1_peek(
                           &state->cursor, &codepoint, &width)) {
                gslt_direct_reader_v1_error(
                    state->error_buf, state->error_buf_size,
                    "compiled reader encountered malformed UTF-8");
                return false;
            }
            if (!gslt_direct_reader_v1_class_contains(
                    plan->comment_body, codepoint)) {
                break;
            }
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
        }
        if (!gslt_direct_reader_v1_boundary(
                &plan->comment_boundary, &state->cursor)) {
            gslt_direct_reader_v1_error(
                state->error_buf, state->error_buf_size,
                "compiled reader comment boundary rejected the source");
            return false;
        }
    }
}

static AtomId gslt_direct_reader_v1_parse_atom(
    GSLTDirectStateV1 *state, uint32_t depth, bool in_list);

/* A word; inside a list it uses the list classes and boundary. */
static AtomId gslt_direct_reader_v1_parse_word(
    GSLTDirectStateV1 *state, bool in_list) {
    const GSLTDirectScalarClassV1 *start_class =
        in_list ? state->plan->list_word_start : state->plan->word_start;
    const GSLTDirectScalarClassV1 *tail_class =
        in_list ? state->plan->list_word_tail : state->plan->word_tail;
    const GSLTDirectBoundaryV1 *boundary =
        in_list ? &state->plan->list_boundary : &state->plan->word_boundary;
    size_t start = state->cursor.pos;
    uint32_t codepoint;
    size_t width;
    if (state->cursor.pos >= state->cursor.input_len)
        return CETTA_ATOM_ID_NONE;
    if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
        codepoint = state->cursor.input[state->cursor.pos];
        width = 1u;
    } else if (!gslt_direct_reader_v1_peek(
                   &state->cursor, &codepoint, &width)) {
        return CETTA_ATOM_ID_NONE;
    }
    /* Inside a list a word may start with the bar when more follows; the
     * bar alone is the rest marker. */
    bool barred = in_list && codepoint == state->plan->list_rest;
    if (!barred &&
        !gslt_direct_reader_v1_class_contains(start_class, codepoint)) {
        return CETTA_ATOM_ID_NONE;
    }
    gslt_direct_reader_v1_consume_width(&state->cursor, width);
    size_t tail_start = state->cursor.pos;
    while (state->cursor.pos < state->cursor.input_len) {
        if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
            codepoint = state->cursor.input[state->cursor.pos];
            width = 1u;
        } else if (!gslt_direct_reader_v1_peek(
                       &state->cursor, &codepoint, &width)) {
            return CETTA_ATOM_ID_NONE;
        }
        if (!gslt_direct_reader_v1_class_contains(tail_class, codepoint))
            break;
        gslt_direct_reader_v1_consume_width(&state->cursor, width);
    }
    if ((barred && state->cursor.pos == tail_start) ||
        !gslt_direct_reader_v1_boundary(boundary, &state->cursor)) {
        state->cursor.pos = start;
        return CETTA_ATOM_ID_NONE;
    }
    return state->projection->word_bytes(
        state->projection->context, state->cursor.input + start,
        state->cursor.pos - start);
}

/* A variable; inside a list it uses the list class and boundary. */
static AtomId gslt_direct_reader_v1_parse_variable(
    GSLTDirectStateV1 *state, bool in_list) {
    const GSLTDirectScalarClassV1 *tail_class =
        in_list ? state->plan->list_variable_tail : state->plan->variable_tail;
    const GSLTDirectBoundaryV1 *boundary =
        in_list ? &state->plan->list_boundary : &state->plan->variable_boundary;
    size_t start;
    uint32_t codepoint;
    size_t width;
    if (state->cursor.pos >= state->cursor.input_len)
        return CETTA_ATOM_ID_NONE;
    if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
        codepoint = state->cursor.input[state->cursor.pos];
        width = 1u;
    } else if (!gslt_direct_reader_v1_peek(
                   &state->cursor, &codepoint, &width)) {
        return CETTA_ATOM_ID_NONE;
    }
    if (codepoint != state->plan->variable_marker) {
        return CETTA_ATOM_ID_NONE;
    }
    gslt_direct_reader_v1_consume_width(&state->cursor, width);
    start = state->cursor.pos;
    if (start >= state->cursor.input_len)
        return CETTA_ATOM_ID_NONE;
    if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
        codepoint = state->cursor.input[state->cursor.pos];
        width = 1u;
    } else if (!gslt_direct_reader_v1_peek(
                   &state->cursor, &codepoint, &width)) {
        return CETTA_ATOM_ID_NONE;
    }
    if (!gslt_direct_reader_v1_class_contains(tail_class, codepoint)) {
        return CETTA_ATOM_ID_NONE;
    }
    do {
        gslt_direct_reader_v1_consume_width(&state->cursor, width);
        if (state->cursor.pos == state->cursor.input_len)
            break;
        if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
            codepoint = state->cursor.input[state->cursor.pos];
            width = 1u;
        } else if (!gslt_direct_reader_v1_peek(
                       &state->cursor, &codepoint, &width)) {
            return CETTA_ATOM_ID_NONE;
        }
    } while (gslt_direct_reader_v1_class_contains(tail_class, codepoint));
    if (!gslt_direct_reader_v1_boundary(boundary, &state->cursor))
        return CETTA_ATOM_ID_NONE;
    return state->projection->variable_bytes(
        state->projection->context, state->cursor.input + start,
        state->cursor.pos - start);
}

static bool gslt_direct_reader_v1_parse_byte_escape(
    GSLTDirectStateV1 *state, GSLTDirectBytesV1 *decoded) {
    GSLTDirectCursorV1 probe = state->cursor;
    uint32_t value = 0u;
    if (!gslt_direct_reader_v1_match_literal(
            &probe, state->plan->byte_prefix,
            state->plan->byte_prefix_len))
        return false;
    for (uint32_t index = 0u;
         index < state->plan->byte_digit_class_len; index++) {
        uint32_t codepoint;
        int digit;
        if (!gslt_direct_reader_v1_next(&probe, &codepoint, NULL) ||
            !gslt_direct_reader_v1_class_contains(
                state->plan->byte_digit_classes[index], codepoint) ||
            (digit = gslt_direct_reader_v1_digit(
                 codepoint, state->plan->byte_radix)) < 0) {
            return false;
        }
        if (value > (UINT32_MAX - (uint32_t)digit) /
                        state->plan->byte_radix) {
            return false;
        }
        value = value * state->plan->byte_radix + (uint32_t)digit;
    }
    if (state->plan->byte_digit_class_len < state->plan->byte_hex_min ||
        state->plan->byte_digit_class_len > state->plan->byte_hex_max ||
        value > state->plan->byte_value_max || value > UINT32_C(0xff)) {
        return false;
    }
    {
        /* A byte escape denotes one byte, which may be NUL and need not
         * begin a UTF-8 sequence; below 0x80 it is also that scalar. */
        uint8_t byte = (uint8_t)value;
        if (!gslt_direct_reader_v1_bytes_append(decoded, &byte, 1u))
            return false;
    }
    state->cursor = probe;
    return true;
}

static bool gslt_direct_reader_v1_parse_unicode_escape(
    GSLTDirectStateV1 *state, GSLTDirectBytesV1 *decoded) {
    GSLTDirectCursorV1 probe = state->cursor;
    uint32_t state_id = 0u;
    uint32_t digits = 0u;
    uint32_t value = 0u;
    if (!gslt_direct_reader_v1_match_literal(
            &probe, state->plan->unicode_prefix,
            state->plan->unicode_prefix_len))
        return false;
    for (;;) {
        uint32_t codepoint;
        size_t width;
        int digit;
        int16_t next_state;
        if (probe.pos >= probe.input_len)
            return false;
        if (probe.input[probe.pos] < UINT8_C(0x80)) {
            codepoint = probe.input[probe.pos];
            width = 1u;
        } else if (!gslt_direct_reader_v1_peek(
                       &probe, &codepoint, &width))
            return false;
        if (codepoint == state->plan->unicode_suffix) {
            if (!state->plan->unicode_accepting[state_id] ||
                digits < state->plan->unicode_hex_min ||
                digits > state->plan->unicode_hex_max ||
                value > state->plan->unicode_value_max ||
                !gslt_direct_reader_v1_bytes_append_codepoint(
                    decoded, value)) {
                return false;
            }
            gslt_direct_reader_v1_consume_width(&probe, width);
            state->cursor = probe;
            return true;
        }
        if (codepoint >= 256u ||
            (digit = gslt_direct_reader_v1_digit(
                 codepoint, state->plan->unicode_radix)) < 0 ||
            digits == state->plan->unicode_hex_max) {
            return false;
        }
        next_state = state->plan->unicode_transitions[
            (size_t)state_id * 256u + codepoint];
        if (next_state < 0 ||
            (uint32_t)next_state >= state->plan->unicode_state_len)
            return false;
        if (value > (UINT32_MAX - (uint32_t)digit) /
                        state->plan->unicode_radix)
            return false;
        value = value * state->plan->unicode_radix + (uint32_t)digit;
        digits++;
        state_id = (uint32_t)next_state;
        gslt_direct_reader_v1_consume_width(&probe, width);
    }
}

static bool gslt_direct_reader_v1_parse_simple_escape(
    GSLTDirectStateV1 *state, GSLTDirectBytesV1 *decoded) {
    GSLTDirectCursorV1 probe = state->cursor;
    uint32_t source;
    uint32_t target;
    if (!gslt_direct_reader_v1_match_literal(
            &probe, state->plan->simple_prefix,
            state->plan->simple_prefix_len) ||
        !gslt_direct_reader_v1_next(&probe, &source, NULL) ||
        !gslt_direct_reader_v1_simple_target(
            state->plan, source, &target) ||
        !gslt_direct_reader_v1_bytes_append_codepoint(decoded, target)) {
        return false;
    }
    state->cursor = probe;
    return true;
}

static AtomId gslt_direct_reader_v1_parse_string(
    GSLTDirectStateV1 *state) {
    GSLTDirectBytesV1 decoded = {0};
    AtomId result = CETTA_ATOM_ID_NONE;
    uint32_t codepoint;
    size_t width;
    if (state->cursor.pos >= state->cursor.input_len)
        goto done;
    if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
        codepoint = state->cursor.input[state->cursor.pos];
        width = 1u;
    } else if (!gslt_direct_reader_v1_peek(
                   &state->cursor, &codepoint, &width)) {
        goto done;
    }
    if (codepoint != state->plan->string_open)
        goto done;
    gslt_direct_reader_v1_consume_width(&state->cursor, width);
    for (;;) {
        size_t start = state->cursor.pos;
        if (state->cursor.pos >= state->cursor.input_len)
            goto done;
        if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
            codepoint = state->cursor.input[state->cursor.pos];
            width = 1u;
        } else if (!gslt_direct_reader_v1_peek(
                       &state->cursor, &codepoint, &width))
            goto done;
        if (codepoint == state->plan->string_close) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            result = state->projection->string_bytes(
                state->projection->context, decoded.data, decoded.len);
            if (result == CETTA_ATOM_ID_NONE && decoded.len > 0u &&
                memchr(decoded.data, '\0', decoded.len)) {
                gslt_direct_reader_v1_error(
                    state->error_buf, state->error_buf_size,
                    "language projection rejects an embedded NUL");
            }
            goto done;
        }
        if (gslt_direct_reader_v1_class_contains(
                state->plan->string_plain, codepoint)) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!gslt_direct_reader_v1_bytes_append(
                    &decoded, state->cursor.input + start, width))
                goto done;
            continue;
        }
        if (gslt_direct_reader_v1_parse_unicode_escape(state, &decoded) ||
            gslt_direct_reader_v1_parse_byte_escape(state, &decoded) ||
            gslt_direct_reader_v1_parse_simple_escape(state, &decoded)) {
            continue;
        }
        goto done;
    }
done:
    free(decoded.data);
    return result;
}

static AtomId gslt_direct_reader_v1_parse_expression(
    GSLTDirectStateV1 *state, uint32_t depth) {
    AtomId *children = NULL;
    uint32_t len = 0u;
    uint32_t cap = 0u;
    AtomId result = CETTA_ATOM_ID_NONE;
    uint32_t codepoint;
    size_t width;
    if (depth == 0u || state->cursor.pos >= state->cursor.input_len)
        goto done;
    if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
        codepoint = state->cursor.input[state->cursor.pos];
        width = 1u;
    } else if (!gslt_direct_reader_v1_peek(
                   &state->cursor, &codepoint, &width)) {
        goto done;
    }
    if (codepoint != state->plan->expression_open)
        goto done;
    gslt_direct_reader_v1_consume_width(&state->cursor, width);
    for (;;) {
        AtomId child;
        if (!gslt_direct_reader_v1_skip(state))
            goto done;
        if (state->cursor.pos >= state->cursor.input_len)
            goto done;
        if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
            codepoint = state->cursor.input[state->cursor.pos];
            width = 1u;
        } else if (!gslt_direct_reader_v1_peek(
                       &state->cursor, &codepoint, &width))
            goto done;
        if (codepoint == state->plan->expression_close) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            result = state->projection->expression(
                state->projection->context, children, len);
            goto done;
        }
        child = gslt_direct_reader_v1_parse_atom(state, depth - 1u, false);
        if (child == CETTA_ATOM_ID_NONE)
            goto done;
        if (len == cap) {
            uint32_t next = cap ? cap * 2u : 16u;
            if (next < cap || SIZE_MAX / (size_t)next < sizeof(*children))
                goto done;
            AtomId *grown = cetta_realloc(children, (size_t)next * sizeof(*children));
            if (!grown) goto done;
            children = grown;
            cap = next;
        }
        children[len++] = child;
    }
done:
    free(children);
    return result;
}

static bool gslt_direct_reader_v1_peek_at(GSLTDirectStateV1 *state,
                                           uint32_t *codepoint,
                                           size_t *width) {
    if (state->cursor.pos >= state->cursor.input_len)
        return false;
    if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
        *codepoint = state->cursor.input[state->cursor.pos];
        *width = 1u;
        return true;
    }
    return gslt_direct_reader_v1_peek(&state->cursor, codepoint, width);
}

/* At the bar alone: the bar followed by the end of a list word. */
static bool gslt_direct_reader_v1_at_list_bar(GSLTDirectStateV1 *state) {
    GSLTDirectCursorV1 probe = state->cursor;
    uint32_t codepoint;
    size_t width;
    if (probe.pos >= probe.input_len ||
        !gslt_direct_reader_v1_peek(&probe, &codepoint, &width) ||
        codepoint != state->plan->list_rest)
        return false;
    gslt_direct_reader_v1_consume_width(&probe, width);
    return gslt_direct_reader_v1_boundary(&state->plan->list_boundary, &probe);
}

static AtomId gslt_direct_reader_v1_parse_list_element(
    GSLTDirectStateV1 *state, uint32_t depth) {
    uint32_t codepoint;
    size_t width;
    if (gslt_direct_reader_v1_peek_at(state, &codepoint, &width) &&
        codepoint == state->plan->list_rest)
        return gslt_direct_reader_v1_parse_word(state, true);
    return gslt_direct_reader_v1_parse_atom(state, depth, true);
}

/* [x y ...] or [x y ... | rest]: elements separated by layout, then
 * optionally the bar alone and one rest element, then the close. */
static AtomId gslt_direct_reader_v1_parse_list(
    GSLTDirectStateV1 *state, uint32_t depth) {
    const GSLTDirectReaderV1Plan *plan = state->plan;
    AtomId *elems = NULL;
    uint32_t len = 0u;
    uint32_t cap = 0u;
    AtomId rest = CETTA_ATOM_ID_NONE;
    AtomId result = CETTA_ATOM_ID_NONE;
    uint32_t codepoint;
    size_t width;
    if (depth == 0u || !state->projection->list ||
        !gslt_direct_reader_v1_peek_at(state, &codepoint, &width) ||
        codepoint != plan->list_open)
        goto done;
    gslt_direct_reader_v1_consume_width(&state->cursor, width);
    for (;;) {
        if (!gslt_direct_reader_v1_skip(state))
            goto done;
        if (!gslt_direct_reader_v1_peek_at(state, &codepoint, &width))
            goto malformed;
        if (codepoint == plan->list_close) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            break;
        }
        if (gslt_direct_reader_v1_at_list_bar(state)) {
            if (len == 0u)
                goto malformed;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!gslt_direct_reader_v1_skip(state))
                goto done;
            rest = gslt_direct_reader_v1_parse_list_element(state, depth - 1u);
            if (rest == CETTA_ATOM_ID_NONE || !gslt_direct_reader_v1_skip(state) ||
                !gslt_direct_reader_v1_peek_at(state, &codepoint, &width) ||
                codepoint != plan->list_close)
                goto malformed;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            break;
        }
        AtomId element =
            gslt_direct_reader_v1_parse_list_element(state, depth - 1u);
        if (element == CETTA_ATOM_ID_NONE)
            goto malformed;
        if (len == cap) {
            uint32_t next = cap ? cap * 2u : 8u;
            if (next < cap || SIZE_MAX / (size_t)next < sizeof(*elems))
                goto done;
            AtomId *grown = cetta_realloc(elems, (size_t)next * sizeof(*elems));
            if (!grown) goto done;
            elems = grown;
            cap = next;
        }
        elems[len++] = element;
    }
    result = state->projection->list(state->projection->context, elems, len,
                                     rest);
    goto done;
malformed:
    if (state->error_buf && state->error_buf_size > 0u &&
        state->error_buf[0] == '\0')
        gslt_direct_reader_v1_error(
            state->error_buf, state->error_buf_size,
            "a list is its elements separated by layout, optionally a bar and "
            "one rest, in brackets");
done:
    free(elems);
    return result;
}

static AtomId gslt_direct_reader_v1_parse_atom(
    GSLTDirectStateV1 *state, uint32_t depth, bool in_list) {
    uint32_t codepoint;
    size_t width;
    AtomId result;
    if (state->cursor.pos >= state->cursor.input_len)
        return CETTA_ATOM_ID_NONE;
    if (depth == 0u) {
        gslt_direct_reader_v1_error(state->error_buf, state->error_buf_size,
            "an expression is nested deeper than %u levels, the limit of this reader",
            (unsigned)state->plan->depth_limit);
        return CETTA_ATOM_ID_NONE;
    }
    const GSLTDirectAtomProjectionV1 *projection = state->projection;
    if (gslt_direct_raw_region(state->plan->raw_source_regions, &state->cursor,
            &(GSLTDirectRegionAtomsV1){
                .context = projection->context, .string = projection->string_bytes,
                .word = projection->word_bytes, .expression = projection->expression,
                .variable = projection->variable_bytes},
            &result, state->error_buf, state->error_buf_size)) {
        if (result != CETTA_ATOM_ID_NONE) { state->tokens++; state->reductions++; }
        return result;
    }
    if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
        /* ASCII fast path: a single indexed dispatch precomputed to preserve
         * the exact branch order (string, variable, expression, list, word). */
        const uint8_t *dispatch =
            in_list ? state->list_ascii_dispatch : state->ascii_dispatch;
        switch (dispatch[state->cursor.input[state->cursor.pos]]) {
        case GSLT_DISP_STRING:
            result = gslt_direct_reader_v1_parse_string(state);
            break;
        case GSLT_DISP_VAR:
            result = gslt_direct_reader_v1_parse_variable(state, in_list);
            break;
        case GSLT_DISP_EXPR:
            result = gslt_direct_reader_v1_parse_expression(state, depth);
            break;
        case GSLT_DISP_LIST:
            result = gslt_direct_reader_v1_parse_list(state, depth);
            break;
        case GSLT_DISP_WORD:
            result = gslt_direct_reader_v1_parse_word(state, in_list);
            break;
        default:
            result = CETTA_ATOM_ID_NONE;
            break;
        }
    } else if (!gslt_direct_reader_v1_peek(&state->cursor, &codepoint, &width)) {
        return CETTA_ATOM_ID_NONE;
    } else if (codepoint == state->plan->string_open) {
        result = gslt_direct_reader_v1_parse_string(state);
    } else if (codepoint == state->plan->variable_marker) {
        result = gslt_direct_reader_v1_parse_variable(state, in_list);
    } else if (codepoint == state->plan->expression_open) {
        result = gslt_direct_reader_v1_parse_expression(state, depth);
    } else if (state->plan->list_open != 0u &&
               codepoint == state->plan->list_open) {
        result = gslt_direct_reader_v1_parse_list(state, depth);
    } else if (gslt_direct_reader_v1_class_contains(
                   in_list ? state->plan->list_word_start
                           : state->plan->word_start, codepoint)) {
        result = gslt_direct_reader_v1_parse_word(state, in_list);
    } else {
        result = CETTA_ATOM_ID_NONE;
    }
    if (result != CETTA_ATOM_ID_NONE) {
        state->tokens++;
        state->reductions++;
    }
    return result;
}

static bool gslt_direct_reader_v1_class_valid(
    const GSLTDirectScalarClassV1 *scalar_class) {
    if (!scalar_class || !scalar_class->ascii ||
        (scalar_class->point_len > 0u && !scalar_class->points))
        return false;
    for (uint32_t index = 0u; index < scalar_class->point_len; index++) {
        if (scalar_class->points[index] > UINT32_C(0x10ffff) ||
            (scalar_class->points[index] >= UINT32_C(0xd800) &&
             scalar_class->points[index] <= UINT32_C(0xdfff)) ||
            (index > 0u &&
             scalar_class->points[index - 1u] >=
                 scalar_class->points[index])) {
            return false;
        }
    }
    for (uint32_t codepoint = 0u; codepoint < 256u; codepoint++) {
        bool found = gslt_direct_reader_v1_cp_in(
            scalar_class->points, scalar_class->point_len, codepoint);
        bool expected = scalar_class->complement ? !found : found;
        if (scalar_class->ascii[codepoint] > 1u ||
            (scalar_class->ascii[codepoint] != 0u) != expected)
            return false;
    }
    return true;
}

static bool gslt_direct_reader_v1_scalar_valid(uint32_t codepoint) {
    return codepoint <= UINT32_C(0x10ffff) &&
           !(codepoint >= UINT32_C(0xd800) &&
             codepoint <= UINT32_C(0xdfff));
}

static bool gslt_direct_reader_v1_sha256_valid(const char *digest) {
    if (!digest)
        return false;
    for (size_t index = 0u; index < 64u; index++) {
        char byte = digest[index];
        if (!((byte >= '0' && byte <= '9') ||
              (byte >= 'a' && byte <= 'f'))) {
            return false;
        }
    }
    return digest[64] == '\0';
}

static bool gslt_direct_reader_v1_sequence_valid(
    const uint32_t *sequence, uint32_t sequence_len) {
    if (sequence_len == 0u || !sequence)
        return false;
    for (uint32_t index = 0u; index < sequence_len; index++)
        if (!gslt_direct_reader_v1_scalar_valid(sequence[index]))
            return false;
    return true;
}

static bool gslt_direct_reader_v1_class_disjoint(
    const GSLTDirectScalarClassV1 *left,
    const GSLTDirectScalarClassV1 *right) {
    if (!left || !right)
        return false;
    if (!left->complement) {
        for (uint32_t index = 0u; index < left->point_len; index++)
            if (gslt_direct_reader_v1_class_contains(
                    right, left->points[index]))
                return false;
        return true;
    }
    if (!right->complement) {
        for (uint32_t index = 0u; index < right->point_len; index++)
            if (gslt_direct_reader_v1_class_contains(
                    left, right->points[index]))
                return false;
        return true;
    }
    {
        uint32_t left_index = 0u;
        uint32_t right_index = 0u;
        uint64_t excluded_union_len = 0u;
        const uint64_t scalar_len = UINT64_C(0x110000) - UINT64_C(0x800);
        while (left_index < left->point_len ||
               right_index < right->point_len) {
            uint32_t next;
            if (right_index >= right->point_len ||
                (left_index < left->point_len &&
                 left->points[left_index] < right->points[right_index])) {
                next = left->points[left_index++];
            } else if (left_index >= left->point_len ||
                       right->points[right_index] <
                           left->points[left_index]) {
                next = right->points[right_index++];
            } else {
                next = left->points[left_index];
                left_index++;
                right_index++;
            }
            (void)next;
            excluded_union_len++;
        }
        return excluded_union_len == scalar_len;
    }
}

static bool gslt_direct_reader_v1_boundary_valid(
    const GSLTDirectBoundaryV1 *boundary,
    const GSLTDirectScalarClassV1 *consumed_class) {
    if (!boundary ||
        (boundary->literal_len > 0u && !boundary->literals) ||
        (boundary->class_len > 0u && !boundary->classes) ||
        (!boundary->allow_eof && boundary->literal_len == 0u &&
         boundary->class_len == 0u)) {
        return false;
    }
    for (uint32_t index = 0u; index < boundary->literal_len; index++) {
        uint32_t codepoint = boundary->literals[index];
        if (!gslt_direct_reader_v1_scalar_valid(codepoint) ||
            (index > 0u && boundary->literals[index - 1u] >= codepoint) ||
            (consumed_class && gslt_direct_reader_v1_class_contains(
                                   consumed_class, codepoint))) {
            return false;
        }
    }
    for (uint32_t index = 0u; index < boundary->class_len; index++) {
        const GSLTDirectScalarClassV1 *boundary_class =
            boundary->classes[index];
        if (!gslt_direct_reader_v1_class_valid(boundary_class) ||
            (consumed_class && !gslt_direct_reader_v1_class_disjoint(
                                   consumed_class, boundary_class))) {
            return false;
        }
        for (uint32_t previous = 0u; previous < index; previous++)
            if (boundary->classes[previous] == boundary_class)
                return false;
    }
    return true;
}

static bool gslt_direct_reader_v1_boundary_contains_codepoint(
    const GSLTDirectBoundaryV1 *boundary, uint32_t codepoint) {
    if (gslt_direct_reader_v1_literal_contains(
            boundary->literals, boundary->literal_len, codepoint)) {
        return true;
    }
    for (uint32_t index = 0u; index < boundary->class_len; index++)
        if (gslt_direct_reader_v1_class_contains(
                boundary->classes[index], codepoint)) {
            return true;
        }
    return false;
}

static bool gslt_direct_reader_v1_boundary_disjoint_class(
    const GSLTDirectBoundaryV1 *boundary,
    const GSLTDirectScalarClassV1 *scalar_class) {
    for (uint32_t index = 0u; index < boundary->literal_len; index++)
        if (gslt_direct_reader_v1_class_contains(
                scalar_class, boundary->literals[index])) {
            return false;
        }
    for (uint32_t index = 0u; index < boundary->class_len; index++)
        if (!gslt_direct_reader_v1_class_disjoint(
                boundary->classes[index], scalar_class)) {
            return false;
        }
    return true;
}

static uint32_t gslt_direct_reader_v1_common_prefix_len(
    const uint32_t *left, uint32_t left_len,
    const uint32_t *right, uint32_t right_len) {
    uint32_t length = 0u;
    while (length < left_len && length < right_len &&
           left[length] == right[length]) {
        length++;
    }
    return length;
}

static bool gslt_direct_reader_v1_token_rules_disjoint(
    const GSLTDirectTokenRuleV1 *left,
    const GSLTDirectTokenRuleV1 *right) {
    uint32_t common;
    if (left->literal_len == 0u) {
        if (right->literal_len == 0u)
            return gslt_direct_reader_v1_class_disjoint(
                left->first, right->first);
        return !gslt_direct_reader_v1_class_contains(
            left->first, right->literal[0]);
    }
    if (right->literal_len == 0u)
        return gslt_direct_reader_v1_token_rules_disjoint(right, left);
    common = gslt_direct_reader_v1_common_prefix_len(
        left->literal, left->literal_len,
        right->literal, right->literal_len);
    if (common < (left->literal_len < right->literal_len
                      ? left->literal_len
                      : right->literal_len)) {
        return true;
    }
    if (left->literal_len == right->literal_len) {
        if (!left->first && !right->first)
            return false;
        if (left->first && right->first)
            return gslt_direct_reader_v1_class_disjoint(
                left->first, right->first);
        if (!left->first)
            return gslt_direct_reader_v1_boundary_disjoint_class(
                &left->boundary, right->first);
        return gslt_direct_reader_v1_boundary_disjoint_class(
            &right->boundary, left->first);
    }
    {
        const GSLTDirectTokenRuleV1 *shorter =
            left->literal_len < right->literal_len ? left : right;
        const GSLTDirectTokenRuleV1 *longer =
            left->literal_len < right->literal_len ? right : left;
        uint32_t next = longer->literal[shorter->literal_len];
        if (shorter->first)
            return !gslt_direct_reader_v1_class_contains(
                shorter->first, next);
        return !gslt_direct_reader_v1_boundary_contains_codepoint(
            &shorter->boundary, next);
    }
}

static bool gslt_direct_reader_v1_token_prefix_disjoint(
    const GSLTDirectTokenRuleV1 *token,
    const GSLTDirectPrefixRuleV1 *prefix) {
    uint32_t common;
    if (token->literal_len == 0u)
        return !gslt_direct_reader_v1_class_contains(
            token->first, prefix->literal[0]);
    common = gslt_direct_reader_v1_common_prefix_len(
        token->literal, token->literal_len,
        prefix->literal, prefix->literal_len);
    if (common < (token->literal_len < prefix->literal_len
                      ? token->literal_len
                      : prefix->literal_len)) {
        return true;
    }
    if (token->literal_len < prefix->literal_len) {
        uint32_t next = prefix->literal[token->literal_len];
        if (token->first)
            return !gslt_direct_reader_v1_class_contains(
                token->first, next);
        return !gslt_direct_reader_v1_boundary_contains_codepoint(
            &token->boundary, next);
    }
    if (prefix->literal_len < token->literal_len) {
        uint32_t next = token->literal[prefix->literal_len];
        if (prefix->skip_before_payload)
            return false;
        return !gslt_direct_reader_v1_class_contains(
            prefix->payload_start, next);
    }
    if (prefix->skip_before_payload) {
        if (token->first)
            return false;
        return token->boundary.literal_len == 0u &&
               token->boundary.class_len == 0u;
    }
    if (token->first)
        return gslt_direct_reader_v1_class_disjoint(
            token->first, prefix->payload_start);
    return gslt_direct_reader_v1_boundary_disjoint_class(
        &token->boundary, prefix->payload_start);
}

static bool gslt_direct_reader_v1_map_valid(
    const GSLTDirectCodepointMapV1 *map, uint32_t map_len) {
    if (!map || map_len == 0u)
        return false;
    for (uint32_t index = 0u; index < map_len; index++) {
        if (!gslt_direct_reader_v1_scalar_valid(map[index].source) ||
            !gslt_direct_reader_v1_scalar_valid(map[index].target)) {
            return false;
        }
        for (uint32_t previous = 0u; previous < index; previous++)
            if (map[previous].source == map[index].source)
                return false;
    }
    return true;
}

static bool gslt_direct_reader_v1_sequence_prefix(
    const uint32_t *prefix, uint32_t prefix_len,
    const uint32_t *sequence, uint32_t sequence_len) {
    return prefix_len <= sequence_len &&
           memcmp(prefix, sequence,
                  (size_t)prefix_len * sizeof(*prefix)) == 0;
}

static bool gslt_direct_reader_v1_specialized_escape_distinct(
    const GSLTDirectReaderV1Plan *plan, const uint32_t *prefix,
    uint32_t prefix_len) {
    uint32_t ignored;
    if (!gslt_direct_reader_v1_sequence_prefix(
            plan->simple_prefix, plan->simple_prefix_len,
            prefix, prefix_len))
        return true;
    if (prefix_len == plan->simple_prefix_len)
        return false;
    return !gslt_direct_reader_v1_simple_target(
        plan, prefix[plan->simple_prefix_len], &ignored);
}

/* The list punctuation is four distinct scalars, none of them another
 * dispatch literal, and none of them inside a word or variable in a list,
 * where each of them ends one. */
static bool gslt_direct_reader_v1_list_plan_valid(
    const GSLTDirectReaderV1Plan *plan) {
    const uint32_t punctuation[3] = {
        plan->list_open, plan->list_close, plan->list_rest,
    };
    const uint32_t markers[6] = {
        plan->expression_open, plan->expression_close, plan->string_open,
        plan->string_close, plan->variable_marker, plan->comment_marker,
    };
    if (!gslt_direct_reader_v1_class_valid(plan->list_word_start) ||
        !gslt_direct_reader_v1_class_valid(plan->list_word_tail) ||
        !gslt_direct_reader_v1_class_valid(plan->list_variable_tail) ||
        !gslt_direct_reader_v1_boundary_valid(
            &plan->list_boundary, plan->list_word_tail) ||
        !gslt_direct_reader_v1_boundary_valid(
            &plan->list_boundary, plan->list_variable_tail) ||
        gslt_direct_reader_v1_class_contains(plan->word_start, plan->list_open) ||
        !gslt_direct_reader_v1_boundary_contains_codepoint(
            &plan->list_boundary, plan->list_open) ||
        !gslt_direct_reader_v1_boundary_contains_codepoint(
            &plan->list_boundary, plan->list_close))
        return false;
    for (size_t i = 0u; i < 3u; i++) {
        if (!gslt_direct_reader_v1_scalar_valid(punctuation[i]) ||
            gslt_direct_reader_v1_class_contains(plan->whitespace, punctuation[i]) ||
            gslt_direct_reader_v1_class_contains(plan->list_word_start, punctuation[i]))
            return false;
        for (size_t j = i + 1u; j < 3u; j++)
            if (punctuation[i] == punctuation[j])
                return false;
        for (size_t j = 0u; j < 6u; j++)
            if (punctuation[i] == markers[j])
                return false;
    }
    /* Words and variables end at a bracket; a word may hold the bar. */
    for (size_t i = 0u; i < 2u; i++)
        if (gslt_direct_reader_v1_class_contains(plan->list_word_tail, punctuation[i]) ||
            gslt_direct_reader_v1_class_contains(plan->list_variable_tail, punctuation[i]))
            return false;
    return !gslt_direct_reader_v1_class_contains(
               plan->list_word_start, plan->string_open) &&
           !gslt_direct_reader_v1_class_contains(
               plan->list_word_start, plan->variable_marker) &&
           !gslt_direct_reader_v1_class_contains(
               plan->list_word_start, plan->expression_open);
}

bool gslt_direct_reader_v1_plan_validate(
    const GSLTDirectReaderV1Plan *plan, char *error_buf,
    size_t error_buf_size) {
    const GSLTDirectScalarClassV1 *required_classes[6];
    bool has_unicode_accepting_state = false;
    if (error_buf && error_buf_size > 0u)
        error_buf[0] = '\0';
    if (!plan || !plan->presentation_name || plan->presentation_name[0] == '\0' ||
        !plan->fragment ||
        strcmp(plan->fragment, GSLT_DIRECT_READER_V1_FRAGMENT) != 0 ||
        !gslt_direct_reader_v1_sha256_valid(plan->syntax_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->class_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->projection_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->compiler_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->composition_digest) ||
        !plan->profile || plan->profile[0] == '\0' ||
        plan->depth_limit == 0u ||
        !gslt_direct_reader_v1_scalar_valid(plan->expression_open) ||
        !gslt_direct_reader_v1_scalar_valid(plan->expression_close) ||
        !gslt_direct_reader_v1_scalar_valid(plan->string_open) ||
        !gslt_direct_reader_v1_scalar_valid(plan->string_close) ||
        !gslt_direct_reader_v1_scalar_valid(plan->variable_marker) ||
        !gslt_direct_reader_v1_scalar_valid(plan->comment_marker)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size, "invalid direct-reader plan header");
        return false;
    }
    required_classes[0] = plan->whitespace;
    required_classes[1] = plan->comment_body;
    required_classes[2] = plan->word_start;
    required_classes[3] = plan->word_tail;
    required_classes[4] = plan->variable_tail;
    required_classes[5] = plan->string_plain;
    for (size_t index = 0u;
         index < sizeof(required_classes) / sizeof(required_classes[0]);
         index++) {
        if (!gslt_direct_reader_v1_class_valid(required_classes[index])) {
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "invalid source-derived scalar class");
            return false;
        }
    }
    if (!gslt_direct_reader_v1_boundary_valid(
            &plan->comment_boundary, plan->comment_body) ||
        !gslt_direct_reader_v1_boundary_valid(
            &plan->word_boundary, plan->word_tail) ||
        !gslt_direct_reader_v1_boundary_valid(
            &plan->variable_boundary, plan->variable_tail)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid source-derived token boundary");
        return false;
    }
    if (!gslt_direct_reader_v1_sequence_valid(
            plan->simple_prefix, plan->simple_prefix_len) ||
        !gslt_direct_reader_v1_map_valid(
            plan->simple_map, plan->simple_map_len) ||
        !gslt_direct_reader_v1_sequence_valid(
            plan->byte_prefix, plan->byte_prefix_len) ||
        !plan->byte_digit_classes || plan->byte_digit_class_len == 0u ||
        plan->byte_hex_min > plan->byte_hex_max ||
        plan->byte_digit_class_len < plan->byte_hex_min ||
        plan->byte_digit_class_len > plan->byte_hex_max ||
        plan->byte_radix < 2u || plan->byte_radix > 36u ||
        plan->byte_value_max > UINT32_C(0xff) ||
        !gslt_direct_reader_v1_sequence_valid(
            plan->unicode_prefix, plan->unicode_prefix_len) ||
        !gslt_direct_reader_v1_scalar_valid(plan->unicode_suffix) ||
        !plan->unicode_transitions || !plan->unicode_accepting ||
        plan->unicode_state_len == 0u ||
        plan->unicode_state_len > (uint32_t)INT16_MAX + 1u ||
        plan->unicode_hex_min > plan->unicode_hex_max ||
        plan->unicode_value_max > UINT32_C(0x10ffff) ||
        plan->unicode_radix < 2u || plan->unicode_radix > 36u) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid source-derived escape plan");
        return false;
    }
    for (uint32_t index = 0u;
         index < plan->byte_digit_class_len; index++) {
        if (!gslt_direct_reader_v1_class_valid(
                plan->byte_digit_classes[index])) {
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "invalid byte-escape digit class");
            return false;
        }
    }
    for (uint32_t state = 0u; state < plan->unicode_state_len; state++) {
        if (plan->unicode_accepting[state] > 1u) {
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "invalid Unicode residual acceptance marker");
            return false;
        }
        has_unicode_accepting_state =
            has_unicode_accepting_state ||
            plan->unicode_accepting[state] != 0u;
        for (uint32_t codepoint = 0u; codepoint < 256u; codepoint++) {
            int16_t target = plan->unicode_transitions[
                (size_t)state * 256u + codepoint];
            if (target < -1 ||
                (target >= 0 &&
                 ((uint32_t)target >= plan->unicode_state_len ||
                  gslt_direct_reader_v1_digit(
                      codepoint, plan->unicode_radix) < 0))) {
                gslt_direct_reader_v1_error(
                    error_buf, error_buf_size,
                    "invalid Unicode residual transition");
                return false;
            }
        }
    }
    if (!has_unicode_accepting_state ||
        (plan->unicode_hex_min > 0u && plan->unicode_accepting[0] != 0u)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid Unicode residual acceptance language");
        return false;
    }
    if (!gslt_direct_reader_v1_specialized_escape_distinct(
            plan, plan->byte_prefix, plan->byte_prefix_len) ||
        !gslt_direct_reader_v1_specialized_escape_distinct(
            plan, plan->unicode_prefix, plan->unicode_prefix_len) ||
        gslt_direct_reader_v1_sequence_prefix(
            plan->byte_prefix, plan->byte_prefix_len,
            plan->unicode_prefix, plan->unicode_prefix_len) ||
        gslt_direct_reader_v1_sequence_prefix(
            plan->unicode_prefix, plan->unicode_prefix_len,
            plan->byte_prefix, plan->byte_prefix_len)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "direct-reader escape dispatch is ambiguous");
        return false;
    }
    if (plan->expression_open == plan->expression_close ||
        plan->expression_open == plan->string_open ||
        plan->expression_open == plan->string_close ||
        plan->expression_open == plan->variable_marker ||
        plan->expression_open == plan->comment_marker ||
        plan->expression_close == plan->string_open ||
        plan->expression_close == plan->string_close ||
        plan->expression_close == plan->variable_marker ||
        plan->expression_close == plan->comment_marker ||
        plan->string_open == plan->variable_marker ||
        plan->string_open == plan->comment_marker ||
        plan->string_close == plan->variable_marker ||
        plan->string_close == plan->comment_marker ||
        plan->variable_marker == plan->comment_marker ||
        gslt_direct_reader_v1_class_contains(
            plan->word_start, plan->expression_open) ||
        gslt_direct_reader_v1_class_contains(
            plan->word_start, plan->expression_close) ||
        gslt_direct_reader_v1_class_contains(
            plan->word_start, plan->string_open) ||
        gslt_direct_reader_v1_class_contains(
            plan->word_start, plan->string_close) ||
        gslt_direct_reader_v1_class_contains(
            plan->word_start, plan->variable_marker) ||
        gslt_direct_reader_v1_class_contains(
            plan->word_start, plan->comment_marker) ||
        gslt_direct_reader_v1_class_contains(
            plan->whitespace, plan->expression_open) ||
        gslt_direct_reader_v1_class_contains(
            plan->whitespace, plan->expression_close) ||
        gslt_direct_reader_v1_class_contains(
            plan->whitespace, plan->string_open) ||
        gslt_direct_reader_v1_class_contains(
            plan->whitespace, plan->string_close) ||
        gslt_direct_reader_v1_class_contains(
            plan->whitespace, plan->variable_marker) ||
        gslt_direct_reader_v1_class_contains(
            plan->whitespace, plan->comment_marker) ||
        gslt_direct_reader_v1_class_contains(
            plan->string_plain, plan->string_close) ||
        gslt_direct_reader_v1_class_contains(
            plan->string_plain, plan->simple_prefix[0]) ||
        gslt_direct_reader_v1_class_contains(
            plan->string_plain, plan->byte_prefix[0]) ||
        gslt_direct_reader_v1_class_contains(
            plan->string_plain, plan->unicode_prefix[0])) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "direct-reader atom dispatch is ambiguous");
        return false;
    }
    if (plan->list_open != 0u &&
        !gslt_direct_reader_v1_list_plan_valid(plan)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid source-derived list plan");
        return false;
    }
    return true;
}

/* Build the ASCII node-kind dispatch table for one parse.  This turns the
 * per-node chain of codepoint comparisons + word-class membership into a
 * single indexed load on the common ASCII path, preserving the exact branch
 * order (string_open, variable_marker, expression_open, then word_start). */
static void gslt_direct_reader_v1_build_ascii_dispatch(
    const GSLTDirectReaderV1Plan *plan,
    const GSLTDirectScalarClassV1 *word_start, uint8_t table[256]) {
    unsigned i;
    for (i = 0u; i < 256u; i++) {
        uint8_t kind = (uint8_t)GSLT_DISP_NONE;
        if (i == plan->string_open)
            kind = (uint8_t)GSLT_DISP_STRING;
        else if (i == plan->variable_marker)
            kind = (uint8_t)GSLT_DISP_VAR;
        else if (i == plan->expression_open)
            kind = (uint8_t)GSLT_DISP_EXPR;
        else if (plan->list_open != 0u && i == plan->list_open)
            kind = (uint8_t)GSLT_DISP_LIST;
        else if (word_start &&
                 gslt_direct_reader_v1_class_contains(word_start, i))
            kind = (uint8_t)GSLT_DISP_WORD;
        table[i] = kind;
    }
}

int gslt_direct_reader_v1_parse_bytes_ids_impl(
    const GSLTDirectReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, const GSLTDirectAtomProjectionV1 *projection,
    AtomId **out_ids,
    GSLTDirectReaderV1Receipt *receipt, char *error_buf,
    size_t error_buf_size) {
    GSLTDirectStateV1 state;
    AtomId *ids = NULL;
    uint32_t len = 0u;
    uint32_t cap = 0u;
    int result = -1;

    if (error_buf && error_buf_size > 0u)
        error_buf[0] = '\0';
    if (out_ids)
        *out_ids = NULL;
    if (receipt)
        memset(receipt, 0, sizeof(*receipt));
    if (!plan || !projection || !projection->context ||
        !projection->begin_form || !projection->word_bytes ||
        !projection->variable_bytes || !projection->string_bytes ||
        !projection->expression ||
        (plan->list_open != 0u && !projection->list) ||
        !out_ids || input_len > UINT32_MAX ||
        (input_len > 0u && !input)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size, "invalid direct-reader invocation");
        return -1;
    }
    memset(&state, 0, sizeof(state));
    state.plan = plan;
    state.cursor.input = input;
    state.cursor.input_len = input_len;
    state.error_buf = error_buf;
    state.error_buf_size = error_buf_size;
    state.projection = projection;
    gslt_direct_reader_v1_build_ascii_dispatch(
        plan, plan->word_start, state.ascii_dispatch);
    gslt_direct_reader_v1_build_ascii_dispatch(
        plan, plan->list_word_start, state.list_ascii_dispatch);
    for (;;) {
        AtomId id;
        if (!gslt_direct_reader_v1_skip(&state))
            goto done;
        if (state.cursor.pos == input_len)
            break;
        if (!state.projection->begin_form(state.projection->context))
            goto done;
        id = gslt_direct_reader_v1_parse_atom(&state, plan->depth_limit, false);
        if (id == CETTA_ATOM_ID_NONE)
            goto done;
        if (len == cap) {
            uint32_t next = cap ? cap * 2u : 64u;
            if (next < cap || SIZE_MAX / (size_t)next < sizeof(*ids))
                goto done;
            AtomId *grown = cetta_realloc(ids, (size_t)next * sizeof(*ids));
            if (!grown) goto done;
            ids = grown;
            cap = next;
        }
        ids[len++] = id;
    }
    if (len > (uint32_t)INT_MAX)
        goto done;
    if (receipt) {
        receipt->source_pass_count = 1u;
        receipt->input_byte_len = (uint32_t)input_len;
        receipt->token_len = state.tokens;
        receipt->shift_len = state.cursor.shifts;
        receipt->reduce_len = state.reductions;
    }
    *out_ids = ids;
    ids = NULL;
    result = (int)len;

done:
    if (result < 0 && error_buf && error_buf_size > 0u &&
        error_buf[0] == '\0') {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "source is outside the compiled S-expression LanguageDef");
    }
    if (result < 0 && projection->retain_prefix &&
        projection->retain_prefix(projection->retain_context, ids, len))
        ids = NULL;
    if (result < 0)
        gslt_direct_reader_v1_error_position(error_buf, error_buf_size, &state.cursor);
    free(ids);
    return result;
}

int gslt_direct_reader_v1_parse_bytes_ids(
    const GSLTDirectReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, const GSLTDirectAtomProjectionV1 *projection,
    AtomId **out_ids,
    GSLTDirectReaderV1Receipt *receipt, char *error_buf,
    size_t error_buf_size) {
    return gslt_direct_reader_v1_parse_bytes_ids_impl(
        plan, input, input_len, projection, out_ids, receipt,
        error_buf, error_buf_size);
}

/* What the input ends inside of, when it ends before a form is complete. */
typedef enum {
    GSLT_DIRECT_PREFIX_OPEN_NONE = 0,
    GSLT_DIRECT_PREFIX_OPEN_EXPRESSION,
    GSLT_DIRECT_PREFIX_OPEN_LIST,
    GSLT_DIRECT_PREFIX_OPEN_PREFIX,
    GSLT_DIRECT_PREFIX_OPEN_STRING,
    GSLT_DIRECT_PREFIX_OPEN_META,
    GSLT_DIRECT_PREFIX_OPEN_BRACES,
} GSLTDirectPrefixOpenV1;

typedef struct {
    const GSLTDirectPrefixReaderV1Plan *plan;
    GSLTDirectCursorV1 cursor;
    const GSLTDirectPrefixProjectionV1 *projection;
    uint32_t tokens;
    uint32_t prefixes;
    uint32_t reductions;
    char *error_buf;
    size_t error_buf_size;
    /* A rejected source: the innermost form the input ends inside of, and
     * where it opened.  NONE when reading stopped elsewhere, at the cursor. */
    GSLTDirectPrefixOpenV1 open_kind;
    size_t open_pos;
} GSLTDirectPrefixStateV1;

static bool gslt_direct_prefix_skip(GSLTDirectPrefixStateV1 *state) {
    const GSLTDirectPrefixReaderV1Plan *plan = state->plan;
    for (;;) {
        uint32_t codepoint;
        size_t width;
        if (state->cursor.pos == state->cursor.input_len)
            return true;
        if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
            codepoint = state->cursor.input[state->cursor.pos];
            width = 1u;
        } else if (!gslt_direct_reader_v1_peek(
                       &state->cursor, &codepoint, &width)) {
            gslt_direct_reader_v1_error(
                state->error_buf, state->error_buf_size,
                "compiled prefix reader encountered malformed UTF-8");
            return false;
        }
        if (gslt_direct_reader_v1_class_contains(
                plan->whitespace, codepoint)) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            continue;
        }
        if (codepoint != plan->comment_marker)
            return true;
        gslt_direct_reader_v1_consume_width(&state->cursor, width);
        while (state->cursor.pos < state->cursor.input_len) {
            if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
                codepoint = state->cursor.input[state->cursor.pos];
                width = 1u;
            } else if (!gslt_direct_reader_v1_peek(
                           &state->cursor, &codepoint, &width)) {
                gslt_direct_reader_v1_error(
                    state->error_buf, state->error_buf_size,
                    "compiled prefix reader encountered malformed UTF-8");
                return false;
            }
            if (!gslt_direct_reader_v1_class_contains(
                    plan->comment_body, codepoint))
                break;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
        }
        if (!gslt_direct_reader_v1_boundary(
                &plan->comment_boundary, &state->cursor)) {
            gslt_direct_reader_v1_error(
                state->error_buf, state->error_buf_size,
                "compiled prefix reader comment boundary rejected the source");
            return false;
        }
    }
}

static bool gslt_direct_prefix_escape_target(
    const GSLTDirectPrefixReaderV1Plan *plan, uint32_t source,
    uint32_t *target_out) {
    for (uint32_t index = 0u; index < plan->string_escape_map_len; index++) {
        if (plan->string_escape_map[index].source == source) {
            if (target_out)
                *target_out = plan->string_escape_map[index].target;
            return true;
        }
    }
    if (plan->string_escape_identity_fallback) {
        if (target_out)
            *target_out = source;
        return true;
    }
    return false;
}

static AtomId gslt_direct_prefix_parse_string(
    GSLTDirectPrefixStateV1 *state) {
    GSLTDirectBytesV1 decoded = {0};
    AtomId result = CETTA_ATOM_ID_NONE;
    uint32_t codepoint;
    size_t width;
    if (state->cursor.pos >= state->cursor.input_len)
        goto done;
    if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
        codepoint = state->cursor.input[state->cursor.pos];
        width = 1u;
    } else if (!gslt_direct_reader_v1_peek(
                   &state->cursor, &codepoint, &width)) {
        goto done;
    }
    if (codepoint != state->plan->string_open)
        goto done;
    gslt_direct_reader_v1_consume_width(&state->cursor, width);
    for (;;) {
        size_t start = state->cursor.pos;
        if (state->cursor.pos >= state->cursor.input_len)
            goto done;
        if (state->cursor.input[state->cursor.pos] < UINT8_C(0x80)) {
            codepoint = state->cursor.input[state->cursor.pos];
            width = 1u;
        } else if (!gslt_direct_reader_v1_peek(
                       &state->cursor, &codepoint, &width)) {
            goto done;
        }
        if (codepoint == state->plan->string_close) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            result = state->projection->string_bytes(
                state->projection->context, decoded.data, decoded.len);
            if (result == CETTA_ATOM_ID_NONE && decoded.len > 0u &&
                memchr(decoded.data, '\0', decoded.len)) {
                gslt_direct_reader_v1_error(
                    state->error_buf, state->error_buf_size,
                    "language projection rejects an embedded NUL");
            }
            goto done;
        }
        if (gslt_direct_reader_v1_class_contains(
                state->plan->string_plain, codepoint)) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!gslt_direct_reader_v1_bytes_append(
                    &decoded, state->cursor.input + start, width))
                goto done;
            continue;
        }
        {
            GSLTDirectCursorV1 probe = state->cursor;
            uint32_t source;
            uint32_t target;
            if (!gslt_direct_reader_v1_match_literal(
                    &probe, state->plan->string_escape_prefix,
                    state->plan->string_escape_prefix_len) ||
                !gslt_direct_reader_v1_next(&probe, &source, NULL) ||
                !gslt_direct_reader_v1_class_contains(
                    state->plan->string_escape_source, source) ||
                !gslt_direct_prefix_escape_target(
                    state->plan, source, &target) ||
                !gslt_direct_reader_v1_bytes_append_codepoint(
                    &decoded, target)) {
                goto done;
            }
            state->cursor = probe;
        }
    }
done:
    free(decoded.data);
    return result;
}

static void gslt_direct_prefix_position(const uint8_t *input, size_t pos,
                                        size_t *line_out, size_t *column_out);

/* Whether the source from `start` to `end` is exactly the binding mark. */
static bool gslt_direct_prefix_is_mark(const GSLTDirectPrefixStateV1 *state,
                                       size_t start, size_t end) {
    GSLTDirectCursorV1 probe = state->cursor;
    probe.pos = start;
    return gslt_direct_reader_v1_match_literal(
               &probe, state->plan->binding_mark,
               state->plan->binding_mark_len) &&
           probe.pos == end;
}

/* In a list after layout the binding mark is no word: a touching bracket
 * holds it (T[k := v]), and the one-space slip T [k := v] is refused. */
static void gslt_direct_prefix_reserved_mark(GSLTDirectPrefixStateV1 *state,
                                             size_t pos) {
    size_t line;
    size_t column;
    gslt_direct_prefix_position(state->cursor.input, pos, &line, &column);
    gslt_direct_reader_v1_error(
        state->error_buf, state->error_buf_size,
        "source is outside the compiled prefix S-expression LanguageDef: "
        "the binding mark is reserved in a list after layout at line %zu, "
        "column %zu", line, column);
}

/* At a meta-argument: a bracket or a brace touching the term just read.
 * The open scalar, or 0. */
static uint32_t gslt_direct_prefix_at_meta(
    const GSLTDirectPrefixStateV1 *state) {
    uint32_t codepoint;
    size_t width;
    if (!state->plan->binding_mark ||
        state->cursor.pos >= state->cursor.input_len ||
        !gslt_direct_reader_v1_peek(&state->cursor, &codepoint, &width))
        return 0u;
    if (codepoint == state->plan->meta_open ||
        (state->plan->braces_open != 0u &&
         codepoint == state->plan->braces_open))
        return codepoint;
    return 0u;
}

/* `allow_mark`: the token is read directly in a touching bracket, where
 * the binding mark is a word. */
static AtomId gslt_direct_prefix_parse_token(
    GSLTDirectPrefixStateV1 *state, bool in_list, bool allow_mark,
    bool *meta_free_out) {
    *meta_free_out = false;
    const GSLTDirectTokenRuleV1 *rules =
        in_list ? state->plan->list_token_rules : state->plan->token_rules;
    uint32_t rule_len = in_list ? state->plan->list_token_rule_len
                                : state->plan->token_rule_len;
    for (uint32_t rule_index = 0u; rule_index < rule_len; rule_index++) {
        const GSLTDirectTokenRuleV1 *rule = &rules[rule_index];
        GSLTDirectCursorV1 probe = state->cursor;
        size_t start = probe.pos;
        size_t payload_start;
        AtomId result;
        uint32_t codepoint;
        size_t width;
        if (rule->literal_len > 0u &&
            !gslt_direct_reader_v1_match_literal(
                &probe, rule->literal, rule->literal_len))
            continue;
        payload_start = probe.pos;
        if (rule->first) {
            if (!gslt_direct_reader_v1_peek(
                    &probe, &codepoint, &width) ||
                !gslt_direct_reader_v1_class_contains(
                    rule->first, codepoint))
                continue;
            gslt_direct_reader_v1_consume_width(&probe, width);
            while (probe.pos < probe.input_len) {
                if (!gslt_direct_reader_v1_peek(
                        &probe, &codepoint, &width))
                    return CETTA_ATOM_ID_NONE;
                if (!gslt_direct_reader_v1_class_contains(
                        rule->tail, codepoint))
                    break;
                gslt_direct_reader_v1_consume_width(&probe, width);
            }
        }
        if (!gslt_direct_reader_v1_boundary(&rule->boundary, &probe))
            continue;
        if (in_list && !allow_mark && state->plan->binding_mark &&
            rule->projection == GSLT_DIRECT_TOKEN_PROJECTION_WORD &&
            gslt_direct_prefix_is_mark(state, start, probe.pos)) {
            gslt_direct_prefix_reserved_mark(state, start);
            return CETTA_ATOM_ID_NONE;
        }
        if (rule->projection == GSLT_DIRECT_TOKEN_PROJECTION_WORD) {
            result = state->projection->word_bytes(
                state->projection->context,
                probe.input + (rule->strip_literal ? payload_start : start),
                probe.pos - (rule->strip_literal ? payload_start : start));
        } else if (rule->projection ==
                   GSLT_DIRECT_TOKEN_PROJECTION_VARIABLE) {
            result = state->projection->variable_bytes(
                state->projection->context,
                probe.input + (rule->strip_literal ? payload_start : start),
                probe.pos - (rule->strip_literal ? payload_start : start));
        } else {
            result = state->projection->anonymous_variable(
                state->projection->context);
        }
        if (result == CETTA_ATOM_ID_NONE)
            return CETTA_ATOM_ID_NONE;
        state->cursor = probe;
        *meta_free_out = rule->meta_free;
        return result;
    }
    return CETTA_ATOM_ID_NONE;
}

static const GSLTDirectPrefixRuleV1 *gslt_direct_prefix_take_prefix(
    GSLTDirectPrefixStateV1 *state, bool in_list) {
    const GSLTDirectPrefixRuleV1 *rules =
        in_list ? state->plan->list_prefix_rules : state->plan->prefix_rules;
    for (uint32_t rule_index = 0u;
         rule_index < state->plan->prefix_rule_len; rule_index++) {
        const GSLTDirectPrefixRuleV1 *rule = &rules[rule_index];
        GSLTDirectCursorV1 probe = state->cursor;
        uint32_t codepoint;
        size_t width;
        if (!gslt_direct_reader_v1_match_literal(
                &probe, rule->literal, rule->literal_len))
            continue;
        if (rule->payload_start &&
            (!gslt_direct_reader_v1_peek(
                 &probe, &codepoint, &width) ||
             !gslt_direct_reader_v1_class_contains(
                 rule->payload_start, codepoint))) {
            continue;
        }
        state->cursor = probe;
        if (rule->skip_before_payload && !gslt_direct_prefix_skip(state))
            return NULL;
        return rule;
    }
    return NULL;
}

/* At the bar alone: the bar followed by where it ends. */
static bool gslt_direct_prefix_at_list_bar(GSLTDirectPrefixStateV1 *state) {
    GSLTDirectCursorV1 probe = state->cursor;
    uint32_t codepoint;
    size_t width;
    if (probe.pos >= probe.input_len ||
        !gslt_direct_reader_v1_peek(&probe, &codepoint, &width) ||
        codepoint != state->plan->list_rest)
        return false;
    gslt_direct_reader_v1_consume_width(&probe, width);
    return gslt_direct_reader_v1_boundary(&state->plan->list_bar_boundary,
                                          &probe);
}

typedef struct {
    const GSLTDirectPrefixRuleV1 *prefix;
    AtomId *children;
    uint32_t len;
    uint32_t cap;
    /* The source offset of the frame's opening punctuation or prefix. */
    size_t open_pos;
    /* A list frame, [x y ...] or [x y ... | rest]: its elements are its
     * children, and once the bar is read its next atom is the rest. */
    bool list;
    bool rest_pending;
    /* A prefix frame read inside a list: its payload uses the list rules. */
    bool in_list;
    /* A meta-argument frame, T[...] or T{...}: a list or braces frame whose
     * node wraps the term `code` it touches, (meta T node). */
    bool meta;
    AtomId code;
    /* A braces frame, {x y ...}: its elements are its children, read as an
     * expression's. */
    bool braces;
} GSLTDirectPrefixFrameV1;

/* The input ended inside a form that opened at `pos`. */
static void gslt_direct_prefix_note_open(GSLTDirectPrefixStateV1 *state,
                                         GSLTDirectPrefixOpenV1 kind, size_t pos) {
    if (state->cursor.pos < state->cursor.input_len ||
        state->open_kind != GSLT_DIRECT_PREFIX_OPEN_NONE)
        return;
    state->open_kind = kind;
    state->open_pos = pos;
}

/* A frame is precisely one pending expression, list or prefix projection.
 * Each push consumes source bytes; the source size bounds the stack
 * independently of C call-stack size. Explicit caller depth budgets remain
 * enforced.  An atom directly inside a list, or the payload of a prefix form
 * read there, is read with the list token and prefix rules. */
static AtomId gslt_direct_prefix_parse_atom(
    GSLTDirectPrefixStateV1 *state, uint32_t depth, bool in_list_at_root) {
    GSLTDirectPrefixFrameV1 *frames = NULL;
    uint32_t frame_len = 0u;
    uint32_t frame_cap = 0u;
    AtomId result = CETTA_ATOM_ID_NONE;
    uint32_t codepoint;
    size_t width;
    for (;;) {
        const GSLTDirectPrefixRuleV1 *prefix = NULL;
        bool expression = false;
        bool list = false;
        bool braces = false;
        size_t atom_start = state->cursor.pos;
        bool in_list = frame_len == 0u
            ? in_list_at_root
            : frames[frame_len - 1u].list ||
              (frames[frame_len - 1u].prefix &&
               frames[frame_len - 1u].in_list);
        /* Directly in a touching bracket the binding mark is a word. */
        bool allow_mark = frame_len > 0u && frames[frame_len - 1u].list &&
                          frames[frame_len - 1u].meta;
        /* The term read is the query marker written alone, which takes no
         * meta-argument. */
        bool term_meta_free = false;
        result = CETTA_ATOM_ID_NONE;
        if (frame_len >= depth) {
            gslt_direct_reader_v1_error(
                state->error_buf, state->error_buf_size,
                "compiled prefix reader exceeded its nesting budget");
            goto done;
        }
        if (state->cursor.pos >= state->cursor.input_len ||
            !gslt_direct_reader_v1_peek(
                &state->cursor, &codepoint, &width))
            goto done;
        if (codepoint == state->plan->string_open) {
            result = gslt_direct_prefix_parse_string(state);
            if (result == CETTA_ATOM_ID_NONE)
                gslt_direct_prefix_note_open(
                    state, GSLT_DIRECT_PREFIX_OPEN_STRING, atom_start);
        } else if (codepoint == state->plan->expression_open) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!gslt_direct_prefix_skip(state) ||
                state->cursor.pos >= state->cursor.input_len ||
                !gslt_direct_reader_v1_peek(
                    &state->cursor, &codepoint, &width)) {
                gslt_direct_prefix_note_open(
                    state, GSLT_DIRECT_PREFIX_OPEN_EXPRESSION, atom_start);
                goto done;
            }
            if (codepoint == state->plan->expression_close) {
                gslt_direct_reader_v1_consume_width(&state->cursor, width);
                result = state->projection->expression(
                    state->projection->context, NULL, 0u);
            } else {
                expression = true;
            }
        } else if (state->plan->braces_open != 0u &&
                   codepoint == state->plan->braces_open) {
            if (!state->projection->braces)
                goto done;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!gslt_direct_prefix_skip(state) ||
                state->cursor.pos >= state->cursor.input_len ||
                !gslt_direct_reader_v1_peek(
                    &state->cursor, &codepoint, &width)) {
                gslt_direct_prefix_note_open(
                    state, GSLT_DIRECT_PREFIX_OPEN_BRACES, atom_start);
                goto done;
            }
            if (codepoint == state->plan->braces_close) {
                gslt_direct_reader_v1_consume_width(&state->cursor, width);
                result = state->projection->braces(
                    state->projection->context, NULL, 0u);
            } else {
                braces = true;
            }
        } else if (state->plan->list_token_rules &&
                   codepoint == state->plan->list_open) {
            if (!state->projection->list)
                goto done;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!gslt_direct_prefix_skip(state) ||
                state->cursor.pos >= state->cursor.input_len ||
                !gslt_direct_reader_v1_peek(
                    &state->cursor, &codepoint, &width)) {
                gslt_direct_prefix_note_open(
                    state, GSLT_DIRECT_PREFIX_OPEN_LIST, atom_start);
                goto done;
            }
            if (codepoint == state->plan->list_close) {
                gslt_direct_reader_v1_consume_width(&state->cursor, width);
                result = state->projection->list(
                    state->projection->context, NULL, 0u,
                    CETTA_ATOM_ID_NONE);
            } else if (gslt_direct_prefix_at_list_bar(state)) {
                /* A rest follows at least one element. */
                goto done;
            } else {
                list = true;
            }
        } else {
            size_t before = state->cursor.pos;
            prefix = gslt_direct_prefix_take_prefix(state, in_list);
            if (!prefix) {
                if (state->cursor.pos != before ||
                    (state->error_buf && state->error_buf_size > 0u &&
                     state->error_buf[0] != '\0'))
                    goto done;
                result = gslt_direct_prefix_parse_token(state, in_list,
                                                        allow_mark,
                                                        &term_meta_free);
            }
        }
        if (prefix || expression || list || braces) {
            if (frame_len == frame_cap) {
                uint32_t next = frame_cap ? frame_cap * 2u : 64u;
                if (next < frame_cap || SIZE_MAX / (size_t)next < sizeof(*frames))
                    goto done;
                { GSLTDirectPrefixFrameV1 *grown = cetta_realloc(frames, (size_t)next * sizeof(*frames)); if (!grown) goto done; frames = grown; }
                frame_cap = next;
            }
            frames[frame_len++] = (GSLTDirectPrefixFrameV1){
                .prefix = prefix, .list = list, .in_list = in_list,
                .braces = braces, .open_pos = atom_start};
            continue;
        }
        for (;;) {
            GSLTDirectPrefixFrameV1 *frame;
            if (result == CETTA_ATOM_ID_NONE)
                goto done;
            state->tokens++;
            state->reductions++;
            frame = frame_len > 0u ? &frames[frame_len - 1u] : NULL;
            uint32_t meta_open = (frame && frame->prefix) || term_meta_free
                ? 0u : gslt_direct_prefix_at_meta(state);
            /* Only the term just read can be the marker; a form closed
             * below is not. */
            term_meta_free = false;
            if (meta_open != 0u) {
                /* A bracket or brace touching the term opens a
                 * meta-argument.  A prefix form's payload takes none: the
                 * prefix binds tighter, and the meta-argument follows the
                 * prefix form. */
                bool meta_braces = meta_open != state->plan->meta_open;
                uint32_t meta_close = meta_braces ? state->plan->braces_close
                                                  : state->plan->meta_close;
                size_t open_pos = state->cursor.pos;
                AtomId term = result;
                result = CETTA_ATOM_ID_NONE;
                if (!gslt_direct_reader_v1_peek(
                        &state->cursor, &codepoint, &width))
                    goto done;
                gslt_direct_reader_v1_consume_width(&state->cursor, width);
                if (!gslt_direct_prefix_skip(state) ||
                    state->cursor.pos >= state->cursor.input_len ||
                    !gslt_direct_reader_v1_peek(
                        &state->cursor, &codepoint, &width)) {
                    gslt_direct_prefix_note_open(
                        state, GSLT_DIRECT_PREFIX_OPEN_META, open_pos);
                    goto done;
                }
                if (codepoint == meta_close) {
                    /* T[] and T{} */
                    gslt_direct_reader_v1_consume_width(&state->cursor, width);
                    AtomId empty = meta_braces
                        ? state->projection->braces(
                              state->projection->context, NULL, 0u)
                        : state->projection->list(
                              state->projection->context, NULL, 0u,
                              CETTA_ATOM_ID_NONE);
                    /* The node is reduced, then the wrapper. */
                    state->tokens++;
                    state->reductions++;
                    result = empty == CETTA_ATOM_ID_NONE
                        ? CETTA_ATOM_ID_NONE
                        : state->projection->meta(
                              state->projection->context, term, empty);
                    if (result == CETTA_ATOM_ID_NONE) {
                        gslt_direct_reader_v1_error(
                            state->error_buf, state->error_buf_size,
                            "language projection rejected a meta-argument");
                        goto done;
                    }
                    continue;
                }
                if (frame_len >= depth) {
                    gslt_direct_reader_v1_error(
                        state->error_buf, state->error_buf_size,
                        "compiled prefix reader exceeded its nesting budget");
                    goto done;
                }
                if (frame_len == frame_cap) {
                    uint32_t next = frame_cap ? frame_cap * 2u : 64u;
                    if (next < frame_cap ||
                        SIZE_MAX / (size_t)next < sizeof(*frames))
                        goto done;
                    GSLTDirectPrefixFrameV1 *grown = cetta_realloc(
                        frames, (size_t)next * sizeof(*frames));
                    if (!grown)
                        goto done;
                    frames = grown;
                    frame_cap = next;
                }
                frames[frame_len++] = (GSLTDirectPrefixFrameV1){
                    .meta = true, .code = term, .list = !meta_braces,
                    .braces = meta_braces, .open_pos = open_pos};
                break;
            }
            if (!frame)
                goto done;
            if (frame->prefix) {
                result = state->projection->prefix(
                    state->projection->context, frame->prefix->role, result);
                if (result == CETTA_ATOM_ID_NONE) {
                    gslt_direct_reader_v1_error(
                        state->error_buf, state->error_buf_size,
                        "language projection rejected a prefix payload");
                    goto done;
                }
                state->prefixes++;
                frame_len--;
                continue;
            }
            if (frame->rest_pending) {
                /* The rest closes the list pattern. */
                AtomId rest = result;
                result = CETTA_ATOM_ID_NONE;
                if (!gslt_direct_prefix_skip(state) ||
                    state->cursor.pos >= state->cursor.input_len ||
                    !gslt_direct_reader_v1_peek(
                        &state->cursor, &codepoint, &width) ||
                    codepoint != state->plan->list_close)
                    goto done;
                gslt_direct_reader_v1_consume_width(&state->cursor, width);
                result = state->projection->list(
                    state->projection->context, frame->children, frame->len,
                    rest);
                free(frame->children);
                frame_len--;
                continue;
            }
            if (frame->len == frame->cap) {
                uint32_t next = frame->cap ? frame->cap * 2u : 16u;
                if (next < frame->cap ||
                    SIZE_MAX / (size_t)next < sizeof(*frame->children)) {
                    result = CETTA_ATOM_ID_NONE;
                    goto done;
                }
                AtomId *grown = cetta_realloc(
                    frame->children, (size_t)next * sizeof(*frame->children));
                if (!grown) {
                    result = CETTA_ATOM_ID_NONE;
                    goto done;
                }
                frame->children = grown;
                frame->cap = next;
            }
            frame->children[frame->len++] = result;
            result = CETTA_ATOM_ID_NONE;
            if (!gslt_direct_prefix_skip(state) ||
                state->cursor.pos >= state->cursor.input_len ||
                !gslt_direct_reader_v1_peek(
                    &state->cursor, &codepoint, &width))
                goto done;
            if (frame->list) {
                uint32_t close = frame->meta ? state->plan->meta_close
                                             : state->plan->list_close;
                if (codepoint == close) {
                    gslt_direct_reader_v1_consume_width(&state->cursor, width);
                    result = state->projection->list(
                        state->projection->context, frame->children,
                        frame->len, CETTA_ATOM_ID_NONE);
                    if (frame->meta && result != CETTA_ATOM_ID_NONE) {
                        state->tokens++;
                        state->reductions++;
                        result = state->projection->meta(
                            state->projection->context, frame->code, result);
                        if (result == CETTA_ATOM_ID_NONE)
                            gslt_direct_reader_v1_error(
                                state->error_buf, state->error_buf_size,
                                "language projection rejected a "
                                "meta-argument");
                    }
                    free(frame->children);
                    frame_len--;
                    continue;
                }
                /* A touching bracket holds no rest. */
                if (!frame->meta && gslt_direct_prefix_at_list_bar(state)) {
                    gslt_direct_reader_v1_consume_width(&state->cursor, width);
                    if (!gslt_direct_prefix_skip(state))
                        goto done;
                    frame->rest_pending = true;
                }
                break;
            }
            if (codepoint != (frame->braces ? state->plan->braces_close
                                            : state->plan->expression_close))
                break;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            result = frame->braces
                ? state->projection->braces(
                      state->projection->context, frame->children, frame->len)
                : state->projection->expression(
                      state->projection->context, frame->children, frame->len);
            if (frame->meta && result != CETTA_ATOM_ID_NONE) {
                state->tokens++;
                state->reductions++;
                result = state->projection->meta(
                    state->projection->context, frame->code, result);
            }
            if (result == CETTA_ATOM_ID_NONE && frame->braces)
                gslt_direct_reader_v1_error(
                    state->error_buf, state->error_buf_size,
                    frame->meta ? "language projection rejected a meta-argument"
                                : "language projection rejected a braces node");
            free(frame->children);
            frame_len--;
        }
    }
done:
    if (result == CETTA_ATOM_ID_NONE && frame_len > 0u) {
        const GSLTDirectPrefixFrameV1 *open = &frames[frame_len - 1u];
        gslt_direct_prefix_note_open(
            state,
            open->prefix ? GSLT_DIRECT_PREFIX_OPEN_PREFIX
            : open->meta ? GSLT_DIRECT_PREFIX_OPEN_META
            : open->list ? GSLT_DIRECT_PREFIX_OPEN_LIST
            : open->braces ? GSLT_DIRECT_PREFIX_OPEN_BRACES
                           : GSLT_DIRECT_PREFIX_OPEN_EXPRESSION,
            open->open_pos);
    }
    for (uint32_t index = 0u; index < frame_len; index++)
        free(frames[index].children);
    free(frames);
    return result;
}

/* The line and column of a source offset, both from 1; a column counts
 * scalars, not bytes. */
static void gslt_direct_prefix_position(const uint8_t *input, size_t pos,
                                        size_t *line_out, size_t *column_out) {
    size_t line = 1u;
    size_t column = 1u;
    for (size_t index = 0u; index < pos; index++) {
        if (input[index] == (uint8_t)'\n') {
            line++;
            column = 1u;
        } else if ((input[index] & UINT8_C(0xC0)) != UINT8_C(0x80)) {
            column++;
        }
    }
    *line_out = line;
    *column_out = column;
}

/* A rejected source names what it ends inside of, or what no rule reads,
 * and where. */
static void gslt_direct_prefix_rejection(const GSLTDirectPrefixStateV1 *state) {
    static const char outside[] =
        "source is outside the compiled prefix S-expression LanguageDef";
    const GSLTDirectCursorV1 *cursor = &state->cursor;
    size_t line;
    size_t column;
    if (state->open_kind != GSLT_DIRECT_PREFIX_OPEN_NONE) {
        static const char *const what[] = {
            [GSLT_DIRECT_PREFIX_OPEN_EXPRESSION] =
                "the input ends inside the expression opened",
            [GSLT_DIRECT_PREFIX_OPEN_LIST] =
                "the input ends inside the list opened",
            [GSLT_DIRECT_PREFIX_OPEN_PREFIX] =
                "the input ends before the payload of the prefix",
            [GSLT_DIRECT_PREFIX_OPEN_STRING] =
                "the input ends inside the string opened",
            [GSLT_DIRECT_PREFIX_OPEN_META] =
                "the input ends inside the meta-argument opened",
            [GSLT_DIRECT_PREFIX_OPEN_BRACES] =
                "the input ends inside the braces opened",
        };
        gslt_direct_prefix_position(cursor->input, state->open_pos, &line, &column);
        gslt_direct_reader_v1_error(
            state->error_buf, state->error_buf_size,
            "%s: %s at line %zu, column %zu", outside,
            what[state->open_kind], line, column);
        return;
    }
    if (cursor->pos >= cursor->input_len) {
        gslt_direct_reader_v1_error(state->error_buf, state->error_buf_size,
                                    "%s: the input ends inside a form", outside);
        return;
    }
    gslt_direct_prefix_position(cursor->input, cursor->pos, &line, &column);
    uint8_t byte = cursor->input[cursor->pos];
    if (byte >= UINT8_C(0x21) && byte < UINT8_C(0x7F)) {
        gslt_direct_reader_v1_error(
            state->error_buf, state->error_buf_size,
            "%s: no rule reads '%c' at line %zu, column %zu", outside,
            (char)byte, line, column);
    } else {
        gslt_direct_reader_v1_error(
            state->error_buf, state->error_buf_size,
            "%s: no rule reads the text at line %zu, column %zu", outside,
            line, column);
    }
}

static bool gslt_direct_prefix_rule_set_valid(
    const GSLTDirectPrefixReaderV1Plan *plan,
    const GSLTDirectPrefixRuleV1 *rules, char *error_buf,
    size_t error_buf_size) {
    for (uint32_t index = 0u; index < plan->prefix_rule_len; index++) {
        const GSLTDirectPrefixRuleV1 *rule = &rules[index];
        if (!gslt_direct_reader_v1_sequence_valid(
                rule->literal, rule->literal_len) ||
            rule->role <= GSLT_DIRECT_PREFIX_ROLE_INVALID ||
            rule->role > GSLT_DIRECT_PREFIX_ROLE_RESOLVE_NAME ||
            (rule->payload_start &&
             !gslt_direct_reader_v1_class_valid(rule->payload_start)) ||
            ((rule->payload_start != NULL) ==
             rule->skip_before_payload) ||
            rule->literal[0] == plan->expression_open ||
            rule->literal[0] == plan->expression_close ||
            rule->literal[0] == plan->string_open ||
            rule->literal[0] == plan->string_close ||
            rule->literal[0] == plan->comment_marker) {
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "invalid source-derived prefix rule");
            return false;
        }
        for (uint32_t previous = 0u; previous < index; previous++) {
            if (rules[previous].literal[0] ==
                rule->literal[0]) {
                gslt_direct_reader_v1_error(
                    error_buf, error_buf_size,
                    "prefix dispatch has overlapping leading scalars");
                return false;
            }
        }
    }
    return true;
}

static bool gslt_direct_prefix_token_rule_set_valid(
    const GSLTDirectPrefixReaderV1Plan *plan,
    const GSLTDirectTokenRuleV1 *rules, uint32_t rule_len,
    const GSLTDirectPrefixRuleV1 *prefix_rules, char *error_buf,
    size_t error_buf_size) {
    for (uint32_t index = 0u; index < rule_len; index++) {
        const GSLTDirectTokenRuleV1 *rule = &rules[index];
        bool has_literal = rule->literal_len > 0u;
        bool has_classes = rule->first && rule->tail;
        if ((has_literal && !gslt_direct_reader_v1_sequence_valid(
                                rule->literal, rule->literal_len)) ||
            (!has_literal && !has_classes) ||
            ((rule->first == NULL) != (rule->tail == NULL)) ||
            (has_classes &&
             (!gslt_direct_reader_v1_class_valid(rule->first) ||
              !gslt_direct_reader_v1_class_valid(rule->tail))) ||
            !gslt_direct_reader_v1_boundary_valid(
                &rule->boundary, rule->tail) ||
            rule->projection <= GSLT_DIRECT_TOKEN_PROJECTION_INVALID ||
            rule->projection >
                GSLT_DIRECT_TOKEN_PROJECTION_ANONYMOUS_VARIABLE ||
            (rule->projection ==
                 GSLT_DIRECT_TOKEN_PROJECTION_ANONYMOUS_VARIABLE &&
             (!has_literal || has_classes || rule->strip_literal)) ||
            (rule->strip_literal && !has_literal) ||
            /* The query marker is one literal word, in a language whose
             * terms take meta-arguments. */
            (rule->meta_free &&
             (!has_literal || has_classes || rule->strip_literal ||
              rule->projection != GSLT_DIRECT_TOKEN_PROJECTION_WORD ||
              !plan->binding_mark))) {
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "invalid source-derived token rule");
            return false;
        }
        if (!has_literal) {
            if (gslt_direct_reader_v1_class_contains(
                    rule->first, plan->expression_open) ||
                gslt_direct_reader_v1_class_contains(
                    rule->first, plan->expression_close) ||
                gslt_direct_reader_v1_class_contains(
                    rule->first, plan->string_open) ||
                gslt_direct_reader_v1_class_contains(
                    rule->first, plan->string_close) ||
                gslt_direct_reader_v1_class_contains(
                    rule->first, plan->comment_marker)) {
                gslt_direct_reader_v1_error(
                    error_buf, error_buf_size,
                    "generic token dispatch overlaps a structural scalar");
                return false;
            }
            for (uint32_t prefix = 0u;
                 prefix < plan->prefix_rule_len; prefix++) {
                if (gslt_direct_reader_v1_class_contains(
                        rule->first,
                        prefix_rules[prefix].literal[0])) {
                    gslt_direct_reader_v1_error(
                        error_buf, error_buf_size,
                        "generic token dispatch overlaps a prefix scalar");
                    return false;
                }
            }
        }
        for (uint32_t previous = 0u; previous < index; previous++) {
            if (!gslt_direct_reader_v1_token_rules_disjoint(
                    &rules[previous], rule)) {
                gslt_direct_reader_v1_error(
                    error_buf, error_buf_size,
                    "token alternatives have overlapping dispatch");
                return false;
            }
        }
        for (uint32_t prefix = 0u;
             prefix < plan->prefix_rule_len; prefix++) {
            if (!gslt_direct_reader_v1_token_prefix_disjoint(
                    rule, &prefix_rules[prefix])) {
                gslt_direct_reader_v1_error(
                    error_buf, error_buf_size,
                    "token dispatch overlaps a prefix alternative");
                return false;
            }
        }
    }
    return true;
}

/* Inside a list the tokens mirror the atom's tokens, followed by the word
 * led by the bar; the list punctuation is distinct and structural nowhere
 * else, and no token holds a bracket. */
static bool gslt_direct_prefix_list_plan_valid(
    const GSLTDirectPrefixReaderV1Plan *plan) {
    const uint32_t punctuation[3] = {
        plan->list_open, plan->list_close, plan->list_rest,
    };
    const uint32_t markers[5] = {
        plan->expression_open, plan->expression_close, plan->string_open,
        plan->string_close, plan->comment_marker,
    };
    const GSLTDirectTokenRuleV1 *bar_word;
    if (plan->list_token_rule_len != plan->token_rule_len + 1u)
        return false;
    bar_word = &plan->list_token_rules[plan->token_rule_len];
    if (bar_word->literal_len != 1u ||
        bar_word->literal[0] != plan->list_rest || !bar_word->first ||
        bar_word->first != bar_word->tail || bar_word->strip_literal ||
        bar_word->projection != GSLT_DIRECT_TOKEN_PROJECTION_WORD ||
        !gslt_direct_reader_v1_boundary_disjoint_class(
            &plan->list_bar_boundary, bar_word->first) ||
        !gslt_direct_reader_v1_boundary_contains_codepoint(
            &plan->list_bar_boundary, plan->list_open) ||
        !gslt_direct_reader_v1_boundary_contains_codepoint(
            &plan->list_bar_boundary, plan->list_close))
        return false;
    for (size_t i = 0u; i < 3u; i++) {
        if (!gslt_direct_reader_v1_scalar_valid(punctuation[i]) ||
            gslt_direct_reader_v1_class_contains(plan->whitespace,
                                                 punctuation[i]))
            return false;
        for (size_t j = i + 1u; j < 3u; j++)
            if (punctuation[i] == punctuation[j])
                return false;
        for (size_t j = 0u; j < 5u; j++)
            if (punctuation[i] == markers[j])
                return false;
        for (uint32_t k = 0u; k < plan->prefix_rule_len; k++)
            if (plan->prefix_rules[k].literal[0] == punctuation[i])
                return false;
    }
    for (uint32_t k = 0u; k < plan->list_token_rule_len; k++) {
        const GSLTDirectTokenRuleV1 *rule = &plan->list_token_rules[k];
        for (size_t i = 0u; i < 2u; i++)
            if ((rule->first &&
                 gslt_direct_reader_v1_class_contains(rule->first,
                                                      punctuation[i])) ||
                (rule->tail &&
                 gslt_direct_reader_v1_class_contains(rule->tail,
                                                      punctuation[i])) ||
                (rule->literal_len > 0u && rule->literal[0] == punctuation[i]))
                return false;
        if (k < plan->token_rule_len && rule->literal_len == 0u &&
            gslt_direct_reader_v1_class_contains(rule->first, plan->list_rest))
            return false;
    }
    for (uint32_t k = 0u; k < plan->prefix_rule_len; k++) {
        const GSLTDirectPrefixRuleV1 *rule = &plan->prefix_rules[k];
        const GSLTDirectPrefixRuleV1 *inner = &plan->list_prefix_rules[k];
        if (rule->role != inner->role ||
            rule->skip_before_payload != inner->skip_before_payload ||
            rule->literal_len != inner->literal_len ||
            memcmp(rule->literal, inner->literal,
                   (size_t)rule->literal_len * sizeof(*rule->literal)) != 0 ||
            (inner->payload_start &&
             gslt_direct_reader_v1_class_contains(inner->payload_start,
                                                  plan->list_close)))
            return false;
    }
    for (uint32_t k = 0u; k < plan->token_rule_len; k++) {
        const GSLTDirectTokenRuleV1 *rule = &plan->token_rules[k];
        const GSLTDirectTokenRuleV1 *inner = &plan->list_token_rules[k];
        if ((rule->literal_len > 0u
                 ? rule->literal[0] == plan->list_open
                 : gslt_direct_reader_v1_class_contains(rule->first,
                                                        plan->list_open)) ||
            rule->projection != inner->projection ||
            rule->strip_literal != inner->strip_literal ||
            rule->meta_free != inner->meta_free ||
            rule->literal_len != inner->literal_len ||
            (rule->first == NULL) != (inner->first == NULL) ||
            (rule->literal_len > 0u &&
             memcmp(rule->literal, inner->literal,
                    (size_t)rule->literal_len * sizeof(*rule->literal)) != 0))
            return false;
    }
    return true;
}

/* The braces are two distinct scalars, structural nowhere else; every
 * token ends at either and none starts with one, inside a list too. */
static bool gslt_direct_prefix_braces_plan_valid(
    const GSLTDirectPrefixReaderV1Plan *plan) {
    const uint32_t braces[2] = {plan->braces_open, plan->braces_close};
    const uint32_t markers[9] = {
        plan->expression_open, plan->expression_close, plan->string_open,
        plan->string_close, plan->comment_marker, plan->list_open,
        plan->list_close, plan->list_rest, plan->meta_open,
    };
    if (braces[0] == braces[1])
        return false;
    for (size_t i = 0u; i < 2u; i++) {
        if (!gslt_direct_reader_v1_scalar_valid(braces[i]) ||
            gslt_direct_reader_v1_class_contains(plan->whitespace,
                                                 braces[i]) ||
            braces[i] == plan->meta_close)
            return false;
        for (size_t j = 0u; j < 9u; j++)
            if (markers[j] != 0u && braces[i] == markers[j])
                return false;
        for (uint32_t k = 0u; k < plan->prefix_rule_len; k++)
            if (plan->prefix_rules[k].literal[0] == braces[i])
                return false;
    }
    for (int table = 0; table < 2; table++) {
        const GSLTDirectTokenRuleV1 *rules =
            table == 0 ? plan->token_rules : plan->list_token_rules;
        const GSLTDirectPrefixRuleV1 *prefixes =
            table == 0 ? plan->prefix_rules : plan->list_prefix_rules;
        uint32_t rule_len =
            table == 0 ? plan->token_rule_len : plan->list_token_rule_len;
        for (uint32_t k = 0u; rules && k < rule_len; k++) {
            const GSLTDirectTokenRuleV1 *rule = &rules[k];
            /* A word that is a prefix's literal alone is that prefix form
             * before an open brace, its payload. */
            bool payload_before_open = false;
            for (uint32_t p = 0u; prefixes && p < plan->prefix_rule_len;
                 p++) {
                const GSLTDirectPrefixRuleV1 *prefix = &prefixes[p];
                if (rule->literal_len > 0u &&
                    prefix->literal_len == rule->literal_len &&
                    memcmp(prefix->literal, rule->literal,
                           (size_t)rule->literal_len *
                               sizeof(*rule->literal)) == 0 &&
                    prefix->payload_start &&
                    gslt_direct_reader_v1_class_contains(
                        prefix->payload_start, braces[0]))
                    payload_before_open = true;
            }
            for (size_t i = 0u; i < 2u; i++) {
                if ((rule->first &&
                     gslt_direct_reader_v1_class_contains(rule->first,
                                                          braces[i])) ||
                    (rule->tail &&
                     gslt_direct_reader_v1_class_contains(rule->tail,
                                                          braces[i])) ||
                    (rule->literal_len > 0u &&
                     rule->literal[0] == braces[i]) ||
                    (!(i == 0u && payload_before_open) &&
                     !gslt_direct_reader_v1_boundary_contains_codepoint(
                         &rule->boundary, braces[i])))
                    return false;
            }
        }
    }
    return true;
}

bool gslt_direct_prefix_reader_v1_plan_validate(
    const GSLTDirectPrefixReaderV1Plan *plan, char *error_buf,
    size_t error_buf_size) {
    const GSLTDirectScalarClassV1 *required_classes[4];
    if (error_buf && error_buf_size > 0u)
        error_buf[0] = '\0';
    if (!plan || !plan->presentation_name ||
        plan->presentation_name[0] == '\0' || !plan->fragment ||
        strcmp(plan->fragment, GSLT_DIRECT_PREFIX_READER_V1_FRAGMENT) != 0 ||
        !gslt_direct_reader_v1_sha256_valid(plan->syntax_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->class_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->projection_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->compiler_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->composition_digest) ||
        !plan->profile || plan->profile[0] == '\0' ||
        plan->depth_limit == 0u || !plan->prefix_rules ||
        plan->prefix_rule_len == 0u || !plan->token_rules ||
        plan->token_rule_len == 0u ||
        !gslt_direct_reader_v1_scalar_valid(plan->comment_marker) ||
        !gslt_direct_reader_v1_scalar_valid(plan->expression_open) ||
        !gslt_direct_reader_v1_scalar_valid(plan->expression_close) ||
        !gslt_direct_reader_v1_scalar_valid(plan->string_open) ||
        !gslt_direct_reader_v1_scalar_valid(plan->string_close)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid direct prefix-reader plan header");
        return false;
    }
    required_classes[0] = plan->whitespace;
    required_classes[1] = plan->comment_body;
    required_classes[2] = plan->string_plain;
    required_classes[3] = plan->string_escape_source;
    for (size_t index = 0u;
         index < sizeof(required_classes) / sizeof(required_classes[0]);
         index++) {
        if (!gslt_direct_reader_v1_class_valid(required_classes[index])) {
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "invalid prefix-reader scalar class");
            return false;
        }
    }
    if (!gslt_direct_reader_v1_boundary_valid(
            &plan->comment_boundary, plan->comment_body) ||
        !gslt_direct_reader_v1_sequence_valid(
            plan->string_escape_prefix,
            plan->string_escape_prefix_len) ||
        !gslt_direct_reader_v1_map_valid(
            plan->string_escape_map, plan->string_escape_map_len) ||
        gslt_direct_reader_v1_class_contains(
            plan->string_plain, plan->string_close) ||
        gslt_direct_reader_v1_class_contains(
            plan->string_plain, plan->string_escape_prefix[0]) ||
        plan->expression_open == plan->expression_close ||
        plan->expression_open == plan->string_open ||
        plan->expression_open == plan->string_close ||
        plan->expression_open == plan->comment_marker ||
        plan->expression_close == plan->string_open ||
        plan->expression_close == plan->string_close ||
        plan->expression_close == plan->comment_marker ||
        plan->string_open == plan->comment_marker ||
        plan->string_close == plan->comment_marker) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid prefix-reader delimiter or escape partition");
        return false;
    }
    if (!gslt_direct_prefix_rule_set_valid(
            plan, plan->prefix_rules, error_buf, error_buf_size) ||
        !gslt_direct_prefix_token_rule_set_valid(
            plan, plan->token_rules, plan->token_rule_len, plan->prefix_rules,
            error_buf, error_buf_size))
        return false;
    if (plan->binding_mark &&
        (!plan->list_token_rules ||
         !gslt_direct_reader_v1_scalar_valid(plan->meta_open) ||
         !gslt_direct_reader_v1_scalar_valid(plan->meta_close) ||
         plan->meta_open == plan->meta_close ||
         !gslt_direct_reader_v1_sequence_valid(
             plan->binding_mark, plan->binding_mark_len) ||
         !gslt_direct_reader_v1_boundary_valid(
             &plan->binding_mark_boundary, NULL) ||
         plan->meta_open == plan->expression_open ||
         plan->meta_open == plan->expression_close ||
         plan->meta_open == plan->string_open ||
         plan->meta_open == plan->comment_marker ||
         plan->meta_close == plan->expression_open ||
         plan->meta_close == plan->expression_close ||
         plan->meta_close == plan->string_open ||
         plan->meta_close == plan->comment_marker)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid prefix-reader meta-argument brackets or binding mark");
        return false;
    }
    if (plan->braces_open != 0u &&
        !gslt_direct_prefix_braces_plan_valid(plan)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid prefix-reader braces punctuation");
        return false;
    }
    if (plan->list_token_rules &&
        (!plan->list_prefix_rules ||
         !gslt_direct_prefix_rule_set_valid(
             plan, plan->list_prefix_rules, error_buf, error_buf_size) ||
         !gslt_direct_prefix_token_rule_set_valid(
             plan, plan->list_token_rules, plan->list_token_rule_len,
             plan->list_prefix_rules, error_buf, error_buf_size) ||
         !gslt_direct_prefix_list_plan_valid(plan))) {
        if (error_buf && error_buf_size > 0u && error_buf[0] == '\0')
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "invalid prefix-reader list punctuation or list tokens");
        return false;
    }
    return true;
}

int gslt_direct_prefix_reader_v1_parse_bytes_ids(
    const GSLTDirectPrefixReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, const GSLTDirectPrefixProjectionV1 *projection,
    AtomId **out_ids, GSLTDirectPrefixReaderV1Receipt *receipt,
    char *error_buf, size_t error_buf_size) {
    GSLTDirectPrefixStateV1 state;
    AtomId *ids = NULL;
    uint32_t len = 0u;
    uint32_t cap = 0u;
    int result = -1;
    if (error_buf && error_buf_size > 0u)
        error_buf[0] = '\0';
    if (out_ids)
        *out_ids = NULL;
    if (receipt)
        memset(receipt, 0, sizeof(*receipt));
    if (!plan || !projection || !projection->context ||
        !projection->begin_form || !projection->word_bytes ||
        !projection->variable_bytes || !projection->anonymous_variable ||
        !projection->string_bytes ||
        !projection->expression || !projection->prefix || !out_ids ||
        (plan->list_token_rules && !projection->list) ||
        (plan->binding_mark && !projection->meta) ||
        (plan->braces_open != 0u && !projection->braces) ||
        input_len > UINT32_MAX || (input_len > 0u && !input)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid direct prefix-reader invocation");
        return -1;
    }
    memset(&state, 0, sizeof(state));
    state.plan = plan;
    state.cursor.input = input;
    state.cursor.input_len = input_len;
    state.projection = projection;
    state.error_buf = error_buf;
    state.error_buf_size = error_buf_size;
    for (;;) {
        AtomId id;
        if (!gslt_direct_prefix_skip(&state))
            goto done;
        if (state.cursor.pos == input_len)
            break;
        if (!state.projection->begin_form(state.projection->context))
            goto done;
        id = gslt_direct_prefix_parse_atom(&state, plan->depth_limit, false);
        if (id == CETTA_ATOM_ID_NONE)
            goto done;
        if (len == cap) {
            uint32_t next = cap ? cap * 2u : 64u;
            if (next < cap || SIZE_MAX / (size_t)next < sizeof(*ids))
                goto done;
            AtomId *grown = cetta_realloc(ids, (size_t)next * sizeof(*ids));
            if (!grown) goto done;
            ids = grown;
            cap = next;
        }
        ids[len++] = id;
    }
    if (len > (uint32_t)INT_MAX)
        goto done;
    if (receipt) {
        receipt->source_pass_count = 1u;
        receipt->input_byte_len = (uint32_t)input_len;
        receipt->token_len = state.tokens;
        receipt->prefix_len = state.prefixes;
        receipt->shift_len = state.cursor.shifts;
        receipt->reduce_len = state.reductions;
    }
    *out_ids = ids;
    ids = NULL;
    result = (int)len;
done:
    if (result < 0 && error_buf && error_buf_size > 0u &&
        error_buf[0] == '\0')
        gslt_direct_prefix_rejection(&state);
    if (result < 0)
        gslt_direct_reader_v1_error_position(error_buf, error_buf_size, &state.cursor);
    free(ids);
    return result;
}

typedef struct {
    const GSLTDirectPeTTaReaderV1Plan *plan;
    GSLTDirectCursorV1 cursor;
    const GSLTDirectPeTTaProjectionV1 *projection;
    uint32_t tokens;
    uint32_t reductions;
    char *error_buf;
    size_t error_buf_size;
} GSLTDirectPeTTaStateV1;

static bool gslt_direct_petta_peek(
    const GSLTDirectCursorV1 *cursor, uint32_t *codepoint,
    size_t *width, char *error_buf, size_t error_buf_size) {
    if (cursor->pos == cursor->input_len)
        return false;
    if (gslt_direct_reader_v1_peek(cursor, codepoint, width))
        return true;
    gslt_direct_reader_v1_error(
        error_buf, error_buf_size,
        "compiled PeTTa reader encountered malformed UTF-8");
    return false;
}

static bool gslt_direct_petta_skip_document(
    const GSLTDirectPeTTaReaderV1Plan *plan,
    GSLTDirectCursorV1 *cursor, char *error_buf,
    size_t error_buf_size) {
    for (;;) {
        uint32_t codepoint;
        size_t width;
        if (cursor->pos == cursor->input_len)
            return true;
        if (!gslt_direct_petta_peek(
                cursor, &codepoint, &width, error_buf, error_buf_size))
            return false;
        if (gslt_direct_reader_v1_class_contains(
                plan->splitter_blank, codepoint)) {
            gslt_direct_reader_v1_consume_width(cursor, width);
            continue;
        }
        if (codepoint != plan->comment_marker)
            return true;
        gslt_direct_reader_v1_consume_width(cursor, width);
        while (cursor->pos < cursor->input_len) {
            if (!gslt_direct_petta_peek(
                    cursor, &codepoint, &width,
                    error_buf, error_buf_size))
                return false;
            if (!gslt_direct_reader_v1_class_contains(
                    plan->splitter_comment_body, codepoint))
                break;
            gslt_direct_reader_v1_consume_width(cursor, width);
        }
        if (cursor->pos < cursor->input_len) {
            if (!gslt_direct_petta_peek(
                    cursor, &codepoint, &width,
                    error_buf, error_buf_size) ||
                codepoint != plan->comment_line_end) {
                gslt_direct_reader_v1_error(
                    error_buf, error_buf_size,
                    "compiled PeTTa document comment has no valid boundary");
                return false;
            }
            gslt_direct_reader_v1_consume_width(cursor, width);
        }
    }
}

/* The balanced form at CURSOR, every scalar checked.  A form with no
 * comment inside it is the document's own bytes, DATA and LEN, and FORM
 * stays empty; a comment, through its LF, is left out of the text the form
 * reader sees, so a form with comments is copied into FORM, a run at a time
 * between them. */
static bool gslt_direct_petta_extract_form(
    const GSLTDirectPeTTaReaderV1Plan *plan,
    GSLTDirectCursorV1 *cursor, GSLTDirectBytesV1 *form,
    const uint8_t **data, size_t *len,
    char *error_buf, size_t error_buf_size) {
    size_t depth = 0u;
    uint32_t codepoint;
    size_t width;
    size_t start = cursor->pos;
    size_t run = start;
    bool commented = false;
    bool token_boundary = true;

    if (!gslt_direct_petta_peek(
            cursor, &codepoint, &width, error_buf, error_buf_size) ||
        codepoint != plan->expression_open) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "compiled PeTTa document expected an opening expression");
        return false;
    }
    gslt_direct_reader_v1_consume_width(cursor, width);
    depth = 1u;
    while (cursor->pos < cursor->input_len) {
        if (!gslt_direct_petta_peek(
                cursor, &codepoint, &width, error_buf, error_buf_size))
            return false;
        if (plan->raw_source_regions && token_boundary) {
            CettaRawSourceRegion region;
            CettaRawSourceStatus status = cetta_raw_source_scan(
                cursor->input, cursor->input_len, cursor->pos, &region);
            if (status != CETTA_RAW_NOT_PRESENT) {
                if (status != CETTA_RAW_COMPLETE) {
                    gslt_direct_reader_v1_error(error_buf, error_buf_size,
                        "%s at byte %zu", status == CETTA_RAW_INCOMPLETE
                            ? "incomplete raw source region" : "invalid UTF-8 in raw source region",
                        region.error_offset);
                    return false;
                }
                while (cursor->pos < region.end) {
                    if (!gslt_direct_petta_peek(cursor, &codepoint, &width, error_buf, error_buf_size))
                        return false;
                    gslt_direct_reader_v1_consume_width(cursor, width);
                }
                token_boundary = true;
                continue;
            }
        }
        if (codepoint == plan->string_quote) {
            gslt_direct_reader_v1_consume_width(cursor, width);
            for (;;) {
                if (cursor->pos == cursor->input_len ||
                    !gslt_direct_petta_peek(
                        cursor, &codepoint, &width,
                        error_buf, error_buf_size)) {
                    gslt_direct_reader_v1_error(
                        error_buf, error_buf_size,
                        "compiled PeTTa splitter found an unclosed quote");
                    return false;
                }
                if (codepoint == plan->string_quote) {
                    gslt_direct_reader_v1_consume_width(cursor, width);
                    break;
                }
                if (codepoint == plan->splitter_string_escape) {
                    /* The escape and the scalar after it stay inside the
                     * string; the form reader decodes the pair. */
                    gslt_direct_reader_v1_consume_width(cursor, width);
                    if (cursor->pos == cursor->input_len ||
                        !gslt_direct_petta_peek(
                            cursor, &codepoint, &width,
                            error_buf, error_buf_size)) {
                        gslt_direct_reader_v1_error(
                            error_buf, error_buf_size,
                            "compiled PeTTa splitter found an unclosed quote");
                        return false;
                    }
                    gslt_direct_reader_v1_consume_width(cursor, width);
                    continue;
                }
                if (!gslt_direct_reader_v1_class_contains(
                        plan->splitter_string_plain, codepoint))
                    return false;
                gslt_direct_reader_v1_consume_width(cursor, width);
            }
            token_boundary = true;
            continue;
        }
        if (codepoint == plan->comment_marker) {
            if (!gslt_direct_reader_v1_bytes_append(
                    form, cursor->input + run, cursor->pos - run))
                return false;
            commented = true;
            gslt_direct_reader_v1_consume_width(cursor, width);
            while (cursor->pos < cursor->input_len) {
                if (!gslt_direct_petta_peek(
                        cursor, &codepoint, &width,
                        error_buf, error_buf_size))
                    return false;
                if (!gslt_direct_reader_v1_class_contains(
                        plan->splitter_comment_body, codepoint))
                    break;
                gslt_direct_reader_v1_consume_width(cursor, width);
            }
            if (cursor->pos == cursor->input_len ||
                !gslt_direct_petta_peek(
                    cursor, &codepoint, &width,
                    error_buf, error_buf_size) ||
                codepoint != plan->comment_line_end) {
                gslt_direct_reader_v1_error(
                    error_buf, error_buf_size,
                    "compiled PeTTa splitter requires LF after an in-form comment");
                return false;
            }
            gslt_direct_reader_v1_consume_width(cursor, width);
            run = cursor->pos;
            token_boundary = true;
            continue;
        }
        if (codepoint == plan->expression_open) {
            if (depth == SIZE_MAX ||
                (plan->depth_limit != GSLT_DIRECT_PETTA_DEPTH_UNBOUNDED_V1 &&
                 depth == plan->depth_limit)) {
                gslt_direct_reader_v1_error(
                    error_buf, error_buf_size,
                    "compiled PeTTa document exceeded its nesting limit");
                return false;
            }
            gslt_direct_reader_v1_consume_width(cursor, width);
            depth++;
            token_boundary = true;
            continue;
        }
        if (codepoint == plan->expression_close) {
            gslt_direct_reader_v1_consume_width(cursor, width);
            depth--;
            token_boundary = true;
            if (depth > 0u)
                continue;
            if (!commented) {
                *data = cursor->input + start;
                *len = cursor->pos - start;
                return true;
            }
            if (!gslt_direct_reader_v1_bytes_append(
                    form, cursor->input + run, cursor->pos - run))
                return false;
            *data = form->data;
            *len = form->len;
            return true;
        }
        if (!gslt_direct_reader_v1_class_contains(
                plan->splitter_ordinary, codepoint)) {
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "compiled PeTTa splitter rejected a balanced-form scalar");
            return false;
        }
        token_boundary = gslt_direct_reader_v1_class_contains(plan->splitter_blank, codepoint) ||
            (plan->list_open && codepoint == plan->list_open) ||
            (plan->list_close && codepoint == plan->list_close);
        gslt_direct_reader_v1_consume_width(cursor, width);
    }
    gslt_direct_reader_v1_error(
        error_buf, error_buf_size,
        "compiled PeTTa document has an unclosed expression");
    return false;
}

static bool gslt_direct_petta_skip_form(
    GSLTDirectPeTTaStateV1 *state) {
    while (state->cursor.pos < state->cursor.input_len) {
        uint32_t codepoint;
        size_t width;
        if (!gslt_direct_petta_peek(
                &state->cursor, &codepoint, &width,
                state->error_buf, state->error_buf_size))
            return false;
        if (!gslt_direct_reader_v1_class_contains(
                state->plan->form_blank, codepoint))
            break;
        gslt_direct_reader_v1_consume_width(&state->cursor, width);
    }
    return true;
}

static bool gslt_direct_petta_token_boundary(
    GSLTDirectPeTTaStateV1 *state, bool in_list) {
    uint32_t codepoint;
    size_t width;
    if (state->cursor.pos == state->cursor.input_len)
        return true;
    if (!gslt_direct_petta_peek(
            &state->cursor, &codepoint, &width,
            state->error_buf, state->error_buf_size))
        return false;
    (void)width;
    return gslt_direct_reader_v1_class_contains(
        in_list ? state->plan->list_token_boundary
                : state->plan->token_boundary, codepoint);
}

static bool gslt_direct_petta_escape_target(
    const GSLTDirectPeTTaReaderV1Plan *plan, uint32_t source,
    uint32_t *target) {
    for (uint32_t index = 0u; index < plan->string_escape_map_len;
         index++) {
        if (plan->string_escape_map[index].source == source) {
            *target = plan->string_escape_map[index].target;
            return true;
        }
    }
    if (plan->string_escape_identity_fallback) {
        *target = source;
        return true;
    }
    return false;
}

static AtomId gslt_direct_petta_parse_atom(
    GSLTDirectPeTTaStateV1 *state, uint32_t depth, bool in_list);

static AtomId gslt_direct_petta_parse_string(
    GSLTDirectPeTTaStateV1 *state) {
    GSLTDirectCursorV1 start = state->cursor;
    GSLTDirectBytesV1 decoded = {0};
    AtomId result = CETTA_ATOM_ID_NONE;
    uint32_t codepoint;
    size_t width;

    if (!gslt_direct_petta_peek(
            &state->cursor, &codepoint, &width,
            state->error_buf, state->error_buf_size) ||
        codepoint != state->plan->string_quote)
        goto failed;
    gslt_direct_reader_v1_consume_width(&state->cursor, width);
    size_t body_start = state->cursor.pos;
    while (state->cursor.pos < state->cursor.input_len) {
        size_t scalar_start = state->cursor.pos;
        if (!gslt_direct_petta_peek(
                &state->cursor, &codepoint, &width,
                state->error_buf, state->error_buf_size))
            goto failed;
        if (codepoint == state->plan->string_quote) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (state->plan->string_body_metta) {
                /* Recognition obeys the authored grammar above. Decode the
                 * retained body only after its closing quote is established. */
                size_t at = body_start;
                while (at < scalar_start) {
                    uint8_t unit[4];
                    size_t written;
                    size_t consumed = cetta_string_literal_decode_unit(
                        state->cursor.input + at, scalar_start - at, unit, &written);
                    if (!gslt_direct_reader_v1_bytes_append(&decoded, unit, written))
                        goto failed;
                    at += consumed;
                }
            }
            result = state->projection->string_bytes(
                state->projection->context, decoded.data, decoded.len);
            if (result == CETTA_ATOM_ID_NONE) {
                gslt_direct_reader_v1_error(
                    state->error_buf, state->error_buf_size,
                    "PeTTa string projection failed");
            }
            free(decoded.data);
            return result;
        }
        if (gslt_direct_reader_v1_class_contains(
                state->plan->string_plain, codepoint)) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!state->plan->string_body_metta && !gslt_direct_reader_v1_bytes_append(
                    &decoded, state->cursor.input + scalar_start, width))
                goto failed;
            continue;
        }
        if (codepoint == state->plan->escape_marker) {
            uint32_t target;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!gslt_direct_petta_peek(
                    &state->cursor, &codepoint, &width,
                    state->error_buf, state->error_buf_size) ||
                (!state->plan->string_body_metta &&
                 (!gslt_direct_petta_escape_target(state->plan, codepoint, &target) ||
                  !gslt_direct_reader_v1_bytes_append_codepoint(&decoded, target))))
                goto failed;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            continue;
        }
        goto failed;
    }

failed:
    state->cursor = start;
    free(decoded.data);
    return CETTA_ATOM_ID_NONE;
}

static AtomId gslt_direct_petta_parse_quoted_token(
    GSLTDirectPeTTaStateV1 *state) {
    GSLTDirectCursorV1 start = state->cursor;
    GSLTDirectBytesV1 body = {0};
    bool final_escape_quote = false;
    size_t final_quote_width = 0u;
    AtomId result = CETTA_ATOM_ID_NONE;
    uint32_t codepoint;
    size_t width;

    if (!gslt_direct_petta_peek(
            &state->cursor, &codepoint, &width,
            state->error_buf, state->error_buf_size) ||
        codepoint != state->plan->string_quote)
        goto failed;
    gslt_direct_reader_v1_consume_width(&state->cursor, width);
    while (state->cursor.pos < state->cursor.input_len) {
        size_t scalar_start = state->cursor.pos;
        if (gslt_direct_petta_token_boundary(state, false))
            break;
        if (!gslt_direct_petta_peek(
                &state->cursor, &codepoint, &width,
                state->error_buf, state->error_buf_size))
            goto failed;
        if (gslt_direct_reader_v1_class_contains(
                state->plan->quoted_token_plain, codepoint)) {
            final_escape_quote = false;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!gslt_direct_reader_v1_bytes_append(
                    &body, state->cursor.input + scalar_start, width))
                goto failed;
            continue;
        }
        if (codepoint == state->plan->escape_marker) {
            size_t escape_start = state->cursor.pos;
            size_t quote_width;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!gslt_direct_petta_peek(
                    &state->cursor, &codepoint, &quote_width,
                    state->error_buf, state->error_buf_size) ||
                !gslt_direct_reader_v1_class_contains(
                    state->plan->token, codepoint))
                goto failed;
            gslt_direct_reader_v1_consume_width(
                &state->cursor, quote_width);
            if (!gslt_direct_reader_v1_bytes_append(
                    &body, state->cursor.input + escape_start,
                    state->cursor.pos - escape_start))
                goto failed;
            final_escape_quote =
                codepoint == state->plan->string_quote;
            final_quote_width = final_escape_quote ? quote_width : 0u;
            continue;
        }
        goto failed;
    }
    if (!final_escape_quote || !gslt_direct_petta_token_boundary(state, false) ||
        body.len == 0u)
        goto failed;
    /* The closing quote is stripped; its preceding backslash remains data. */
    if (final_quote_width > body.len)
        goto failed;
    body.len -= final_quote_width;
    result = state->projection->string_bytes(
        state->projection->context, body.data, body.len);
    if (result == CETTA_ATOM_ID_NONE && body.len > 0u &&
        memchr(body.data, '\0', body.len)) {
        gslt_direct_reader_v1_error(
            state->error_buf, state->error_buf_size,
            "PeTTa quoted token contains an embedded NUL that CeTTa cannot represent");
    }
    free(body.data);
    return result;

failed:
    state->cursor = start;
    free(body.data);
    return CETTA_ATOM_ID_NONE;
}

/* A token; inside a list it uses the list classes and boundary. */
static AtomId gslt_direct_petta_parse_token(
    GSLTDirectPeTTaStateV1 *state, bool in_list) {
    GSLTDirectCursorV1 start = state->cursor;
    size_t token_start = state->cursor.pos;
    const GSLTDirectScalarClassV1 *first_class =
        in_list ? state->plan->list_token_first : state->plan->token_first;
    const GSLTDirectScalarClassV1 *tail_class =
        in_list ? state->plan->list_token : state->plan->token;
    uint32_t codepoint;
    size_t width;

    /* Inside a list a token may start with the bar when more follows; the
     * bar alone is the rest marker. */
    bool barred;
    size_t tail_start;
    if (!gslt_direct_petta_peek(
            &state->cursor, &codepoint, &width,
            state->error_buf, state->error_buf_size))
        return CETTA_ATOM_ID_NONE;
    barred = in_list && codepoint == state->plan->list_rest;
    if (!barred && !gslt_direct_reader_v1_class_contains(first_class, codepoint))
        return CETTA_ATOM_ID_NONE;
    gslt_direct_reader_v1_consume_width(&state->cursor, width);
    tail_start = state->cursor.pos;
    while (state->cursor.pos < state->cursor.input_len) {
        if (!gslt_direct_petta_peek(
                &state->cursor, &codepoint, &width,
                state->error_buf, state->error_buf_size))
            goto failed;
        if (!gslt_direct_reader_v1_class_contains(tail_class, codepoint))
            break;
        gslt_direct_reader_v1_consume_width(&state->cursor, width);
    }
    if ((barred && state->cursor.pos == tail_start) ||
        !gslt_direct_petta_token_boundary(state, in_list))
        goto failed;
    return state->projection->token_bytes(
        state->projection->context,
        state->cursor.input + token_start,
        state->cursor.pos - token_start);

failed:
    state->cursor = start;
    return CETTA_ATOM_ID_NONE;
}

static AtomId gslt_direct_petta_parse_variable_or_dollar(
    GSLTDirectPeTTaStateV1 *state, bool in_list) {
    const GSLTDirectScalarClassV1 *tail_class =
        in_list ? state->plan->list_token : state->plan->token;
    GSLTDirectCursorV1 start = state->cursor;
    uint32_t codepoint;
    size_t width;
    size_t name_start;

    if (!gslt_direct_petta_peek(
            &state->cursor, &codepoint, &width,
            state->error_buf, state->error_buf_size) ||
        codepoint != state->plan->variable_marker)
        return CETTA_ATOM_ID_NONE;
    gslt_direct_reader_v1_consume_width(&state->cursor, width);
    name_start = state->cursor.pos;
    while (state->cursor.pos < state->cursor.input_len) {
        if (!gslt_direct_petta_peek(
                &state->cursor, &codepoint, &width,
                state->error_buf, state->error_buf_size))
            goto failed;
        if (!gslt_direct_reader_v1_class_contains(tail_class, codepoint))
            break;
        gslt_direct_reader_v1_consume_width(&state->cursor, width);
    }
    if (!gslt_direct_petta_token_boundary(state, in_list))
        goto failed;
    if (state->cursor.pos == name_start)
        return state->projection->dollar_symbol(
            state->projection->context);
    return state->projection->variable_bytes(
        state->projection->context,
        state->cursor.input + name_start,
        state->cursor.pos - name_start,
        state->cursor.pos - name_start == 1u &&
            state->cursor.input[name_start] == (uint8_t)'_');

failed:
    state->cursor = start;
    return CETTA_ATOM_ID_NONE;
}


/* At the bar alone: the bar followed by the end of a list token. */
static bool gslt_direct_petta_at_list_bar(GSLTDirectPeTTaStateV1 *state) {
    GSLTDirectCursorV1 start = state->cursor;
    uint32_t codepoint;
    size_t width;
    bool bar = false;
    if (gslt_direct_petta_peek(&state->cursor, &codepoint, &width,
                               state->error_buf, state->error_buf_size) &&
        codepoint == state->plan->list_rest) {
        gslt_direct_reader_v1_consume_width(&state->cursor, width);
        bar = gslt_direct_petta_token_boundary(state, true);
    }
    state->cursor = start;
    return bar;
}

typedef struct {
    AtomId *children;
    uint32_t len, cap, depth;
    AtomId rest;
    bool list, rest_pending, have_rest;
} GSLTDirectPeTTaReadFrameV1;

static uint32_t gslt_direct_petta_child_depth(uint32_t depth) {
    if (depth == GSLT_DIRECT_PETTA_DEPTH_UNBOUNDED_V1)
        return depth;
    return depth ? depth - 1u : 0u;
}

/* The same authored form grammar and projection callbacks, with container
 * continuations held in owned frames instead of the C call stack. */
static AtomId gslt_direct_petta_parse_atom(
    GSLTDirectPeTTaStateV1 *state, uint32_t depth, bool in_list) {
    GSLTDirectCursorV1 start = state->cursor;
    GSLTDirectPeTTaReadFrameV1 inline_frames[32], *frames = inline_frames;
    size_t len = 0u, capacity = sizeof inline_frames / sizeof inline_frames[0];
    AtomId result = CETTA_ATOM_ID_NONE;
    uint32_t codepoint;
    size_t width;

read_node:
    result = CETTA_ATOM_ID_NONE;
    if (!depth || state->cursor.pos == state->cursor.input_len ||
        !gslt_direct_petta_peek(&state->cursor, &codepoint, &width,
            state->error_buf, state->error_buf_size))
        goto failed;
    const GSLTDirectPeTTaProjectionV1 *projection = state->projection;
    if (gslt_direct_raw_region(state->plan->raw_source_regions, &state->cursor,
            &(GSLTDirectRegionAtomsV1){
                .context = projection->context, .string = projection->string_bytes,
                .word = projection->token_bytes, .expression = projection->expression,
                .marked_variable = projection->variable_bytes},
            &result, state->error_buf, state->error_buf_size)) {
        if (result == CETTA_ATOM_ID_NONE) goto failed;
        goto completed;
    }
    bool expression = codepoint == state->plan->expression_open;
    bool list = !expression && state->plan->list_open && codepoint == state->plan->list_open;
    if (expression || list) {
        if (list && !state->projection->list) goto failed;
        if (len == capacity) {
            if (capacity > SIZE_MAX / 2u || capacity * 2u > SIZE_MAX / sizeof(*frames))
                goto resource;
            size_t next_capacity = capacity * 2u;
            GSLTDirectPeTTaReadFrameV1 *next = frames == inline_frames
                ? cetta_malloc(next_capacity * sizeof(*frames))
                : cetta_realloc(frames, next_capacity * sizeof(*frames));
            if (!next) goto resource;
            if (frames == inline_frames) memcpy(next, inline_frames, len * sizeof(*frames));
            frames = next; capacity = next_capacity;
        }
        frames[len++] = (GSLTDirectPeTTaReadFrameV1){
            .depth = depth, .rest = CETTA_ATOM_ID_NONE, .list = list};
        gslt_direct_reader_v1_consume_width(&state->cursor, width);
        goto container;
    }
    if (codepoint == state->plan->string_quote) {
        GSLTDirectCursorV1 literal_start = state->cursor;
        result = gslt_direct_petta_parse_string(state);
        if (result == CETTA_ATOM_ID_NONE && !in_list) {
            state->cursor = literal_start;
            result = gslt_direct_petta_parse_quoted_token(state);
        }
    } else if (codepoint == state->plan->variable_marker) {
        result = gslt_direct_petta_parse_variable_or_dollar(state, in_list);
    } else if (gslt_direct_reader_v1_class_contains(
                   in_list ? state->plan->list_token_first : state->plan->token_first, codepoint) ||
               (in_list && codepoint == state->plan->list_rest)) {
        result = gslt_direct_petta_parse_token(state, in_list);
    }
    if (result == CETTA_ATOM_ID_NONE) goto failed;

completed:
    state->tokens++;
    state->reductions++;
    if (!len) {
        if (frames != inline_frames) free(frames);
        return result;
    }
    {
        GSLTDirectPeTTaReadFrameV1 *frame = &frames[len - 1u];
        if (frame->rest_pending) {
            frame->rest = result;
            frame->rest_pending = false;
            frame->have_rest = true;
        } else {
            if (frame->len == frame->cap) {
                uint32_t next = frame->cap ? frame->cap * 2u : frame->list ? 8u : 16u;
                if (next < frame->cap || !cetta_expr_len_mul_fits_size(next, sizeof(*frame->children)))
                    goto resource;
                AtomId *children = cetta_realloc(frame->children, (size_t)next * sizeof(*children));
                if (!children) goto resource;
                frame->children = children; frame->cap = next;
            }
            frame->children[frame->len++] = result;
        }
    }

container:
    {
        GSLTDirectPeTTaReadFrameV1 *frame = &frames[len - 1u];
        if (!gslt_direct_petta_skip_form(state) || state->cursor.pos == state->cursor.input_len ||
            !gslt_direct_petta_peek(&state->cursor, &codepoint, &width,
                state->error_buf, state->error_buf_size))
            goto failed;
        uint32_t close = frame->list ? state->plan->list_close : state->plan->expression_close;
        if (codepoint == close) {
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            result = frame->list
                ? state->projection->list(state->projection->context, frame->children, frame->len, frame->rest)
                : state->projection->expression(state->projection->context, frame->children, frame->len);
            free(frame->children); --len;
            if (result == CETTA_ATOM_ID_NONE) goto failed;
            goto completed;
        }
        if (frame->have_rest) goto failed;
        if (frame->list && gslt_direct_petta_at_list_bar(state)) {
            if (!frame->len) goto failed;
            gslt_direct_reader_v1_consume_width(&state->cursor, width);
            if (!gslt_direct_petta_skip_form(state)) goto failed;
            frame->rest_pending = true;
        }
        depth = gslt_direct_petta_child_depth(frame->depth);
        in_list = frame->list;
        goto read_node;
    }

resource:
    gslt_direct_reader_v1_error(state->error_buf, state->error_buf_size,
        "compiled PeTTa reader could not allocate its pending container frames");
failed:
    state->cursor = start;
    while (len) free(frames[--len].children);
    if (frames != inline_frames) free(frames);
    return CETTA_ATOM_ID_NONE;
}

static AtomId gslt_direct_petta_parse_form(
    const GSLTDirectPeTTaReaderV1Plan *plan,
    const uint8_t *input, size_t input_len,
    const GSLTDirectPeTTaProjectionV1 *projection,
    uint32_t *tokens, uint32_t *shifts, uint32_t *reductions,
    char *error_buf, size_t error_buf_size) {
    GSLTDirectPeTTaStateV1 state = {0};
    AtomId result;
    state.plan = plan;
    state.cursor.input = input;
    state.cursor.input_len = input_len;
    state.projection = projection;
    state.error_buf = error_buf;
    state.error_buf_size = error_buf_size;
    if (!gslt_direct_petta_skip_form(&state))
        return CETTA_ATOM_ID_NONE;
    result = gslt_direct_petta_parse_atom(&state, plan->depth_limit, false);
    if (result == CETTA_ATOM_ID_NONE ||
        !gslt_direct_petta_skip_form(&state) ||
        state.cursor.pos != input_len) {
        if (error_buf && error_buf_size > 0u && error_buf[0] == '\0')
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "filtered form is outside the compiled PeTTa form LanguageDef");
        return CETTA_ATOM_ID_NONE;
    }
    *tokens += state.tokens;
    *shifts += state.cursor.shifts;
    *reductions += state.reductions;
    return result;
}

bool gslt_direct_petta_reader_v1_plan_validate(
    const GSLTDirectPeTTaReaderV1Plan *plan, char *error_buf,
    size_t error_buf_size) {
    const GSLTDirectScalarClassV1 *classes[10];
    if (error_buf && error_buf_size > 0u)
        error_buf[0] = '\0';
    if (!plan || !plan->presentation_name ||
        plan->presentation_name[0] == '\0' || !plan->fragment ||
        strcmp(plan->fragment, GSLT_DIRECT_PETTA_READER_V1_FRAGMENT) != 0 ||
        !plan->profile || plan->profile[0] == '\0' ||
        !gslt_direct_reader_v1_sha256_valid(plan->splitter_syntax_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->splitter_class_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->form_syntax_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->form_class_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->projection_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->compiler_digest) ||
        !gslt_direct_reader_v1_sha256_valid(plan->composition_digest) ||
        (plan->string_body_metta &&
         (plan->escape_marker != '\\' || plan->string_quote != '"')) ||
        plan->depth_limit == 0u) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid direct PeTTa reader plan header");
        return false;
    }
    classes[0] = plan->splitter_blank;
    classes[1] = plan->splitter_string_plain;
    classes[2] = plan->splitter_comment_body;
    classes[3] = plan->splitter_ordinary;
    classes[4] = plan->form_blank;
    classes[5] = plan->token_boundary;
    classes[6] = plan->token;
    classes[7] = plan->token_first;
    classes[8] = plan->string_plain;
    classes[9] = plan->quoted_token_plain;
    for (size_t index = 0u; index < 10u; index++) {
        if (!gslt_direct_reader_v1_class_valid(classes[index])) {
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "invalid source-derived PeTTa scalar class");
            return false;
        }
    }
    if (!gslt_direct_reader_v1_scalar_valid(plan->comment_marker) ||
        !gslt_direct_reader_v1_scalar_valid(plan->comment_line_end) ||
        !gslt_direct_reader_v1_scalar_valid(plan->expression_open) ||
        !gslt_direct_reader_v1_scalar_valid(plan->expression_close) ||
        !gslt_direct_reader_v1_scalar_valid(plan->string_quote) ||
        !gslt_direct_reader_v1_scalar_valid(plan->escape_marker) ||
        !gslt_direct_reader_v1_scalar_valid(plan->variable_marker) ||
        !gslt_direct_reader_v1_scalar_valid(plan->runnable_marker) ||
        !gslt_direct_reader_v1_scalar_valid(plan->splitter_string_escape) ||
        plan->expression_open == plan->expression_close ||
        plan->string_quote == plan->escape_marker ||
        plan->splitter_string_escape != plan->escape_marker ||
        (!plan->string_body_metta &&
         (plan->string_escape_map_len == 0u ||
          !gslt_direct_reader_v1_map_valid(plan->string_escape_map, plan->string_escape_map_len) ||
          !plan->string_escape_identity_fallback)) ||
        gslt_direct_reader_v1_class_contains(
            plan->splitter_string_plain, plan->string_quote) ||
        gslt_direct_reader_v1_class_contains(
            plan->splitter_string_plain, plan->splitter_string_escape) ||
        gslt_direct_reader_v1_class_contains(
            plan->splitter_comment_body, plan->comment_line_end) ||
        gslt_direct_reader_v1_class_contains(
            plan->splitter_ordinary, plan->string_quote) ||
        gslt_direct_reader_v1_class_contains(
            plan->splitter_ordinary, plan->expression_open) ||
        gslt_direct_reader_v1_class_contains(
            plan->splitter_ordinary, plan->expression_close) ||
        gslt_direct_reader_v1_class_contains(
            plan->splitter_ordinary, plan->comment_marker) ||
        gslt_direct_reader_v1_class_contains(
            plan->string_plain, plan->string_quote) ||
        gslt_direct_reader_v1_class_contains(
            plan->string_plain, plan->escape_marker) ||
        gslt_direct_reader_v1_class_contains(
            plan->quoted_token_plain, plan->string_quote) ||
        gslt_direct_reader_v1_class_contains(
            plan->quoted_token_plain, plan->escape_marker) ||
        gslt_direct_reader_v1_class_contains(
            plan->token_first, plan->string_quote) ||
        gslt_direct_reader_v1_class_contains(
            plan->token_first, plan->variable_marker) ||
        gslt_direct_reader_v1_class_contains(
            plan->token_first, plan->expression_open) ||
        gslt_direct_reader_v1_class_contains(
            plan->token_first, plan->expression_close)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "direct PeTTa reader dispatch disagrees with its LanguageDefs");
        return false;
    }
    if (plan->list_open != 0u) {
        const uint32_t punctuation[3] = {
            plan->list_open, plan->list_close, plan->list_rest,
        };
        bool valid =
            gslt_direct_reader_v1_class_valid(plan->list_token_first) &&
            gslt_direct_reader_v1_class_valid(plan->list_token) &&
            gslt_direct_reader_v1_class_valid(plan->list_token_boundary) &&
            !gslt_direct_reader_v1_class_contains(plan->token_first,
                                                  plan->list_open) &&
            gslt_direct_reader_v1_class_disjoint(plan->list_token_boundary,
                                                 plan->list_token);
        for (size_t i = 0u; valid && i < 3u; i++) {
            valid = gslt_direct_reader_v1_scalar_valid(punctuation[i]) &&
                !gslt_direct_reader_v1_class_contains(plan->list_token_first,
                                                      punctuation[i]) &&
                punctuation[i] != plan->expression_open &&
                punctuation[i] != plan->expression_close &&
                punctuation[i] != plan->string_quote &&
                punctuation[i] != plan->variable_marker;
            for (size_t j = i + 1u; valid && j < 3u; j++)
                valid = punctuation[i] != punctuation[j];
            /* Tokens end at both brackets; a token may hold the bar. */
            if (valid && i < 2u)
                valid = !gslt_direct_reader_v1_class_contains(
                            plan->list_token, punctuation[i]) &&
                        gslt_direct_reader_v1_class_contains(
                            plan->list_token_boundary, punctuation[i]);
        }
        if (!valid) {
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "invalid source-derived PeTTa list plan");
            return false;
        }
    }
    return true;
}

int gslt_direct_petta_reader_v1_parse_bytes_ids(
    const GSLTDirectPeTTaReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, const GSLTDirectPeTTaProjectionV1 *projection,
    AtomId **out_ids, GSLTDirectPeTTaReaderV1Receipt *receipt,
    char *error_buf, size_t error_buf_size) {
    return gslt_direct_petta_reader_v1_parse_bytes_ids_from(
        plan, input, input_len, 0u, UINT32_MAX, 0u, projection, out_ids,
        receipt, NULL, error_buf, error_buf_size);
}

int gslt_direct_petta_reader_v1_parse_bytes_ids_from(
    const GSLTDirectPeTTaReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, size_t start, uint32_t max_forms, uint32_t max_tokens,
    const GSLTDirectPeTTaProjectionV1 *projection, AtomId **out_ids,
    GSLTDirectPeTTaReaderV1Receipt *receipt, size_t *end_out,
    char *error_buf, size_t error_buf_size) {
    GSLTDirectCursorV1 document = {0};
    AtomId *ids = NULL;
    uint32_t len = 0u;
    uint32_t cap = 0u;
    uint32_t forms = 0u;
    uint32_t tokens = 0u;
    uint32_t form_shifts = 0u;
    uint32_t reductions = 0u;
    int result = -1;

    if (error_buf && error_buf_size > 0u)
        error_buf[0] = '\0';
    if (out_ids)
        *out_ids = NULL;
    if (receipt)
        memset(receipt, 0, sizeof(*receipt));
    if (!plan || !projection || !projection->context ||
        !projection->begin_form || !projection->token_bytes ||
        !projection->variable_bytes || !projection->string_bytes ||
        !projection->dollar_symbol || !projection->expression ||
        !projection->finish_form ||
        (plan->list_open != 0u && !projection->list) ||
        !out_ids || input_len > UINT32_MAX || start > input_len ||
        (input_len > 0u && !input)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid direct PeTTa reader invocation");
        return -1;
    }
    document.input = input;
    document.input_len = input_len;
    document.pos = start;
    while (forms < max_forms && (!max_tokens || tokens < max_tokens)) {
        GSLTDirectBytesV1 form = {0};
        const uint8_t *form_data = NULL;
        size_t form_len = 0u;
        bool runnable = false;
        AtomId value;
        AtomId projected[2] = {CETTA_ATOM_ID_NONE, CETTA_ATOM_ID_NONE};
        uint32_t projected_len = 0u;
        uint32_t codepoint;
        size_t width;

        if (!gslt_direct_petta_skip_document(
                plan, &document, error_buf, error_buf_size))
            goto done;
        if (document.pos == document.input_len)
            break;
        if (!gslt_direct_petta_peek(
                &document, &codepoint, &width,
                error_buf, error_buf_size))
            goto done;
        if (codepoint == plan->runnable_marker) {
            runnable = true;
            gslt_direct_reader_v1_consume_width(&document, width);
        }
        if (!projection->begin_form(projection->context) ||
            !gslt_direct_petta_extract_form(
                plan, &document, &form, &form_data, &form_len,
                error_buf, error_buf_size)) {
            free(form.data);
            goto done;
        }
        value = gslt_direct_petta_parse_form(
            plan, form_data, form_len, projection,
            &tokens, &form_shifts, &reductions,
            error_buf, error_buf_size);
        free(form.data);
        if (value == CETTA_ATOM_ID_NONE ||
            !projection->finish_form(
                projection->context, runnable, value,
                projected, &projected_len) ||
            projected_len == 0u || projected_len > 2u)
            goto done;
        if (projected_len > UINT32_MAX - len)
            goto done;
        if (len + projected_len > cap) {
            uint32_t next = cap ? cap : 64u;
            while (next < len + projected_len) {
                if (next > UINT32_MAX / 2u)
                    goto done;
                next *= 2u;
            }
            AtomId *grown = cetta_realloc(ids, (size_t)next * sizeof(*ids));
            if (!grown) goto done;
            ids = grown;
            cap = next;
        }
        for (uint32_t index = 0u; index < projected_len; index++) {
            if (projected[index] == CETTA_ATOM_ID_NONE)
                goto done;
            ids[len++] = projected[index];
        }
        forms++;
        reductions++;
    }
    if (len > (uint32_t)INT_MAX)
        goto done;
    if (receipt) {
        receipt->source_pass_count = 1u;
        receipt->form_replay_count = forms;
        receipt->input_byte_len = (uint32_t)input_len;
        receipt->form_len = forms;
        receipt->token_len = tokens;
        receipt->shift_len = document.shifts + form_shifts;
        receipt->reduce_len = reductions;
    }
    if (end_out)
        *end_out = document.pos;
    *out_ids = ids;
    ids = NULL;
    result = (int)len;

done:
    if (result < 0 && error_buf && error_buf_size > 0u &&
        error_buf[0] == '\0') {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "source is outside the compiled PeTTa LanguageDef composition");
    }
    if (result < 0)
        gslt_direct_reader_v1_error_position(error_buf, error_buf_size, &document);
    free(ids);
    return result;
}

int gslt_direct_petta_reader_v1_parse_term_bytes_id(
    const GSLTDirectPeTTaReaderV1Plan *plan, const uint8_t *input,
    size_t input_len, const GSLTDirectPeTTaProjectionV1 *projection,
    AtomId *out_id, char *error_buf, size_t error_buf_size) {
    uint32_t tokens = 0u;
    uint32_t shifts = 0u;
    uint32_t reductions = 0u;
    AtomId projected[2] = {CETTA_ATOM_ID_NONE, CETTA_ATOM_ID_NONE};
    uint32_t projected_len = 0u;
    AtomId value;

    if (error_buf && error_buf_size > 0u)
        error_buf[0] = '\0';
    if (out_id)
        *out_id = CETTA_ATOM_ID_NONE;
    if (!plan || !projection || !projection->context ||
        !projection->begin_form || !projection->token_bytes ||
        !projection->variable_bytes || !projection->string_bytes ||
        !projection->dollar_symbol || !projection->expression ||
        !projection->finish_form ||
        (plan->list_open != 0u && !projection->list) ||
        !out_id || input_len > UINT32_MAX ||
        (input_len > 0u && !input)) {
        gslt_direct_reader_v1_error(
            error_buf, error_buf_size,
            "invalid direct PeTTa term reader invocation");
        return -1;
    }
    if (!projection->begin_form(projection->context))
        return -1;
    value = gslt_direct_petta_parse_form(
        plan, input, input_len, projection, &tokens, &shifts, &reductions,
        error_buf, error_buf_size);
    if (value == CETTA_ATOM_ID_NONE ||
        !projection->finish_form(
            projection->context, false, value, projected, &projected_len) ||
        projected_len != 1u || projected[0] == CETTA_ATOM_ID_NONE) {
        if (error_buf && error_buf_size > 0u && error_buf[0] == '\0')
            gslt_direct_reader_v1_error(
                error_buf, error_buf_size,
                "term is outside the compiled PeTTa form LanguageDef");
        return -1;
    }
    *out_id = projected[0];
    return 0;
}
