#define _XOPEN_SOURCE 700

/*
 * GSLT core: The primitives LangDef programs run with (structural data, str:,
 * codepoints, decimals) and deterministic equations over them.
 */

#include "native/gslt_core_internal.h"

#ifndef CETTA_LANGDEF_ARTIFACT_ONLY
static bool langdef_utf8_append(uint8_t **bytes, size_t *len, size_t *cap,
                                uint32_t codepoint) {
    return cetta_utf8_append_scalar_impl_v1(bytes, len, cap, codepoint);
}

bool cetta_utf8_append_scalar_v1(uint8_t **bytes, size_t *len, size_t *cap,
                                 int64_t scalar) {
    if (scalar < 0 || scalar > UINT32_MAX)
        return false;
    return langdef_utf8_append(bytes, len, cap, (uint32_t)scalar);
}

bool langdef_codepoints_collect(Atom *term, uint8_t **bytes,
                                       size_t *len, size_t *cap,
                                       uint32_t depth) {
    int64_t value;
    if (depth > 1048576u)
        return false;
    if (atom_is_symbol(term, "nil"))
        return true;
    if (atom_is_symbol(term, "none"))
        return true;
    if (cetta_langdef_expr_head(term, "some", 1u)) {
        return langdef_codepoints_collect(
            term->expr.elems[1], bytes, len, cap, depth + 1u);
    }
    if (cetta_langdef_expr_head(term, "cp", 1u)) {
        Atom *raw = term->expr.elems[1];
        if (!raw || raw->kind != ATOM_GROUNDED || raw->ground.gkind != GV_INT)
            return false;
        value = raw->ground.ival;
        return value >= 0 && value <= 0x10ffff &&
               langdef_utf8_append(bytes, len, cap, (uint32_t)value);
    }
    if (cetta_langdef_expr_head(term, "cons", 2u) ||
        cetta_langdef_expr_head(term, "pair", 2u)) {
        return langdef_codepoints_collect(term->expr.elems[1], bytes, len,
                                          cap, depth + 1u) &&
               langdef_codepoints_collect(term->expr.elems[2], bytes, len,
                                          cap, depth + 1u);
    }
    return false;
}

Atom *langdef_string_codepoints(
    Atom *string, Arena *arena, char *error, size_t error_size) {
    CettaLpNativeUtf8ScalarBuffer decoded;
    Atom *result;
    if (!string || string->kind != ATOM_GROUNDED ||
        string->ground.gkind != GV_STRING) {
        (void)langdef_set_error(
            error, error_size, "langdef:string->codepoints expects a string");
        return NULL;
    }
    cetta_lp_native_utf8_scalar_buffer_init(&decoded);
    if (!cetta_lp_native_utf8_scalar_buffer_prepare(
            &decoded, (const uint8_t *)string->ground.sval,
            string->ground.slen, error, error_size)) {
        cetta_lp_native_utf8_scalar_buffer_free(&decoded);
        return NULL;
    }
    result = atom_symbol(arena, "nil");
    for (uint32_t index = decoded.view.scalar_len; index > 0u; index--) {
        Atom *scalar = atom_int(arena,
            cetta_lp_native_utf8_scalar_view_scalar_at(
                &decoded.view, index - 1u));
        Atom *point = langdef_expr(arena, "cp", &scalar, 1u);
        Atom *arguments[2] = {point, result};
        result = langdef_expr(arena, "cons", arguments, 2u);
    }
    cetta_lp_native_utf8_scalar_buffer_free(&decoded);
    return result;
}

bool deterministic_equation_sources(
    Atom *envelope, const char **paths, size_t *path_count,
    char *error, size_t error_size) {
    size_t count;

    if (!envelope || !paths || !path_count ||
        envelope->kind != ATOM_EXPR || !envelope->expr.elems ||
        envelope->expr.len < 2u ||
        !atom_is_symbol(
            envelope->expr.elems[0], "LangDef:EquationSources"))
        return langdef_set_error(
            error, error_size,
            "deterministic equation sources must be a nonempty LangDef:EquationSources envelope");
    count = (size_t)envelope->expr.len - 1u;
    if (count > CETTA_LANGDEF_MAX_EXTENSION_SOURCES)
        return langdef_set_error(
            error, error_size,
            "deterministic equation source count exceeds the supported bound");
    for (size_t index = 0u; index < count; index++) {
        if (!cetta_langdef_text_arg(
                envelope->expr.elems[index + 1u], &paths[index]))
            return langdef_set_error(
                error, error_size,
                "deterministic equation source path is not text");
    }
    *path_count = count;
    return true;
}

Atom *deterministic_equation_call(
    Atom *envelope, Arena *arena, char *error, size_t error_size) {
    Atom **elements;
    Atom *call;

    if (!envelope || !arena || envelope->kind != ATOM_EXPR ||
        !envelope->expr.elems || envelope->expr.len < 2u ||
        !atom_is_symbol(
            envelope->expr.elems[0], "LangDef:DeterministicCall") ||
        !envelope->expr.elems[1] ||
        envelope->expr.elems[1]->kind != ATOM_SYMBOL) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic execution expects a symbol-headed LangDef:DeterministicCall envelope");
        return NULL;
    }
    elements = calloc(
        (size_t)envelope->expr.len - 1u, sizeof(*elements));
    if (!elements) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic call allocation failed");
        return NULL;
    }
    for (CettaExprIndex index = 1u;
         index < envelope->expr.len; index++)
        elements[index - 1u] = envelope->expr.elems[index];
    call = atom_expr(arena, elements, envelope->expr.len - 1u);
    free(elements);
    return call;
}

/* A presentation's list, LCons cells ending in LNil, as a list value; any
 * other atom as it is. */
static Atom *langdef_str_sequence(Arena *arena, Atom *argument) {
    size_t count = 0u;
    Atom *cell = argument;
    while (cell && cell->kind == ATOM_EXPR && cell->expr.len == 3u &&
           atom_is_symbol(cell->expr.elems[0], "LCons")) {
        count++;
        cell = cell->expr.elems[2];
    }
    if (!cell || !atom_is_symbol(cell, "LNil"))
        return argument;
    Atom **items = arena_alloc(arena, sizeof(Atom *) * (count ? count : 1u));
    cell = argument;
    for (size_t k = 0u; k < count; k++) {
        items[k] = cell->expr.elems[1];
        cell = cell->expr.elems[2];
    }
    return atom_list(arena, items, (CettaExprLen)count);
}

/* The str: operations of lib/str, under the same names and from the same
 * native table, so a presentation's str: call means what it means in an
 * ordinary program.  A list argument may be written as a presentation list,
 * and predicates answer with the symbols True and False, as presentations
 * spell them.  True when `head` names one, with its outcome in *result. */
static bool langdef_str_primitive(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size,
    CettaDeterministicPrimitiveResultV1 *result) {
    if (strncmp(head, "str:", 4u) != 0)
        return false;
    const CettaStrNative *native = cetta_str_native(head + 4u);
    if (!native)
        return false;
    *result = CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    if (argument_count != native->arity ||
        argument_count > CETTA_STR_NATIVE_MAX_ARITY) {
        (void)langdef_set_error(error, error_size, "%s takes %u arguments",
                                head, native->arity);
        return true;
    }
    Atom *passed[CETTA_STR_NATIVE_MAX_ARITY];
    for (uint32_t i = 0u; i < argument_count; i++) {
        passed[i] = native->sequences & (1u << i)
            ? langdef_str_sequence(arena, arguments[i]) : arguments[i];
    }
    CettaStrRefusal refusal = {0};
    Atom *value = native->fn(arena, passed, &refusal);
    if (!value) {
        if (refusal.reason)
            (void)langdef_set_error(error, error_size, "%s refused: %s at %zu",
                                    head, refusal.reason, refusal.offset);
        else
            (void)langdef_set_error(error, error_size, "%s %s", head,
                                    refusal.expected);
        return true;
    }
    if (value->kind == ATOM_GROUNDED && value->ground.gkind == GV_BOOL)
        value = atom_symbol(arena, value->ground.bval ? "True" : "False");
    *out = value;
    *result = CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED;
    return true;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_expression_to_list(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    /* An expression's children, or a list value's elements. */
    Atom *const *elems = NULL;
    CettaExprLen len = 0u;
    if (argument_count != 1u || !arguments || !arguments[0] ||
        !atom_sequence_view(arguments[0], &elems, &len)) {
        (void)langdef_set_error(error, error_size,
                               "expression decoding expects one expression or list");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    Atom *list = atom_symbol(arena, "LNil");
    for (CettaExprLen index = len; index > 0u; index--) {
        Atom *fields[2] = {elems[index - 1u], list};
        list = langdef_expr(arena, "LCons", fields, 2u);
        if (!list)
            return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    *out = list;
    return CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_expression_or_single_to_list(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    Atom *list = atom_symbol(arena, "LNil");
    if (argument_count != 1u || !arguments || !arguments[0]) {
        (void)langdef_set_error(
            error, error_size,
            "expression-or-single decoding expects one value");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    Atom *const *elems = NULL;
    CettaExprLen len = 0u;
    if (atom_sequence_view(arguments[0], &elems, &len)) {
        for (CettaExprLen index = len; index > 0u; index--) {
            Atom *fields[2] = {elems[index - 1u], list};
            list = langdef_expr(arena, "LCons", fields, 2u);
            if (!list)
                return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
        }
    } else {
        Atom *fields[2] = {arguments[0], list};
        list = langdef_expr(arena, "LCons", fields, 2u);
        if (!list)
            return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    *out = list;
    return CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_value_view(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    Atom *field;
    Atom *fields[1];
    const char *constructor;
    char integer_text[64];
    if (argument_count != 1u || !arguments || !arguments[0]) {
        (void)langdef_set_error(
            error, error_size,
            "value observation expects one ground value");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    if (atom_is_list(arguments[0])) {
        /* A list value is its own kind of value, over its elements. */
        Atom *list = atom_symbol(arena, "LNil");
        for (CettaExprLen index = atom_list_len(arguments[0]);
             index > 0u; index--) {
            Atom *items[2] = {
                atom_list_elems(arguments[0])[index - 1u], list};
            list = langdef_expr(arena, "LCons", items, 2u);
            if (!list)
                return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
        }
        constructor = "LangDef:ListValue";
        field = list;
    } else if (arguments[0]->kind == ATOM_EXPR &&
               !atom_is_list_rest(arguments[0])) {
        Atom *list = atom_symbol(arena, "LNil");
        for (CettaExprLen index = arguments[0]->expr.len;
             index > 0u; index--) {
            Atom *items[2] = {
                arguments[0]->expr.elems[index - 1u], list};
            list = langdef_expr(arena, "LCons", items, 2u);
            if (!list)
                return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
        }
        constructor = "LangDef:ExpressionValue";
        field = list;
    } else if (arguments[0]->kind == ATOM_SYMBOL) {
        /* A symbol's value is its spelling, a string. */
        const char *bytes =
            symbol_bytes(g_symbols, atom_symbol_current_id(arguments[0]));
        constructor = "LangDef:SymbolValue";
        field = bytes ? atom_string(arena, bytes) : NULL;
    } else if (arguments[0]->kind == ATOM_GROUNDED &&
               arguments[0]->ground.gkind == GV_STRING) {
        constructor = "LangDef:StringValue";
        field = arguments[0];
    } else if (arguments[0]->kind == ATOM_GROUNDED &&
               arguments[0]->ground.gkind == GV_INT) {
        int written = snprintf(
            integer_text, sizeof(integer_text), "%" PRId64,
            arguments[0]->ground.ival);
        constructor = "LangDef:IntegerValue";
        field = written > 0 && (size_t)written < sizeof(integer_text)
            ? atom_string(arena, integer_text) : NULL;
    } else if (arguments[0]->kind == ATOM_GROUNDED &&
               arguments[0]->ground.gkind == GV_BIGINT) {
        const char *digits = atom_bigint_cstr(arguments[0]);
        constructor = "LangDef:IntegerValue";
        field = digits ? atom_string(arena, digits) : NULL;
    } else if (arguments[0]->kind == ATOM_GROUNDED &&
               arguments[0]->ground.gkind == GV_FLOAT) {
        /* The canonical decimal spelling of the shortest decimal that
         * reads back as this double. */
        char *text = NULL;
        if (!cetta_decimal_real_from_double_v1(
                arguments[0]->ground.fval, &text)) {
            (void)langdef_set_error(
                error, error_size,
                "value observation expects a finite float");
            return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
        }
        constructor = "LangDef:FloatValue";
        field = atom_string(arena, text);
        free(text);
    } else {
        (void)langdef_set_error(
            error, error_size,
            "value observation supports expressions, symbols, strings, integers and floats");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    if (!field)
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    fields[0] = field;
    *out = langdef_expr(arena, constructor, fields, 1u);
    return *out ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
}

/* An LCons/LNil list as an expression, or as a list value. */
static CettaDeterministicPrimitiveResultV1 langdef_primitive_list_to_expression(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    bool list_value = strcmp(head, "langdef:list->list-value") == 0;
    Atom *cursor;
    Atom **elements;
    uint32_t length = 0u;
    uint32_t index = 0u;
    if (argument_count != 1u || !arguments || !arguments[0]) {
        (void)langdef_set_error(
            error, error_size,
            "expression construction expects one LCons/LNil list");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    cursor = arguments[0];
    while (!atom_is_symbol(cursor, "LNil")) {
        if (!cetta_langdef_expr_head(cursor, "LCons", 2u) ||
            length == UINT32_MAX) {
            (void)langdef_set_error(
                error, error_size,
                "expression construction rejected a malformed or oversized list");
            return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
        }
        length++;
        cursor = cursor->expr.elems[2];
    }
    elements = length ? calloc((size_t)length, sizeof(*elements)) : NULL;
    if (length && !elements) {
        (void)langdef_set_error(
            error, error_size,
            "expression construction allocation failed");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    cursor = arguments[0];
    while (index < length) {
        elements[index++] = cursor->expr.elems[1];
        cursor = cursor->expr.elems[2];
    }
    *out = list_value ? atom_list(arena, elements, (CettaExprLen)length)
                      : atom_expr(arena, elements, (CettaExprLen)length);
    free(elements);
    return *out ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_ground_equal(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    if (argument_count != 2u || !arguments || !arguments[0] ||
        !arguments[1] || atom_has_vars(arguments[0]) ||
        atom_has_vars(arguments[1])) {
        (void)langdef_set_error(error, error_size,
                               "ground equality expects two ground values");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    *out = atom_symbol(arena, atom_eq(arguments[0], arguments[1])
                                 ? "LangDef:SameValue"
                                 : "LangDef:DifferentValue");
    return CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_arithmetic(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    int64_t left;
    int64_t right;
    if (argument_count != 2u || !arguments || !arguments[0] ||
        !arguments[1] || arguments[0]->kind != ATOM_GROUNDED ||
        arguments[1]->kind != ATOM_GROUNDED ||
        arguments[0]->ground.gkind != GV_INT ||
        arguments[1]->ground.gkind != GV_INT) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic integer arithmetic expects two integers");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    left = arguments[0]->ground.ival;
    right = arguments[1]->ground.ival;
    if (strcmp(head, "<") == 0) {
        *out = atom_symbol(arena, left < right ? "True" : "False");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED;
    }
    if ((right > 0 && left > INT64_MAX - right) ||
        (right < 0 && left < INT64_MIN - right)) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic integer addition overflowed");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    *out = atom_int(arena, left + right);
    return CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_string_to_codepoints(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    if (argument_count != 1u || !arguments) {
        (void)langdef_set_error(
            error, error_size, "string decoding expects one argument");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    *out = langdef_string_codepoints(arguments[0], arena, error, error_size);
    return *out ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_codepoints_to_string(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    uint8_t *bytes = NULL;
    size_t len = 0u;
    size_t cap = 0u;
    if (argument_count != 1u || !arguments || !arguments[0] ||
        !langdef_codepoints_collect(
            arguments[0], &bytes, &len, &cap, 0u)) {
        free(bytes);
        (void)langdef_set_error(
            error, error_size,
            "deterministic codepoint decoding rejected its source tree");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    *out = atom_string_n(arena, bytes ? (const char *)bytes : "", len);
    free(bytes);
    return CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_codepoints_to_symbol(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    uint8_t *bytes = NULL;
    size_t len = 0u;
    size_t cap = 0u;
    if (argument_count != 1u || !arguments || !arguments[0] ||
        !langdef_codepoints_collect(
            arguments[0], &bytes, &len, &cap, 0u) || len == 0u ||
        memchr(bytes, '\0', len)) {
        free(bytes);
        (void)langdef_set_error(
            error, error_size,
            "deterministic symbol construction expects a nonempty codepoint sequence without NUL");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    *out = atom_symbol(arena, (const char *)bytes);
    free(bytes);
    return *out ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_symbol_to_codepoints(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    const char *bytes;
    Atom *string;
    if (argument_count != 1u || !arguments || !arguments[0] ||
        arguments[0]->kind != ATOM_SYMBOL) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic symbol decoding expects one symbol");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    bytes = symbol_bytes(g_symbols, atom_symbol_current_id(arguments[0]));
    if (!bytes) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic symbol decoding could not resolve the symbol");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    string = atom_string(arena, bytes);
    *out = langdef_string_codepoints(string, arena, error, error_size);
    return *out ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_decimal_integer_to_number(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    if (argument_count != 1u || !arguments || !arguments[0] ||
        arguments[0]->kind != ATOM_GROUNDED ||
        arguments[0]->ground.gkind != GV_STRING ||
        !arguments[0]->ground.sval) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal integer decoding expects one string");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    *out = atom_bigint(arena, arguments[0]->ground.sval);
    if (!*out) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal integer decoding rejected its lexeme");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    return CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_decimal_rational_to_parts(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    const char *text;
    const char *slash;
    char *numerator_text;
    Atom *numerator;
    Atom *denominator;
    Atom *tail;
    Atom *fields[2];
    size_t numerator_len;
    size_t index;
    if (argument_count != 1u || !arguments || !arguments[0] ||
        arguments[0]->kind != ATOM_GROUNDED ||
        arguments[0]->ground.gkind != GV_STRING ||
        !arguments[0]->ground.sval) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal rational decoding expects one string");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    text = arguments[0]->ground.sval;
    slash = strchr(text, '/');
    if (!slash || slash == text || slash[1] == '\0' ||
        strchr(slash + 1, '/')) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal rational decoding rejected its lexeme");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    numerator_len = (size_t)(slash - text);
    index = (text[0] == '+' || text[0] == '-') ? 1u : 0u;
    if (index == numerator_len) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal rational decoding rejected its numerator");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    for (; index < numerator_len; index++) {
        if (text[index] < '0' || text[index] > '9') {
            (void)langdef_set_error(
                error, error_size,
                "deterministic decimal rational decoding rejected its numerator");
            return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
        }
    }
    if (slash[1] < '1' || slash[1] > '9') {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal rational decoding rejected its denominator");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    for (index = 2u; slash[index] != '\0'; index++) {
        if (slash[index] < '0' || slash[index] > '9') {
            (void)langdef_set_error(
                error, error_size,
                "deterministic decimal rational decoding rejected its denominator");
            return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
        }
    }
    numerator_text = malloc(numerator_len + 1u);
    if (!numerator_text) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal rational decoding allocation failed");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    memcpy(numerator_text, text, numerator_len);
    numerator_text[numerator_len] = '\0';
    numerator = atom_bigint(arena, numerator_text);
    free(numerator_text);
    denominator = atom_bigint(arena, slash + 1);
    if (!numerator || !denominator) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal rational decoding rejected its components");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    tail = atom_symbol(arena, "LNil");
    fields[0] = denominator;
    fields[1] = tail;
    tail = langdef_expr(arena, "LCons", fields, 2u);
    fields[0] = numerator;
    fields[1] = tail;
    *out = langdef_expr(arena, "LCons", fields, 2u);
    return *out ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_decimal_rational_to_value(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    char *numerator_text = NULL;
    char *denominator_text = NULL;
    Atom *numerator;
    Atom *denominator;
    Atom *fields[2];
    if (argument_count != 1u || !arguments || !arguments[0] ||
        arguments[0]->kind != ATOM_GROUNDED ||
        arguments[0]->ground.gkind != GV_STRING ||
        !arguments[0]->ground.sval ||
        !cetta_decimal_rational_value_v1(
            arguments[0]->ground.sval, &numerator_text, &denominator_text)) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal rational value expects one rational lexeme");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    numerator = atom_bigint(arena, numerator_text);
    denominator = atom_bigint(arena, denominator_text);
    free(numerator_text);
    free(denominator_text);
    if (!numerator || !denominator)
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    fields[0] = denominator;
    fields[1] = atom_symbol(arena, "LNil");
    fields[1] = langdef_expr(arena, "LCons", fields, 2u);
    fields[0] = numerator;
    *out = fields[1] ? langdef_expr(arena, "LCons", fields, 2u) : NULL;
    return *out ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_decimal_real_to_float(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    double value = 0.0;
    Atom *fields[1];
    if (argument_count != 1u || !arguments || !arguments[0] ||
        arguments[0]->kind != ATOM_GROUNDED ||
        arguments[0]->ground.gkind != GV_STRING ||
        !arguments[0]->ground.sval) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal real conversion expects one real lexeme");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    if (!cetta_decimal_real_double_v1(arguments[0]->ground.sval, &value)) {
        *out = atom_symbol(arena, "LangDef:NoFloat");
        return *out ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                    : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    fields[0] = atom_float(arena, value);
    *out = fields[0] ? langdef_expr(arena, "LangDef:Float", fields, 1u) : NULL;
    return *out ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
}

static CettaDeterministicPrimitiveResultV1 langdef_primitive_decimal_real_to_canonical(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    char *canonical = NULL;
    if (argument_count != 1u || !arguments || !arguments[0] ||
        arguments[0]->kind != ATOM_GROUNDED ||
        arguments[0]->ground.gkind != GV_STRING ||
        !arguments[0]->ground.sval ||
        !cetta_decimal_real_canonical_v1(
            arguments[0]->ground.sval, &canonical)) {
        (void)langdef_set_error(
            error, error_size,
            "deterministic decimal real value expects one real lexeme");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    *out = atom_string(arena, canonical);
    free(canonical);
    return *out ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
}

/* The codepoints from a first to a last, both included, as an LCons/LNil
 * list: a range of Unicode codepoints, 0 to 0x10FFFF, in order. */
static CettaDeterministicPrimitiveResultV1 langdef_primitive_codepoint_range(
    const char *head, Atom *const *arguments, uint32_t argument_count,
    Arena *arena, Atom **out, char *error, size_t error_size) {
    (void)head;
    if (argument_count != 2u || !arguments || !arguments[0] || !arguments[1] ||
        arguments[0]->kind != ATOM_GROUNDED ||
        arguments[0]->ground.gkind != GV_INT ||
        arguments[1]->kind != ATOM_GROUNDED ||
        arguments[1]->ground.gkind != GV_INT ||
        arguments[0]->ground.ival < 0 ||
        arguments[1]->ground.ival > 0x10FFFF ||
        arguments[0]->ground.ival > arguments[1]->ground.ival) {
        (void)langdef_set_error(
            error, error_size,
            "codepoint range expects two ordered codepoints from 0 to 0x10FFFF");
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    }
    Atom *list = atom_symbol(arena, "LNil");
    for (int64_t cp = arguments[1]->ground.ival;
         list && cp >= arguments[0]->ground.ival; cp--) {
        Atom *fields[2] = {atom_int(arena, cp), list};
        list = fields[0] ? langdef_expr(arena, "LCons", fields, 2u) : NULL;
    }
    *out = list;
    return list ? CETTA_DETERMINISTIC_PRIMITIVE_V1_HANDLED
                : CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
}

/* The structural data primitives of LangDef programs, with the class of each
 * value, the vocabulary the loader's descent check reads.  Source equations
 * own all traversal, lookup policy and interpretation of the resulting list
 * or equality. */
typedef struct {
    const char *name;
    CettaDeterministicPrimitiveClassV1 class_;
    LangdefPrimitiveHandler handler;
} LangdefPrimitiveEntry;

static const LangdefPrimitiveEntry langdef_primitives[] = {
    {"langdef:expression->list", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_PRESERVING,
     langdef_primitive_expression_to_list},
    {"langdef:expression-or-single->list", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_STRUCTURE,
     langdef_primitive_expression_or_single_to_list},
    {"langdef:value-view", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_PRESERVING,
     langdef_primitive_value_view},
    {"langdef:list->expression", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_PRESERVING,
     langdef_primitive_list_to_expression},
    {"langdef:list->list-value", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_PRESERVING,
     langdef_primitive_list_to_expression},
    {"langdef:ground-equal", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_ATOM,
     langdef_primitive_ground_equal},
    {"+", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_ATOM,
     langdef_primitive_arithmetic},
    {"<", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_ATOM,
     langdef_primitive_arithmetic},
    {"langdef:string->codepoints", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_STRUCTURE,
     langdef_primitive_string_to_codepoints},
    {"langdef:codepoints->string", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_ATOM,
     langdef_primitive_codepoints_to_string},
    {"langdef:codepoints->symbol", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_ATOM,
     langdef_primitive_codepoints_to_symbol},
    {"langdef:symbol->codepoints", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_STRUCTURE,
     langdef_primitive_symbol_to_codepoints},
    {"langdef:decimal-integer->number", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_ATOM,
     langdef_primitive_decimal_integer_to_number},
    {"langdef:decimal-rational->parts", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_STRUCTURE,
     langdef_primitive_decimal_rational_to_parts},
    {"langdef:decimal-rational->value", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_STRUCTURE,
     langdef_primitive_decimal_rational_to_value},
    {"langdef:decimal-real->float", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_STRUCTURE,
     langdef_primitive_decimal_real_to_float},
    {"langdef:decimal-real->canonical", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_ATOM,
     langdef_primitive_decimal_real_to_canonical},
    {"langdef:codepoint-range", CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_STRUCTURE,
     langdef_primitive_codepoint_range},
};

static const LangdefPrimitiveEntry *langdef_primitive_entry(const char *head) {
    for (size_t index = 0u;
         index < sizeof(langdef_primitives) / sizeof(langdef_primitives[0]);
         index++) {
        if (strcmp(head, langdef_primitives[index].name) == 0)
            return &langdef_primitives[index];
    }
    return NULL;
}

CettaDeterministicPrimitiveResultV1
langdef_deterministic_equation_primitive(
    void *context, const char *head, Atom *const *arguments,
    uint32_t argument_count, Arena *arena, Atom **out,
    char *error, size_t error_size) {
    (void)context;
    if (!head || !arena || !out)
        return CETTA_DETERMINISTIC_PRIMITIVE_V1_FAULT;
    CettaDeterministicPrimitiveResultV1 string_result;
    if (langdef_str_primitive(head, arguments, argument_count, arena, out,
                                 error, error_size, &string_result))
        return string_result;
    /* Structural data primitives only. Source equations own all traversal,
     * lookup policy and interpretation of the resulting list or equality. */
    const LangdefPrimitiveEntry *entry = langdef_primitive_entry(head);
    return entry
        ? entry->handler(head, arguments, argument_count, arena, out,
                         error, error_size)
        : CETTA_DETERMINISTIC_PRIMITIVE_V1_NOT_HANDLED;
}

/* The class of a LangDef primitive's value: a str: operation's from the
 * native table, a structural primitive's from the table above. */
static CettaDeterministicPrimitiveClassV1 langdef_deterministic_equation_class(
    void *context, const char *head, uint32_t argument_count) {
    (void)context;
    (void)argument_count;
    if (!head)
        return CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_NONE;
    if (strncmp(head, "str:", 4u) == 0) {
        const CettaStrNative *native = cetta_str_native(head + 4u);
        if (!native)
            return CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_NONE;
        return native->result == CETTA_STR_RESULT_ATOM
            ? CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_ATOM
            : CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_STRUCTURE;
    }
    const LangdefPrimitiveEntry *entry = langdef_primitive_entry(head);
    return entry ? entry->class_ : CETTA_DETERMINISTIC_PRIMITIVE_CLASS_V1_NONE;
}

const CettaDeterministicVocabularyV1 cetta_langdef_deterministic_vocabulary_v1 = {
    .primitive = langdef_deterministic_equation_primitive,
    .classify = langdef_deterministic_equation_class,
    .context = NULL,
};

CettaDeterministicEquationPlanV1 *
cetta_langdef_deterministic_equations_load_manifest_v1(
    const char *manifest_path, char *reason, size_t reason_size) {
    const char *slash = strrchr(manifest_path, '/');
    const char *manifest_name = slash ? slash + 1 : manifest_path;
    int directory_len = slash ? (int)(slash - manifest_path) + 1 : 0;
    char line[1400];
    char *paths[CETTA_LANGDEF_MAX_EXTENSION_SOURCES] = {0};
    size_t path_len = 0u;
    FILE *manifest;
    CettaDeterministicEquationStatusV1 status;
    CettaDeterministicEquationPlanV1 *plan = NULL;

    reason[0] = '\0';
    manifest = fopen(manifest_path, "r");
    if (!manifest) {
        snprintf(reason, reason_size, "no prepared %s", manifest_name);
        return NULL;
    }
    while (fgets(line, sizeof(line), manifest)) {
        char digest[65];
        char name[256];
        char actual[65];
        char file_error[128];
        size_t full_len;
        if (sscanf(line, "%64s %255s", digest, name) != 2)
            continue;
        if (path_len == CETTA_LANGDEF_MAX_EXTENSION_SOURCES) {
            snprintf(reason, reason_size, "%s lists too many files", manifest_name);
            goto done;
        }
        full_len = (size_t)directory_len + strlen(name) + 1u;
        paths[path_len] = malloc(full_len);
        if (!paths[path_len]) {
            snprintf(reason, reason_size, "manifest allocation failed");
            goto done;
        }
        snprintf(paths[path_len], full_len, "%.*s%s", directory_len,
                 manifest_path, name);
        path_len++;
        if (!cetta_langdef_sha256_file(paths[path_len - 1u], actual, file_error,
                                       sizeof(file_error)) ||
            strcmp(actual, digest) != 0) {
            snprintf(reason, reason_size, "stale prepared file %s", name);
            goto done;
        }
    }
    if (path_len == 0u) {
        snprintf(reason, reason_size, "empty %s", manifest_name);
        goto done;
    }
    if (!cetta_deterministic_equation_plan_v1_load(
            (const char *const *)paths, path_len,
            &cetta_langdef_deterministic_vocabulary_v1, &plan, &status,
            reason, reason_size))
        plan = NULL;
done:
    fclose(manifest);
    for (size_t i = 0u; i < path_len; i++)
        free(paths[i]);
    return plan;
}

#endif
