#include "activation.h"
#include "string_ops.h"
#include "str_natives.h"
#include "utf8.h"

/* The built-ins on text. ISO Prolog takes the text of an atom only, and checks
 * that a list is one before it looks at its elements. SWI-Prolog also takes
 * strings, numbers as they are written, and lists of codes or of characters, and
 * names the first obstacle that it meets. */
typedef CettaText Text;

static Text span(const char *bytes, size_t len) {
    return (Text){bytes, len, NULL};
}
static bool same(Text a, Text b) {
    return a.len == b.len && (a.bytes == b.bytes || !memcmp(a.bytes, b.bytes, a.len));
}
bool pl_is_code(const Atom *v, uint32_t *c) {
    if (!pl_is_int64(v) || (uint64_t)v->ground.ival > 0x10ffff)
        return false;
    *c = (uint32_t)v->ground.ival;
    return cetta_utf8_scalar_valid(*c);
}
bool pl_is_character(Pl *p, const Atom *v, uint32_t *c) {
    if (v->kind != ATOM_SYMBOL)
        return false;
    Text t = symbol_text(p->symbols, atom_symbol_current_id(v));
    uint32_t width;
    return cetta_utf8_decode_one((const uint8_t *)t.bytes, t.len, 0, c, &width) && width == t.len;
}
bool pl_unrepresentable(Pl *p, Name type, Atom *x) {
    return pl_fault(p, unary(p, "representation_error", unary(p, type, pl_fault_culprit(p, x))));
}
static bool code_argument(Pl *p, Atom *x, uint32_t *c) {
    Atom *v = pl_value(p, x);
    if (pl_is_code(v, c))
        return true;
    if (!pl_is_int64(v) && !pl_is_bigint(v))
        return pl_atom_type(p, "integer", x);
    if (!pl_swi(p))
        return pl_error(p, "representation_error", "character_code", NULL);
    return pl_is_int64(v) && v->ground.ival == (int32_t)v->ground.ival
               ? pl_atom_type(p, "character_code", x) : pl_unrepresentable(p, "int", x);
}
static bool character_argument(Pl *p, Atom *x, uint32_t *c) {
    return pl_is_character(p, pl_value(p, x), c) || pl_atom_type(p, "character", x);
}
static const size_t ANY = PL_ANY_COUNT, MANY = PL_ANY_COUNT - 1;
bool pl_int_argument(Pl *p, Atom *x, int64_t *n) {
    Atom *v = pl_scan_resolve(p, x);
    *n = pl_is_int64(v) ? v->ground.ival : 0;
    if (pl_swi(p) && (pl_is_bigint(v) || *n != (int)*n))
        return pl_unrepresentable(p, "int", x);
    return pl_is_int64(v) || pl_atom_type(p, "integer", x);
}
bool pl_natural(Pl *p, Atom *x, size_t *n) {
    Atom *v = pl_scan_resolve(p, x);
    bool big = pl_is_bigint(v);
    *n = ANY;
    if (v->kind == ATOM_VAR)
        return true;
    if (!big && !pl_is_int64(v))
        return pl_atom_type(p, "integer", x);
    if (big ? *pl_exact_text(p, v, &p->scratch) == '-' : v->ground.ival < 0)
        return pl_atom_domain(p, "not_less_than_zero", x);
    *n = big ? MANY : (size_t)v->ground.ival;
    return true;
}
bool pl_count_argument(Pl *p, Atom *x, size_t *n) {
    if (!pl_natural(p, x, n))
        return false;
    if (*n != MANY || !pl_swi(p))
        return true;
    Name digits = pl_exact_text(p, pl_scan_resolve(p, x), &p->scratch);
    size_t width = strlen(digits);
    return width < 20 || (width == 20 && strcmp(digits, "18446744073709551615") <= 0) ||
           pl_unrepresentable(p, "size_t", x);
}

/* A host setting must retain the exact size. A list bound may use
 * the same sentinel for every count too large to reach. */
bool pl_size_argument(Pl *p, Atom *x, size_t *n) {
    Atom *v = pl_value(p, x);
    if (v->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (!pl_count_argument(p, v, n))
        return false;
    if (pl_is_bigint(v))
        *n = strtoull(pl_exact_text(p, v, &p->scratch), NULL, 10);
    return true;
}

Atom *pl_size_atom(Pl *p, size_t n) {
    if (n <= INT64_MAX)
        return pl_integer_atom(p, (int64_t)n);
    char digits[3 * sizeof(size_t) + 1];
    snprintf(digits, sizeof(digits), "%zu", n);
    return pl_require_atom(atom_bigint(&p->run.scan->terms, digits));
}

/* How a number is written. */
static bool number_text(Pl *p, Atom *v, Text *out) {
    if (v->kind != ATOM_GROUNDED)
        return false;
    if (v->ground.gkind == GV_INT) {
        enum { DIGITS = 20 };
        char *end = (char *)pl_raw(&p->scratch, DIGITS) + DIGITS, *s = end;
        uint64_t n = v->ground.ival < 0 ? -(uint64_t)v->ground.ival : (uint64_t)v->ground.ival;
        do
            *--s = (char)('0' + n % 10);
        while (n /= 10);
        if (v->ground.ival < 0)
            *--s = '-';
        *out = span(s, (size_t)(end - s));
        return true;
    }
    Name text;
    if (v->ground.gkind == GV_FLOAT) {
        char *s = pl_raw(&p->scratch, 80);
        pl_float_string(v->ground.fval, 3, s);
        text = s;
    } else if (v->ground.gkind == GV_BIGINT || v->ground.gkind == GV_RATIONAL)
        text = pl_exact_text(p, v, &p->scratch);
    else
        return false;
    *out = span(text, strlen(text));
    return true;
}
/* Where the character after the one at AT begins. */
static size_t following(Text t, size_t at) {
    return (unsigned char)t.bytes[at] < 128 ? at + 1 : cetta_utf8_advance(t.bytes, t.len, at, 1);
}
/* A text that grows in the scratch space. */
/* An empty text has no place. */
static void copy_bytes(char *to, const char *from, size_t n) {
    if (n)
        memcpy(to, from, n);
}
typedef struct {
    char *bytes;
    size_t len, room;
} Growing;
static void append(Pl *p, Growing *g, const char *bytes, size_t n) {
    if (n > g->room - g->len) {
        size_t room = g->room < 32 ? 64 : 2 * g->room;
        g->room = n > room - g->len ? g->len + n : room;
        char *more = pl_raw(&p->scratch, g->room);
        copy_bytes(more, g->bytes, g->len);
        g->bytes = more;
    }
    copy_bytes(g->bytes + g->len, bytes, n);
    g->len += n;
}
static void append_code(Pl *p, Growing *g, uint32_t c) {
    uint8_t bytes[4];
    append(p, g, (const char *)bytes, cetta_utf8_encode(c, bytes));
}
/* A list is one of codes unless its first element is a character. */
static bool list_text(Pl *p, Atom *list, unsigned allow, Name type, Text *out) {
    Growing text = {0};
    PlListWalk walk = pl_walk_list(list);
    PlListPart part = PL_ITEM;
    Atom *item, *wrong = NULL;
    bool chars = false;
    while (!wrong && (part = pl_next_item(p, &walk, &item)) == PL_ITEM) {
        Atom *v = pl_value(p, item);
        uint32_t c;
        bool character = pl_is_character(p, v, &c);
        if (walk.count == 1)
            chars = character;
        if (chars ? character : pl_is_code(v, &c))
            append_code(p, &text, c);
        else
            wrong = item;
    }
    if (!wrong && part == PL_LIST_END) {
        *out = span(text.bytes, text.len);
        return true;
    }
    if (!wrong && part == PL_LIST_OPEN)
        wrong = walk.rest;
    if (!type || (allow & PL_TEXT_OPEN && wrong && pl_is_open(p, wrong)))
        return false;
    if (!wrong || allow & PL_TEXT_WHOLE)
        return pl_atom_type(p, type, list);
    return pl_atom_type(p, chars ? "character" : "character_code", wrong);
}
bool pl_argument_text(Pl *p, Atom *x, unsigned allow, Name type, Text *out) {
    Atom *v = pl_value(p, x);
    if (v->kind == ATOM_SYMBOL && !(allow & PL_TEXT_NO_ATOM)) {
        *out = symbol_text(p->symbols, atom_symbol_current_id(v));
        return true;
    }
    if (pl_is_string(v)) {
        *out = atom_string_text(v);
        return true;
    }
    if (v->kind == ATOM_EXPR && allow & PL_TEXT_LIST)
        return list_text(p, x, allow, type, out);
    return (allow & PL_TEXT_NUMBER && number_text(p, v, out)) || (type && pl_atom_type(p, type, x));
}
/* One byte per character. The trailing zero is outside the returned
 * span. A client of a C string API must also reject interior zeroes. */
bool pl_text_octets(Pl *p, CettaText text, const uint8_t **bytes, size_t *len) {
    uint8_t *out = pl_raw(&p->scratch, text.len + 1);
    size_t n = 0;
    uint32_t c, width;
    for (size_t at = 0; at < text.len; at += width) {
        if (!cetta_utf8_decode_one((const uint8_t *)text.bytes, text.len, at, &c, &width) ||
            c > UINT8_MAX)
            return pl_error(p, "representation_error", "encoding", NULL);
        out[n++] = (uint8_t)c;
    }
    out[n] = 0;
    *bytes = out;
    *len = n;
    return true;
}
Name pl_system_text(Pl *p, Atom *x, unsigned allow, Name type) {
    Text t;
    if (!pl_argument_text(p, x, allow, type, &t))
        return NULL;
    if (t.len && memchr(t.bytes, 0, t.len)) {
        if (type)
            pl_unrepresentable(p, "nul_terminated_string", x);
        return NULL;
    }
    char *text = pl_raw(&p->scratch, t.len + 1);
    if (t.len)
        copy_bytes(text, t.bytes, t.len);
    text[t.len] = 0;
    return text;
}
/* The text of an atom, in SWI-Prolog of anything atomic. */
static bool atomic_text(Pl *p, Atom *x, Name type, Text *out) {
    if (pl_swi(p))
        return pl_argument_text(p, x, PL_TEXT_NUMBER, type, out);
    Atom *v = pl_value(p, x);
    if (v->kind != ATOM_SYMBOL)
        return pl_atom_type(p, type, x);
    *out = symbol_text(p->symbols, atom_symbol_current_id(v));
    return true;
}

Atom *pl_text_atom(Pl *p, bool string, const char *bytes, size_t n) {
    Arena *pool = &p->run.scan->terms;
    /* The atoms of the ASCII characters are kept. */
    Atom **kept = !string && n == 1 && (unsigned char)*bytes < 128
                      ? &p->characters[(unsigned char)*bytes] : NULL;
    if (kept && *kept)
        return *kept;
    /* A program can manufacture names without keeping their text.
     * Repeated reads and symbols from other clients do not contribute
     * to this session's collection request. */
    bool count = !string && !kept && p->agc_margin && p->owns_domain && !p->names.swept;
    SymbolId before = count ? atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire) : 0;
    SymbolId id = string ? 0 : symbol_try_intern_bytes(p->symbols, (const uint8_t *)bytes, n);
    if (count && id >= before && ++p->names.candidates >= p->agc_margin) {
        p->names.swept = atomic_load_explicit(&p->symbols->entry_len, memory_order_acquire);
        pl_ask_collection(p);
    }
    Atom *a = string ? atom_string_n(pool, bytes, n)
              : !id  ? NULL
              : kept ? (*kept = atom_symbol_canonical(id))
                     : atom_symbol_id(pool, id);
    if (!a)
        pl_exhausted();
    return a;
}
Atom *pl_character_atom(Pl *p, uint32_t c) {
    uint8_t bytes[4];
    size_t n = cetta_utf8_encode(c, bytes);
    return pl_text_atom(p, false, (const char *)bytes, n);
}
Atom *pl_integer_atom(Pl *p, int64_t n) {
    Atom *a = atom_int(&p->run.scan->terms, n);
    if (!a)
        pl_exhausted();
    return a;
}
static bool gives_text(Pl *p, Atom *x, bool string, Text t) {
    return meet(p, x, pl_text_atom(p, string, t.bytes, t.len));
}
bool pl_gives_count(Pl *p, Atom *x, size_t n) {
    Atom *v = pl_scan_resolve(p, x);
    return v->kind == ATOM_VAR ? meet(p, x, pl_integer_atom(p, (int64_t)n))
                               : pl_is_int64(v) && v->ground.ival == (int64_t)n;
}
static bool decode(Pl *p, Text t, size_t at, uint32_t *c, uint32_t *width) {
    if (cetta_utf8_decode_one((const uint8_t *)t.bytes, t.len, at, c, width))
        return true;
    pl_error(p, "representation_error", "character", NULL);
    return false;
}
Atom *pl_text_list(Pl *p, Text t, bool codes, Atom *rest) {
    Atom **items = pl_raw(&p->scratch, (t.len + 1) * sizeof(*items)), *known[128];
    if (codes)
        memset(known, 0, sizeof(known));
    size_t n = 0;
    uint32_t c, width;
    for (size_t at = 0; at < t.len; at += width) {
        if (!decode(p, t, at, &c, &width))
            return NULL;
        Atom *item = !codes ? pl_character_atom(p, c) : c < 128 ? known[c] : NULL;
        if (!item)
            item = pl_integer_atom(p, c);
        if (codes && c < 128)
            known[c] = item;
        items[n++] = item;
    }
    return pl_atom_list(p, items, n, rest);
}
static bool gives_list(Pl *p, Atom *x, Text t, bool codes) {
    size_t before = p->run.scan->terms.live_bytes;
    Atom *list = pl_text_list(p, t, codes, NULL);
    if (!list)
        return false;
    pl_list_delivered(p, before, 0);
    return meet(p, x, list);
}
/* In SWI number conversions the first decimal digit chooses one set for
 * the whole number, including a fraction, exponent or denominator. Keep
 * the number reader responsible for all other syntax. ASCII-leading
 * numbers include character codes whose payload must stay unchanged. */
static bool decimal_spelling(char *text, size_t length) {
    size_t pos = 0;
    while (pos < length && (text[pos] == ' ' || (text[pos] >= '\t' && text[pos] <= '\r')))
        ++pos;
    if (pos < length && (text[pos] == '-' || text[pos] == '+'))
        ++pos;
    if (pos == length || (unsigned char)text[pos] < 128u)
        return true;
    uint32_t first, width;
    if (!cetta_utf8_decode_one((const uint8_t *)text, length, pos, &first, &width))
        return false;
    int value = cetta_str_decimal_value(first);
    if (value < 0)
        return false;
    uint32_t zero = first - (uint32_t)value;
    size_t used = pos;
    while (pos < length) {
        uint32_t cp;
        if (!cetta_utf8_decode_one((const uint8_t *)text, length, pos, &cp, &width))
            return false;
        pos += width;
        if (cp - zero < 10u)
            text[used++] = (char)('0' + (cp - zero));
        else if (cp >= 128u || (cp >= '0' && cp <= '9') ||
                 cp == '\'' || cp == 'x' || cp == 'o' || cp == 'b')
            return false;
        else
            text[used++] = (char)cp;
    }
    text[used] = 0;
    return true;
}

/* The number that is written as T, or NULL with an error. A text that is asked
 * whether it is just a number, without space before it, is allowed to be none. */
static Atom *number_in(Pl *p, Text t, bool just) {
    size_t sign = t.len && (*t.bytes == '-' || (*t.bytes == '+' && pl_swi(p))), at = sign;
    int64_t n = 0;
    while (at < t.len && at < sign + 18 && (unsigned char)(t.bytes[at] - '0') < 10)
        n = 10 * n + (t.bytes[at++] - '0');
    if (at > sign && at == t.len)
        return pl_integer_atom(p, *t.bytes == '-' ? -n : n);
    if (just && (!t.len || (unsigned char)*t.bytes <= ' '))
        return NULL;
    ArenaMark before = arena_mark(p->heap);
    /* No number has a zero byte in it. */
    char *text = pl_raw(p->heap, t.len + 1);
    copy_bytes(text, t.bytes, t.len);
    text[t.len && memchr(t.bytes, 0, t.len) ? 0 : t.len] = 0;
    if (pl_swi(p) && !decimal_spelling(text, t.len))
        text[0] = 0;
    Term *value = pl_read_number(p, text);
    Atom *number = value ? pl_capture_term(p, value, &p->run.scan->terms) : NULL;
    if (!value && !just)
        return NULL;
    p->error = NULL;
    arena_reset(p->heap, before);
    return number;
}

/* atom_length/2 and string_length/2. */
bool pl_text_length(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *y = call->args[1];
    Text t;
    if (!(pl_swi(p) ? pl_argument_text(p, x, PL_TEXT_NUMBER | PL_TEXT_LIST, "string", &t)
                    : atomic_text(p, x, "atom", &t)))
        return false;
    Atom *given = pl_scan_resolve(p, y);
    if (given->kind == ATOM_VAR)
        return supply(p, y, pl_integer_atom(p, (int64_t)cetta_text_length(t)), p->cycles);
    if (!pl_is_int64(given) && !pl_is_bigint(given))
        return pl_atom_type(p, "integer", y);
    size_t n;
    return (pl_swi(p) || pl_count_argument(p, y, &n)) && pl_gives_count(p, y, cetta_text_length(t));
}
bool pl_char_code(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *y = call->args[1];
    uint32_t c, code;
    bool given = !pl_is_open(p, x);
    if (given && !character_argument(p, x, &c))
        return false;
    if (given && pl_is_open(p, y))
        return meet(p, y, pl_integer_atom(p, c));
    return code_argument(p, y, &code) && (given ? c == code : meet(p, x, pl_character_atom(p, code)));
}

/* A text X and the list Y of its codes or characters. */
static bool convert_iso(Pl *p, Atom *x, Atom *y, bool codes, bool number) {
    Atom *v = pl_value(p, x), *item;
    bool known = v->kind != ATOM_VAR;
    Text text = {0};
    if (known && !(number ? number_text(p, v, &text) || pl_atom_type(p, "number", x)
                          : atomic_text(p, x, "atom", &text)))
        return false;
    PlListWalk walk = pl_walk_list(y);
    PlListPart end = pl_list_end(p, &walk);
    if (end == PL_NO_LIST)
        return pl_atom_type(p, "list", y);
    bool open = end == PL_LIST_OPEN;
    if (open && !known)
        return pl_instantiation(p);
    Growing other = {0};
    walk = pl_walk_list(y);
    while (pl_next_item(p, &walk, &item) == PL_ITEM) {
        uint32_t c;
        if (pl_is_open(p, item)) {
            open = true;
            continue;
        }
        if (codes ? !code_argument(p, item, &c) : !character_argument(p, item, &c))
            return false;
        append_code(p, &other, c);
    }
    /* A complete list is read even if the number is known. */
    if (open)
        return known ? gives_list(p, y, text, codes) : pl_instantiation(p);
    if (!number)
        return known ? same(text, span(other.bytes, other.len))
                     : gives_text(p, x, false, span(other.bytes, other.len));
    Atom *value = number_in(p, span(other.bytes, other.len), false);
    return value && meet(p, x, value);
}
static bool convert_swi(Pl *p, Atom *x, Atom *y, bool codes, bool number, bool string) {
    Atom *v = pl_value(p, x);
    bool known = v->kind != ATOM_VAR, list = !pl_is_open(p, y);
    Text text = {0}, other;
    if (known && number && !number_text(p, v, &text))
        return pl_atom_type(p, "number", x);
    /* A list with a variable is no text yet. */
    if (known && !number &&
        !(known = pl_argument_text(p, x, string ? PL_TEXT_NUMBER | PL_TEXT_LIST | PL_TEXT_OPEN : PL_TEXT_NUMBER,
                          string ? "string" : "atom", &text)) && p->error)
        return false;
    if (known && string && list && pl_argument_text(p, y, PL_TEXT_NUMBER | PL_TEXT_LIST, NULL, &other))
        return same(text, other);
    if (known && (string || !list))
        return gives_list(p, y, text, codes);
    if (!pl_argument_text(p, y, PL_TEXT_LIST | PL_TEXT_NO_ATOM | (known ? PL_TEXT_OPEN : 0), "list", &other))
        return !p->error && gives_list(p, y, text, codes);
    if (number) {
        Atom *value = number_in(p, other, false);
        return value && meet(p, x, value);
    }
    if (!known)
        return gives_text(p, x, string, other);
    return v->kind == ATOM_SYMBOL ? same(text, other) : gives_list(p, y, text, codes);
}
bool pl_text_items(Pl *p, const PlCall *call) {
    unsigned as = call->signature->variant;
    bool codes = as & PL_CODES, number = as & PL_NUMBERS;
    return pl_swi(p) ? convert_swi(p, call->args[0], call->args[1], codes, number, as & PL_STRINGS)
                     : convert_iso(p, call->args[0], call->args[1], codes, number);
}
/* name/2: the codes of a constant, or the number or else the atom that they spell. */
bool pl_name_codes(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *y = call->args[1];
    bool known = !pl_is_open(p, x);
    Text text = {0}, other;
    if (known && !pl_argument_text(p, x, PL_TEXT_NUMBER, "atomic", &text))
        return false;
    if (known && pl_is_open(p, y))
        return gives_list(p, y, text, true);
    if (!pl_argument_text(p, y, PL_TEXT_LIST | PL_TEXT_NO_ATOM | (known ? PL_TEXT_OPEN : 0), "list", &other))
        return !p->error && gives_list(p, y, text, true);
    Atom *list = pl_value(p, y);
    if (known && same(text, other) && list->kind == ATOM_EXPR &&
        (list->expr.len < 3 || pl_is_int64(pl_value(p, list->expr.elems[1]))))
        return true;
    Atom *number = number_in(p, other, true);
    return number ? meet(p, x, number) : gives_text(p, x, false, other);
}
bool pl_atom_number(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *y = call->args[1], *v = pl_value(p, x);
    Text text;
    if (v->kind == ATOM_SYMBOL || pl_is_string(v)) {
        Atom *number = pl_argument_text(p, x, 0, NULL, &text) ? number_in(p, text, true) : NULL;
        return number && meet(p, y, number);
    }
    if (pl_is_open(p, y))
        return pl_atom_type(p, "atom", x);
    return (number_text(p, pl_value(p, y), &text) || pl_atom_type(p, "number", y)) &&
           gives_text(p, x, false, text);
}
bool pl_string_number(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *y = call->args[1];
    bool known = !pl_is_open(p, x);
    Text text;
    if (known && !number_text(p, pl_value(p, x), &text))
        return pl_atom_type(p, "number", x);
    if (known && pl_is_open(p, y))
        return gives_text(p, y, true, text);
    unsigned allow = PL_TEXT_LIST | PL_TEXT_NO_ATOM | PL_TEXT_WHOLE | (known ? PL_TEXT_OPEN : 0);
    Atom *number = pl_argument_text(p, y, allow, "string", &text) ? number_in(p, text, true) : NULL;
    return number && meet(p, x, number);
}
/* atom_string(Atom, String), and string_to_atom/2 with the arguments reversed. */
bool pl_same_text(Pl *p, const PlCall *call) {
    enum { ANY_TEXT = PL_TEXT_NUMBER | PL_TEXT_LIST | PL_TEXT_WHOLE };
    bool reversed = call->signature->variant & PL_REVERSED;
    Atom *atom = call->args[reversed], *string = call->args[!reversed];
    Text text, other;
    bool known = pl_argument_text(p, atom, ANY_TEXT, NULL, &text);
    if (known && pl_is_open(p, string))
        return gives_text(p, string, true, text);
    if (pl_argument_text(p, string, ANY_TEXT, NULL, &other))
        return known ? same(text, other) : pl_is_open(p, atom) && gives_text(p, atom, false, other);
    return !known && (pl_is_open(p, string) ? pl_atom_type(p, "atom", atom)
                                            : pl_atom_type(p, "string", string));
}
bool pl_text_to_string(Pl *p, const PlCall *call) {
    Atom *x = call->args[0], *y = call->args[1], *v = pl_value(p, x);
    Text text, other;
    if (pl_is_string(v))
        return meet(p, y, v);
    if (!pl_argument_text(p, x, PL_TEXT_LIST, "text", &text))
        return false;
    if (pl_is_open(p, y))
        return gives_text(p, y, true, text);
    return pl_argument_text(p, y, PL_TEXT_NUMBER | PL_TEXT_LIST, NULL, &other) && same(text, other);
}
/* upcase_atom/2, downcase_atom/2, string_upper/2 and string_lower/2. */
bool pl_text_case(Pl *p, const PlCall *call) {
    bool upper = call->signature->variant & PL_CAPITALS;
    bool string = call->signature->variant & PL_STRINGS;
    Atom *y = call->args[1];
    Text t, other;
    if (!pl_argument_text(p, call->args[0], PL_TEXT_NUMBER, "string", &t))
        return false;
    /* The other form of a character takes at most 4 bytes. */
    char *bytes = pl_raw(&p->scratch, 4 * t.len + 1);
    size_t n = 0;
    uint32_t c, width;
    for (size_t at = 0; at < t.len; at += width) {
        if (!decode(p, t, at, &c, &width))
            return false;
        n += cetta_utf8_encode(pl_change_case(c, upper), (uint8_t *)bytes + n);
    }
    if (pl_is_open(p, y))
        return gives_text(p, y, string, span(bytes, n));
    return pl_argument_text(p, y, PL_TEXT_NUMBER, string ? "string" : "atom", &other) &&
           same(span(bytes, n), other);
}

/* atom_concat/3 and string_concat/3. The position is where the text is divided.
 * atomic_concat/3 only joins. */
bool pl_text_concat(Pl *p, const PlCall *call) {
    Atom *const *args = call->args;
    bool string = call->signature->variant & PL_STRINGS, known[3];
    Text part[3] = {0};
    for (unsigned i = 0; i < 3; ++i) {
        known[i] = !pl_is_open(p, args[i]);
        if (known[i] && !atomic_text(p, args[i], pl_swi(p) ? "string" : "atom", &part[i]))
            return false;
    }
    Text left = part[0], right = part[1], all = part[2];
    if (known[0] && known[1]) {
        size_t n = left.len + right.len;
        if (known[2])
            return all.len == n && !memcmp(all.bytes, left.bytes, left.len) &&
                   !memcmp(all.bytes + left.len, right.bytes, right.len);
        char *bytes = pl_raw(&p->scratch, n + 1);
        copy_bytes(bytes, left.bytes, left.len);
        copy_bytes(bytes + left.len, right.bytes, right.len);
        return gives_text(p, args[2], string, span(bytes, n));
    }
    if (!known[2] || call->signature->variant & PL_JOINS)
        return pl_instantiation(p);
    if (known[0])
        return left.len <= all.len && !memcmp(all.bytes, left.bytes, left.len) &&
               gives_text(p, args[1], string, span(all.bytes + left.len, all.len - left.len));
    size_t at = known[1] ? all.len - right.len : call->position;
    if (known[1])
        return right.len <= all.len && !memcmp(all.bytes + at, right.bytes, right.len) &&
               gives_text(p, args[0], string, span(all.bytes, at));
    /* A shared variable permits only the midpoint. Equal byte halves
     * of valid text necessarily meet at a character boundary. */
    if (pl_identical(p, args[0], args[1])) {
        size_t half = all.len / 2;
        return !(all.len & 1) && !memcmp(all.bytes, all.bytes + half, half) &&
               gives_text(p, args[0], string, span(all.bytes, half));
    }
    if (at < all.len)
        pl_further(p, call, following(all, at));
    return gives_text(p, args[0], string, span(all.bytes, at)) &&
           gives_text(p, args[1], string, span(all.bytes + at, all.len - at));
}

/* sub_atom/5 and sub_string/5 with a given PART. It begins at a given distance
 * from an end of the text, or is looked for from the position, a byte, on. */
static bool slice_with(Pl *p, const PlCall *call, Text t, Text part, const size_t *given) {
    size_t before = given[0], after = given[2], k = cetta_text_length(part), n, at;
    if (part.len > t.len || (given[1] != ANY && given[1] != k))
        return false;
    if (before == ANY && after == ANY) {
        CettaByteMatches next = cetta_byte_matches(t.bytes + call->position, t.len - call->position,
                                                   part.bytes, part.len);
        const char *hit = cetta_byte_match_next(&next, true);
        if (!hit)
            return false;
        at = (size_t)(hit - t.bytes);
        size_t on = at < t.len ? following(t, at) : t.len + 1;
        if (on <= t.len && t.len - on >= part.len)
            pl_further(p, call, on);
        before = cetta_text_position(t, at);
        n = cetta_text_length(t);
    } else {
        n = cetta_text_length(t);
        if (before == ANY) {
            if (after > n || k > n - after)
                return false;
            before = n - after - k;
        } else if (before > n)
            return false;
        at = cetta_text_offset(t, before);
        if (part.len > t.len - at || memcmp(t.bytes + at, part.bytes, part.len))
            return false;
    }
    return pl_gives_count(p, call->args[1], before) && pl_gives_count(p, call->args[2], k) &&
           pl_gives_count(p, call->args[3], n - before - k);
}
/* The same without one. What the arguments leave open is counted by the position. */
static bool slice_at(Pl *p, const PlCall *call, Text t, const size_t *given, bool string) {
    size_t before = given[0], k = given[1], after = given[2], n = cetta_text_length(t);
    uint64_t position = call->position, on = position + 1;
    bool more = false;
    if ((before != ANY && before > n) || (k != ANY && k > n) || (after != ANY && after > n))
        return false;
    if (before != ANY && k == ANY && after == ANY) {
        k = position;
        more = k < n - before;
    } else if (before == ANY && k != ANY && after == ANY) {
        before = position;
        more = before < n - k;
    } else if (before == ANY && k == ANY && after != ANY) {
        before = position;
        k = n - after - before;
        more = k > 0;
    } else if (before == ANY && k == ANY) {
        before = position / (n + 1);
        k = position % (n + 1);
        more = before < n;
        if (k == n - before)
            on = (before + 1) * (n + 1);
    } else if (before == ANY) {
        if (k > n - after)
            return false;
        before = n - after - k;
    } else if (k == ANY) {
        if (after > n - before)
            return false;
        k = n - before - after;
    } else if (k > n - before)
        return false;
    if (more)
        pl_further(p, call, on);
    size_t at = cetta_text_offset(t, before);
    size_t end = t.places && k > CETTA_TEXT_STRIDE ? cetta_text_offset(t, before + k)
                                                   : cetta_utf8_advance(t.bytes, t.len, at, k);
    return pl_gives_count(p, call->args[1], before) && pl_gives_count(p, call->args[2], k) &&
           pl_gives_count(p, call->args[3], n - before - k) &&
           gives_text(p, call->args[4], string, span(t.bytes + at, end - at));
}
bool pl_text_slice(Pl *p, const PlCall *call) {
    Atom *const *args = call->args;
    bool string = call->signature->variant & PL_STRINGS;
    Name type = string ? "string" : "atom";
    Text t, part;
    size_t given[3];
    if (!atomic_text(p, args[0], type, &t))
        return false;
    for (unsigned i = 0; i < 3; ++i)
        if (!pl_count_argument(p, args[i + 1], &given[i]))
            return false;
    if (pl_is_open(p, args[4]))
        return slice_at(p, call, t, given, string);
    return atomic_text(p, args[4], type, &part) && slice_with(p, call, t, part, given);
}
/* sub_atom_icasechk(Text, Start, Part): the first place of the part, in which a small
 * letter also stands for the capital. */
bool pl_text_place(Pl *p, const PlCall *call) {
    Atom *const *args = call->args;
    Text t, part;
    size_t start;
    if (!pl_count_argument(p, args[1], &start) ||
        !pl_argument_text(p, args[2], PL_TEXT_NUMBER | PL_TEXT_LIST, "string", &part) ||
        !pl_argument_text(p, args[0], PL_TEXT_NUMBER | PL_TEXT_LIST, "string", &t))
        return false;
    size_t i = start == ANY ? 0 : start, from = cetta_text_offset(t, i);
    if (start != ANY && start > cetta_text_length(t))
        return false;
    for (;; ++i, from = following(t, from)) {
        size_t at = from, j = 0;
        uint32_t c, wanted, width, step;
        while (j < part.len && at < t.len) {
            if (!decode(p, t, at, &c, &width) || !decode(p, part, j, &wanted, &step))
                return false;
            if (c != wanted && pl_change_case(c, false) != wanted)
                break;
            at += width;
            j += step;
        }
        if (j == part.len)
            return pl_gives_count(p, args[1], i);
        if (start != ANY || from >= t.len)
            return false;
    }
}
/* string_code/3 and get_string_code/3. The position counts the characters before. */
bool pl_string_code(Pl *p, const PlCall *call) {
    Atom *const *args = call->args, *index = pl_value(p, args[0]), *code = pl_value(p, args[2]);
    bool inside = call->signature->variant & PL_INSIDE;
    Text t;
    size_t i;
    uint32_t c, wanted, width;
    if (!pl_argument_text(p, args[1], inside ? PL_TEXT_NUMBER | PL_TEXT_LIST : PL_TEXT_LIST, "string", &t))
        return false;
    if (inside && pl_is_bigint(index))
        return pl_unrepresentable(p, "int64_t", args[0]);
    if (inside && pl_is_int64(index)) {
        size_t n = cetta_text_length(t);
        if (index->ground.ival < 1 || (uint64_t)index->ground.ival > n)
            return pl_fault(p, binary(p, "domain_error",
                                      binary(p, "range", integer(p, 1), integer(p, (int64_t)n)),
                                      pl_fault_culprit(p, args[0])));
    }
    if (inside && index->kind == ATOM_VAR)
        return pl_instantiation(p);
    if (!pl_count_argument(p, args[0], &i))
        return false;
    if (i != ANY) {
        size_t at = i ? cetta_text_offset(t, i - 1) : t.len;
        return at < t.len && decode(p, t, at, &c, &width) && meet(p, args[2], pl_integer_atom(p, c));
    }
    bool given = code->kind != ATOM_VAR;
    if (given && !pl_is_character(p, code, &wanted) && !pl_is_code(code, &wanted))
        return pl_atom_type(p, pl_is_int64(code) && code->ground.ival == (int32_t)code->ground.ival
                                   ? "character_code" : "character", args[2]);
    i = call->position;
    for (size_t at = cetta_text_offset(t, i); at < t.len; at += width, ++i) {
        if (!decode(p, t, at, &c, &width))
            return false;
        if (given && c != wanted)
            continue;
        if (at + width < t.len)
            pl_further(p, call, i + 1);
        return pl_gives_count(p, args[0], i + 1) && (given || meet(p, args[2], pl_integer_atom(p, c)));
    }
    return false;
}

typedef struct {
    Atom **at;
    size_t count, room;
} Items;
static void add(Pl *p, Items *items, Atom *a) {
    if (items->count == items->room) {
        items->room = items->room ? 2 * items->room : 16;
        Atom **more = pl_raw(&p->scratch, items->room * sizeof(*more));
        if (items->count)
            memcpy(more, items->at, items->count * sizeof(*more));
        items->at = more;
    }
    items->at[items->count++] = a;
}
/* atomic_list_concat/2 and /3, atomics_to_string/2 and /3. With a separator, a
 * list that is not complete is what the text is split into; but no string is
 * for an element that is unknown. */
bool pl_text_join(Pl *p, const PlCall *call) {
    Atom *const *args = call->args, *item;
    bool string = call->signature->variant & PL_STRINGS, separated = call->signature->arity == 3;
    Atom *result = args[separated ? 2 : 1];
    Text separator = span("", 0), part;
    if (separated && !pl_argument_text(p, args[1], PL_TEXT_NUMBER, "text", &separator))
        return false;
    Growing text = {0};
    PlListWalk walk = pl_walk_list(args[0]);
    PlListPart next;
    while ((next = pl_next_item(p, &walk, &item)) == PL_ITEM && !pl_is_open(p, item)) {
        if (!pl_argument_text(p, item, PL_TEXT_NUMBER, "text", &part))
            return false;
        if (walk.count > 1)
            append(p, &text, separator.bytes, separator.len);
        append(p, &text, part.bytes, part.len);
    }
    if (next == PL_LIST_END)
        return gives_text(p, result, string, span(text.bytes, text.len));
    if (next == PL_NO_LIST)
        return pl_atom_type(p, "list", walk.rest);
    if (!separated || (string && next == PL_ITEM))
        return pl_instantiation(p);
    if (!separator.len)
        return pl_atom_domain(p, "non_empty_atom", args[1]);
    if (pl_is_open(p, result))
        return pl_instantiation(p);
    if (!pl_argument_text(p, result, PL_TEXT_NUMBER, "string", &part))
        return false;
    CettaByteMatches ends = cetta_byte_matches(part.bytes, part.len, separator.bytes, separator.len);
    Items fields = {0};
    for (const char *from = part.bytes, *last = from + part.len, *end = from; end;) {
        end = cetta_byte_match_next(&ends, false);
        add(p, &fields, pl_text_atom(p, false, from, (size_t)((end ? end : last) - from)));
        from = end ? end + separator.len : last;
    }
    return meet(p, args[0], pl_atom_list(p, fields.at, fields.count, NULL));
}

/* The characters of a text as a set. */
typedef struct {
    Text text;
    uint64_t ascii[2];
    bool more;
} Set;
static Set set_of(Text t) {
    Set set = {.text = t};
    for (size_t i = 0; i < t.len; ++i) {
        unsigned char c = (unsigned char)t.bytes[i];
        if (c < 128)
            set.ascii[c >> 6] |= UINT64_C(1) << (c & 63);
        else
            set.more = true;
    }
    return set;
}
/* The width of the character at AT if the set has it, else 0. */
static size_t member(const Set *set, Text t, size_t at) {
    unsigned char first = (unsigned char)t.bytes[at];
    if (first < 128)
        return set->ascii[first >> 6] >> (first & 63) & 1;
    if (!set->more)
        return 0;
    size_t width = following(t, at) - at;
    CettaByteMatches found = cetta_byte_matches(set->text.bytes, set->text.len, t.bytes + at, width);
    return cetta_byte_match_next(&found, false) ? width : 0;
}
/* A maximal prefix of codes outside a string's character set. Both
 * outputs must be private. A failed inspection, including exhausting
 * the local buffer, returns to the relational grammar before any bind.
 * The first separator stays in the suffix, with its original identity. */
bool pl_code_prefix(Pl *p, const PlCall *call) {
    if (p->debug || p->run.counted || p->budget >= 0)
        return false;
    Atom *const *args = call->args;
    Atom *stops = pl_scan_resolve(p, args[0]), *list = pl_scan_resolve(p, args[2]);
    unsigned left = PL_GROUND_LOOK;
    if (!pl_is_string(stops) || atom_is_rational_value(list) || !pl_known_ground(p, list, &left))
        return false;
    Atom *text = pl_scan_resolve(p, args[1]), *tail = pl_scan_resolve(p, args[3]);
    if (text->kind != ATOM_VAR || tail->kind != ATOM_VAR || var_id_eq(text->var_id, tail->var_id) ||
        pl_is_awaited(p, text) || pl_is_awaited(p, tail))
        return false;
    Set ends = set_of(atom_string_text(stops));
    Atom *items[PL_CODE_PREFIX_MAX], *rest, *item;
    size_t n = 0;
    PlListWalk walk = pl_walk_list(list);
    for (;;) {
        rest = pl_scan_resolve(p, walk.rest);
        PlListPart part = pl_next_item(p, &walk, &item);
        if (part == PL_LIST_END)
            break;
        uint32_t c;
        if (part != PL_ITEM)
            return false;
        item = pl_scan_resolve(p, item);
        if (!pl_is_code(item, &c))
            return false;
        if (c < 128) {
            if ((ends.ascii[c >> 6] >> (c & 63)) & 1)
                break;
        } else if (ends.more) {
            uint8_t bytes[4];
            size_t width = cetta_utf8_encode(c, bytes);
            if (member(&ends, span((const char *)bytes, width), 0))
                break;
        }
        if (n == PL_CODE_PREFIX_MAX)
            return false;
        items[n++] = item;
    }
    return meet(p, text, pl_atom_list(p, items, n, NULL)) && meet(p, tail, rest);
}
/* Without the characters of SET at its ends. */
static void strip(const Set *set, Text t, size_t *from, size_t *end) {
    size_t width;
    while (*from < *end && (width = member(set, t, *from)))
        *from += width;
    while (*from < *end) {
        size_t last = *end - 1;
        while (last > *from && ((unsigned char)t.bytes[last] & 0xc0) == 0x80)
            --last;
        if (!member(set, t, last))
            break;
        *end = last;
    }
}
/* Of several separators in a row that are padding, too, only the first counts. */
bool pl_split_string(Pl *p, const PlCall *call) {
    Text text[3];
    for (unsigned i = 0; i < 3; ++i)
        if (!pl_argument_text(p, call->args[i], PL_TEXT_LIST, "string", &text[i]))
            return false;
    PlListWalk walk = pl_walk_list(call->args[3]);
    Atom *item;
    if (pl_next_item(p, &walk, &item) == PL_NO_LIST)
        return pl_atom_type(p, "list", call->args[3]);
    Text t = text[0];
    Set separators = set_of(text[1]), pad = set_of(text[2]);
    size_t from = 0, end = t.len;
    Items fields = {0};
    strip(&pad, t, &from, &end);
    for (;;) {
        size_t stop = from, width = 0;
        while (stop < end && !(width = member(&separators, t, stop)))
            stop = following(t, stop);
        size_t start = from, last = stop;
        strip(&pad, t, &start, &last);
        add(p, &fields, pl_text_atom(p, true, t.bytes + start, last - start));
        if (stop == end)
            break;
        from = stop + width;
        for (width = member(&pad, t, stop); width && from < end; from += width)
            width = member(&pad, t, from);
    }
    return meet(p, call->args[3], pl_atom_list(p, fields.at, fields.count, NULL));
}
/* $text(X, Allowed, Type, String): the conversion itself, for the library. */
bool pl_text_argument(Pl *p, const PlCall *call) {
    Atom *const *args = call->args, *allow = pl_value(p, args[1]), *type = pl_value(p, args[2]);
    if (!pl_is_int64(allow))
        return pl_atom_type(p, "integer", args[1]);
    if (type->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", args[2]);
    Atom *v = pl_value(p, args[0]);
    Text t;
    return pl_argument_text(p, args[0], (unsigned)allow->ground.ival, pl_symbol_spelling(p, atom_symbol_current_id(type)), &t) &&
           (pl_is_string(v) ? meet(p, args[3], v) : gives_text(p, args[3], true, t));
}

/* The same for the built-ins that still read an image of their call. */
int pl_character(Pl *p, Term *x, bool codes) {
    if (codes) {
        if (pl_tag(x) != INTEGER) {
            pl_type(p, "integer", x);
            return -1;
        }
        if (pl_i64(x) < 0 || pl_i64(x) > 0x10ffff || (pl_i64(x) >= 0xd800 && pl_i64(x) <= 0xdfff)) {
            if (pl_swi(p))
                pl_type(p, "character_code", x);
            else
                pl_error(p, "representation_error", "character_code", NULL);
            return -1;
        }
        return pl_i64(x);
    }
    if (is_atom(x)) {
        const char *s = pl_name(x);
        int c = pl_code(&s);
        if (c >= 0 && !*s)
            return c;
    }
    pl_type(p, "character", x);
    return -1;
}
/* Reader spellings escape U+0000 internally. The host leaf itself uses
 * normal UTF-8 bytes with an explicit length. Neither conversion interns
 * the string as a symbol. */
Name pl_string_spelling(Pl *p, Term *value) {
    Atom *text = pl_leaf_atom(value);
    size_t n = atom_string_len(text);
    const char *s = text->ground.sval;
    if (!memchr(s, 0, n))
        return s;
    if (n > (SIZE_MAX - 1) / 2)
        pl_exhausted();
    char *start = pl_raw(p->heap, 2 * n + 1), *out = start;
    for (size_t i = 0; i < n; i++) {
        if (s[i])
            *out++ = s[i];
        else {
            *out++ = (char)0xc0;
            *out++ = (char)0x80;
        }
    }
    *out = 0;
    return start;
}
Term *pl_string_text(Pl *p, Name name) {
    size_t n = strlen(name);
    if (strchr(name, 0xc0)) {
        char *data = pl_raw(p->heap, n);
        n = 0;
        while (*name) {
            if (!strncmp(name, "\xc0\x80", 2)) {
                data[n++] = 0;
                name += 2;
            } else
                data[n++] = *name++;
        }
        name = data;
    }
    return pl_owned_leaf(p, atom_string_n(p->heap, name, n));
}
/* The first element tells whether a list is one of characters or of codes. */
static Name cell_text(Pl *p, Term *list, unsigned allow, const char *type) {
    size_t n;
    Term *tail = pl_list_tail(list, &n, true), *xs = list, *wrong = NULL;
    if (!tail)
        return type ? pl_type(p, type, list), NULL : NULL;
    char *text = pl_raw(p->heap, 4 * n + 1), *end = text;
    bool chars = false;
    for (size_t i = 0; i < n && !wrong; i++) {
        Term *x = arg(xs, 0);
        xs = arg(xs, 1);
        int64_t c = -1;
        if (is_atom(x) && (chars || !i)) {
            Name s = pl_name(x);
            c = *s ? pl_code(&s) : -1;
            if (*s)
                c = -1;
            else
                chars = true;
        } else if (pl_tag(x) == INTEGER && !chars)
            c = pl_i64(x);
        if (c < 0 || c > 0x10ffff || (c >= 0xd800 && c <= 0xdfff))
            wrong = x;
        else {
            pl_utf8(end, (uint32_t)c);
            end += strlen(end);
        }
    }
    *end = 0;
    if (!wrong && pl_tag(tail) == VARIABLE)
        wrong = tail;
    if (!wrong)
        return text;
    if (type && !(allow & PL_TEXT_OPEN && pl_tag(wrong) == VARIABLE)) {
        bool whole = allow & PL_TEXT_WHOLE;
        pl_type(p, whole ? type : chars ? "character" : "character_code", whole ? list : wrong);
    }
    return NULL;
}
Name pl_text_of(Pl *p, Term *x, unsigned allow, const char *type) {
    if (is_atom(x) && !(allow & PL_TEXT_NO_ATOM))
        return pl_name(x);
    if (pl_tag(x) == PL_TEXT_STRING)
        return pl_string_spelling(p, x);
    if (allow & PL_TEXT_LIST && (pl_is_cell(p, x) || pl_is_nil(p, x)))
        return cell_text(p, x, allow, type);
    if (allow & PL_TEXT_NUMBER && pl_exact_leaf(pl_tag(x)))
        return pl_exact_text(p, pl_leaf_atom(x), p->heap);
    if (allow & PL_TEXT_NUMBER && pl_number(pl_tag(x))) {
        char *number = pl_raw(p->heap, 80);
        pl_number_string(x, number);
        return number;
    }
    if (type)
        pl_type(p, type, x);
    return NULL;
}
Name pl_as_text(Pl *p, Term *x) {
    return pl_text_of(p, x, 0, "text");
}
Name pl_atomic_text(Pl *p, Term *x) {
    return pl_text_of(p, x, PL_TEXT_NUMBER, pl_swi(p) ? "string" : "text");
}
bool pl_contains_code(Name chars, int code) {
    while (*chars)
        if (pl_code(&chars) == code)
            return true;
    return false;
}
