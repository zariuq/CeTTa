#include "activation.h"
#include "str_natives.h"
#include "string_ops.h"
#include <ctype.h>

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
static Name list_text(Pl *p, Term *list, unsigned allow, const char *type) {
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
/* The one conversion of text arguments. Without a type a wrong argument is
 * not an error. */
Name pl_text_of(Pl *p, Term *x, unsigned allow, const char *type) {
    if (is_atom(x) && !(allow & PL_TEXT_NO_ATOM))
        return pl_name(x);
    if (pl_tag(x) == PL_TEXT_STRING)
        return pl_string_spelling(p, x);
    if (allow & PL_TEXT_LIST && (pl_is_cell(p, x) || pl_is_nil(p, x)))
        return list_text(p, x, allow, type);
    if (allow & PL_TEXT_NUMBER && pl_exact_leaf(pl_tag(x)))
        return pl_exact_text(p, x);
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
static size_t length(Name s) {
    size_t n = 0;
    while (*s) {
        pl_code(&s);
        n++;
    }
    return n;
}
static Term *part(Pl *p, Name from, Name end) {
    size_t n = (size_t)(end - from);
    char *s = pl_raw(p->heap, n + 1);
    memcpy(s, from, n);
    s[n] = 0;
    return atom(p, s);
}
static Term *string_part(Pl *p, Name start, Name end) {
    size_t n = end - start;
    char *s = pl_raw(p->heap, n + 1);
    memcpy(s, start, n);
    s[n] = 0;
    return pl_string_text(p, s);
}
static bool cased_text(Pl *p, Term *call, bool upper, bool string) {
    Name text = pl_text_of(p, arg(call, 0), PL_TEXT_NUMBER, "string");
    if (!text)
        return false;
    /* The other form of a character takes at most 4 bytes. */
    char *out = pl_raw(p->heap, 4 * strlen(text) + 1), *end = out;
    while (*text) {
        int c = pl_code(&text);
        pl_utf8(end, pl_change_case((uint32_t)c, upper));
        end += strlen(end);
    }
    *end = 0;
    Term *result = arg(call, 1);
    if (pl_tag(result) != VARIABLE) {
        Name other = pl_text_of(p, result, PL_TEXT_NUMBER, string ? "string" : "atom");
        return other && !strcmp(other, out);
    }
    return unify(p, result, string ? pl_string_text(p, out) : atom(p, out));
}
typedef struct PlSlice {
    size_t total, before, len;
    size_t start, size, after;
    bool string;
    /* A supplied substring needs only the overlapping occurrence
     * cursor and the code point position reached so far. Enumeration
     * of all substrings instead indexes their possible endpoints. */
    const char *scanned;
    CettaByteMatches matches;
    const char **offsets;
} Slice;
static bool start_slice(Pl *p, Slice *s, Term *call, bool string) {
    Term *a = arg(call, 0), *b = arg(call, 1), *l = arg(call, 2), *after = arg(call, 3),
         *sub = arg(call, 4);
    const char *type = string ? "string" : "atom";
    unsigned allow = pl_swi(p) ? PL_TEXT_NUMBER : 0;
    if (!pl_swi(p) && !is_atom(a))
        return pl_type(p, "atom", a);
    Name input = pl_text_of(p, a, allow, type);
    if (!input)
        return false;
    for (int i = 1; i <= 3; i++) {
        Term *n = arg(call, i);
        if (pl_tag(n) == VARIABLE)
            continue;
        if (pl_tag(n) != INTEGER)
            return pl_type(p, "integer", n);
        if (pl_i64(n) < 0)
            return pl_domain(p, "not_less_than_zero", n);
    }
    if (!pl_swi(p) && pl_tag(sub) != VARIABLE && !is_atom(sub))
        return pl_type(p, "atom", sub);
    Name pattern = pl_tag(sub) == VARIABLE ? NULL : pl_text_of(p, sub, allow, type);
    if (!pattern && pl_tag(sub) != VARIABLE)
        return false;
    s->string = string;
    s->total = length(input);
    for (unsigned i = 1; i <= 3; ++i) {
        Term *n = arg(call, i);
        if (pl_tag(n) == INTEGER && (uint64_t)pl_i64(n) > s->total)
            return false;
    }
    s->start = pl_tag(b) == INTEGER ? (size_t)pl_i64(b) : SIZE_MAX;
    s->size = pl_tag(l) == INTEGER ? (size_t)pl_i64(l) : SIZE_MAX;
    s->after = pl_tag(after) == INTEGER ? (size_t)pl_i64(after) : SIZE_MAX;
    if (pattern) {
        size_t k = length(pattern);
        if (k > s->total || (s->size != SIZE_MAX && s->size != k))
            return false;
        s->len = k;
        s->matches = cetta_byte_matches(input, strlen(input), pattern, strlen(pattern));
        s->scanned = input;
    } else {
        s->offsets = pl_raw(p->heap, (s->total + 1) * sizeof(*s->offsets));
        for (size_t i = 0; i < s->total; ++i) {
            s->offsets[i] = input;
            pl_code(&input);
        }
        s->offsets[s->total] = input;
        if (s->start != SIZE_MAX)
            s->before = s->start;
    }
    return true;
}

Goal *pl_slice_goal(Pl *p, Goal *g, Term *call, Atom *const *inputs, bool string) {
    Goal *cursor = pl_goal(p, NEXT_SLICE, g->next, g->handler, g->cut);
    cursor->row_inputs = inputs;
    cursor->slice = pl_alloc(p->heap, sizeof(*cursor->slice));
    if (!start_slice(p, cursor->slice, call, string))
        cursor->op = FAIL;
    return cursor;
}

/* The spelling of an atom is interned. A string lies in the heap. */
Slice *pl_move_slice(Arena *pool, const Slice *from) {
    Slice *to = pl_raw(pool, sizeof(*to));
    *to = *from;
    const char *text = from->scanned ? from->matches.text : from->offsets[0], *moved = text;
    if (from->string) {
        size_t n = from->scanned ? from->matches.length : (size_t)(from->offsets[from->total] - text);
        moved = memcpy(pl_raw(pool, n + 1), text, n + 1);
    }
    if (from->scanned) {
        to->matches.text = moved;
        to->scanned = moved + (from->scanned - text);
        if (from->string) {
            size_t n = from->matches.width + 1;
            to->matches.pattern = memcpy(pl_raw(pool, n), from->matches.pattern, n);
        }
    } else {
        to->offsets = pl_raw(pool, (from->total + 1) * sizeof(*to->offsets));
        for (size_t i = 0; i <= from->total; ++i)
            to->offsets[i] = moved + (from->offsets[i] - text);
    }
    return to;
}

/* Return the next span, and whether a further start or length remains.
 * A byte inside a multibyte character is never a starting position,
 * even for the empty pattern. */
static bool span(Slice *s, size_t *at, size_t *len, bool *more) {
    size_t n = s->total;
    if (s->scanned) {
        const char *hit;
        while ((hit = cetta_byte_match_next(&s->matches, true))) {
            while (s->scanned < hit) {
                pl_code(&s->scanned);
                ++s->before;
            }
            if (s->scanned != hit)
                continue;
            if (s->start != SIZE_MAX && s->before > s->start)
                return false;
            if ((s->start != SIZE_MAX && s->before != s->start) ||
                (s->after != SIZE_MAX && s->after != n - s->before - s->len))
                continue;
            *at = s->before;
            *len = s->len;
            *more = s->start == SIZE_MAX && s->before < n;
            return true;
        }
        return false;
    }
    while (s->before <= n) {
        size_t i = s->before, k = s->len;
        if (s->size != SIZE_MAX)
            k = s->size;
        else if (s->after != SIZE_MAX) {
            if (s->after > n - i)
                return false;
            k = n - i - s->after;
        }
        if (s->size == SIZE_MAX && s->after == SIZE_MAX && k < n - i)
            ++s->len;
        else {
            s->before = s->start == SIZE_MAX ? i + 1 : n + 1;
            s->len = 0;
        }
        if (k > n - i || (s->after != SIZE_MAX && s->after != n - i - k))
            continue;
        *at = i;
        *len = k;
        *more = s->before <= n;
        return true;
    }
    return false;
}

bool pl_next_slice(Pl *p, Goal *g) {
    Slice *s = g->slice;
    size_t i, k;
    bool more;
    if (!span(s, &i, &k, &more))
        return false;
    if (more)
        pl_choice(p, g);
    if (!pl_match_column(p, g, 1, integer(p, i)) ||
        !pl_match_column(p, g, 2, integer(p, k)) ||
        !pl_match_column(p, g, 3, integer(p, s->total - i - k)))
        return false;
    if (s->scanned)
        return true;
    const char *start = s->offsets[i], *end = s->offsets[i + k];
    Term *sub = s->string ? string_part(p, start, end) : part(p, start, end);
    return pl_match_column(p, g, 4, sub);
}

typedef enum { TEXT_ATOM, TEXT_NUMBER, TEXT_STRING } TextKind;
/* SWI's conversions take text of every kind. A first argument that is
 * known gives the codes or characters; else the second one is read. */
static bool swi_convert(Pl *p, Term *x, Term *list, bool codes, TextKind kind) {
    bool known = pl_tag(x) != VARIABLE, string = kind == TEXT_STRING;
    Name text = NULL;
    if (known) {
        if (kind == TEXT_NUMBER && !pl_number(pl_tag(x)))
            return pl_type(p, "number", x);
        text = pl_text_of(p, x, PL_TEXT_NUMBER | (string ? PL_TEXT_LIST : 0),
                          string ? "string" : "atom");
        if (!text)
            return false;
        Name other = string && pl_tag(list) != VARIABLE
                         ? pl_text_of(p, list, PL_TEXT_NUMBER | PL_TEXT_LIST, NULL) : NULL;
        if (other)
            return !strcmp(text, other);
        if (string || pl_tag(list) == VARIABLE)
            return unify(p, list, pl_chars(p, text, codes));
    }
    Name other = pl_text_of(p, list, PL_TEXT_LIST | PL_TEXT_NO_ATOM | (known ? PL_TEXT_OPEN : 0),
                            "list");
    if (!other)
        return !p->error && unify(p, list, pl_chars(p, text, codes));
    if (kind == TEXT_NUMBER) {
        Term *value = pl_read_number(p, other);
        return value && unify(p, x, value);
    }
    if (!known)
        return unify(p, x, string ? pl_string_text(p, other) : atom(p, other));
    return is_atom(x) ? !strcmp(text, other) : unify(p, list, pl_chars(p, text, codes));
}
/* atom_string/2 and string_to_atom/2 */
static bool same_text(Pl *p, Term *x, Term *y, bool from_atom) {
    unsigned allow = PL_TEXT_NUMBER | PL_TEXT_LIST | PL_TEXT_WHOLE;
    const char *type = from_atom ? "atom" : "string", *other_type = from_atom ? "string" : "atom";
    bool known = pl_tag(x) != VARIABLE;
    if (known && pl_tag(y) != VARIABLE) {
        Name text = pl_text_of(p, x, allow, NULL), other = pl_text_of(p, y, allow, NULL);
        return text && other && !strcmp(text, other);
    }
    Name text = known ? pl_text_of(p, x, allow, type) : pl_text_of(p, y, allow, other_type);
    if (!text)
        return false;
    return unify(p, known ? y : x, known == from_atom ? pl_string_text(p, text) : atom(p, text));
}
/* number_chars/2 and number_codes/2 */
static bool convert_number(Pl *p, Term *x, Term *list, bool codes) {
    if (pl_swi(p))
        return swi_convert(p, x, list, codes, TEXT_NUMBER);
    if (pl_tag(x) != VARIABLE && !pl_number(pl_tag(x)))
        return pl_type(p, "number", x);
    Term **items;
    size_t len;
    if (!pl_items(p, list, pl_tag(x) != VARIABLE, &items, &len))
        return false;
    bool complete = true;
    char *buf = pl_raw(p->heap, len * 4 + 2), *tail = buf;
    for (size_t i = 0; i < len; i++) {
        if (pl_tag(items[i]) == VARIABLE) {
            complete = false;
            continue;
        }
        int code = pl_character(p, items[i], codes);
        if (code < 0)
            return false;
        pl_utf8(tail, code);
        tail += strlen(tail);
    }
    Term *end = list;
    for (size_t i = 0; i < len; i++)
        end = arg(end, 1);
    complete = complete && pl_tag(end) != VARIABLE;
    /* A complete list selects parsing even when the number is bound.
     * An open tail or element instead requests the canonical spelling. */
    if (!complete) {
        if (pl_tag(x) == VARIABLE)
            return pl_instantiation(p);
        if (pl_exact_leaf(pl_tag(x)))
            return unify(p, list, pl_chars(p, pl_exact_text(p, x), codes));
        char rendered[80];
        pl_number_string(x, rendered);
        return unify(p, list, pl_chars(p, rendered, codes));
    }
    *tail = 0;
    Term *value = pl_read_number(p, buf);
    return value && unify(p, x, value);
}
Atom *pl_input_string(Pl *p, Term *input) {
    if (pl_tag(input) == PL_TEXT_STRING)
        return pl_leaf_atom(input);
    Name text = pl_text_of(p, input, PL_TEXT_LIST, "string");
    return text ? pl_leaf_atom(pl_string_text(p, text)) : NULL;
}

bool pl_text(Pl *p, Term *t, bool *found) {
    Term *a = pl_arity(t) ? arg(t, 0) : NULL, *b = pl_arity(t) > 1 ? arg(t, 1) : NULL;
    *found = true;
    if (pl_swi(p)) {
        if (has(t, "string_codes", 2) || has(t, "string_chars", 2))
            return swi_convert(p, a, b, has(t, "string_codes", 2), TEXT_STRING);
        if (has(t, "atom_string", 2) || has(t, "string_to_atom", 2))
            return same_text(p, a, b, *pl_name(t) == 'a');
        if (has(t, "atom_chars", 2) || has(t, "atom_codes", 2))
            return swi_convert(p, a, b, has(t, "atom_codes", 2), TEXT_ATOM);
        if (has(t, "char_code", 2)) {
            if (pl_tag(a) == VARIABLE) {
                int c = pl_character(p, b, true);
                char s[5];
                if (c >= 0)
                    pl_utf8(s, c);
                return c >= 0 && unify(p, a, atom(p, s));
            }
            int c = pl_character(p, a, false);
            return c >= 0 && (pl_tag(b) == VARIABLE || pl_character(p, b, true) >= 0) &&
                   unify(p, b, integer(p, c));
        }
        if (has(t, "atom_length", 2) || has(t, "string_length", 2)) {
            Name text = pl_text_of(p, a, PL_TEXT_NUMBER | PL_TEXT_LIST, "string");
            if (text && pl_tag(b) != VARIABLE && pl_tag(b) != INTEGER && pl_tag(b) != PL_BIGINT)
                return pl_type(p, "integer", b);
            return text && unify(p, b, integer(p, length(text)));
        }
    }
    if (has(t, "number_chars", 2))
        return convert_number(p, a, b, false);
    if (has(t, "number_codes", 2))
        return convert_number(p, a, b, true);
    *found = false;
    return false;
}

bool pl_read_term_text(Pl *p, Term *source, Term *value, Term *names_out) {
    Name input = pl_text_of(p, source, PL_TEXT_NUMBER | PL_TEXT_LIST, "string");
    if (!input)
        return false;
    size_t n = strlen(input);
    char *text = pl_raw(p->heap, n + 3);
    memcpy(text, input, n);
    memcpy(text + n, "\n.", 3);
    Input in = {.text = text, .line = 1, .term_text = true};
    Vars vars = {0};
    Term *term = pl_read(p, &in, &vars);
    Term *names = nil(p);
    for (size_t i = vars.len; i; i--) {
        Variable v = vars.items[i - 1];
        if (strcmp(v.name, "_"))
            names = cons(p, binary(p, "=", atom(p, v.name), v.var), names);
    }
    pl_drop(vars.items);
    return term && unify(p, value, term) && unify(p, names_out, names);
}
bool pl_contains_code(Name chars, int code) {
    while (*chars)
        if (pl_code(&chars) == code)
            return true;
    return false;
}
static bool split(Pl *p, Term *call) {
    Name text = pl_text_of(p, arg(call, 0), PL_TEXT_LIST, "string");
    Name sep = text ? pl_text_of(p, arg(call, 1), PL_TEXT_LIST, "string") : NULL;
    Name pad = sep ? pl_text_of(p, arg(call, 2), PL_TEXT_LIST, "string") : NULL;
    if (!pad)
        return false;
    Term *fields = arg(call, 3);
    if (pl_tag(fields) != VARIABLE && !pl_is_cell(p, fields) && !pl_is_nil(p, fields))
        return pl_type(p, "list", fields);
    Term *result = NULL, **next = &result;
    bool collapse = !strcmp(sep, pad);
    Name first = NULL, last = NULL;
    for (;;) {
        Name at = text;
        int code = *text ? pl_code(&text) : -1;
        if (code < 0 || pl_contains_code(sep, code)) {
            if (first || !collapse || (code < 0 && !result)) {
                Term *item = first ? string_part(p, first, last) : pl_string_text(p, "");
                *next = cons(p, item, NULL);
                next = pl_arg_slot(*next, 1);
            }
            if (code < 0)
                break;
            first = last = NULL;
        } else if (!pl_contains_code(pad, code)) {
            if (!first)
                first = at;
            last = text;
        }
    }
    *next = nil(p);
    return unify(p, fields, result);
}

static bool split_fields(Pl *p, Term *list, Term *separator, Name sep, Term *value) {
    Name text = pl_text_of(p, value, PL_TEXT_NUMBER, "string");
    if (!text)
        return false;
    size_t length = strlen(sep);
    if (!length)
        return pl_domain(p, "non_empty_atom", separator);
    Term *result, **next = &result;
    for (;;) {
        Name end = strstr(text, sep);
        Term *field = end ? part(p, text, end) : atom(p, text);
        *next = cons(p, field, NULL);
        next = pl_arg_slot(*next, 1);
        if (!end)
            break;
        text = end + length;
    }
    *next = nil(p);
    return unify(p, list, result);
}

static bool join(Pl *p, Term *call) {
    bool explicit_sep = pl_arity(call) == 3;
    Term *list = arg(call, 0), *separator = explicit_sep ? arg(call, 1) : NULL;
    Term *value = arg(call, pl_arity(call) - 1);
    Name sep = explicit_sep ? pl_text_of(p, separator, PL_TEXT_NUMBER, "text") : "";
    if (!sep)
        return false;
    Term **items;
    size_t count;
    bool string = !strcmp(pl_name(call), "atomics_to_string");
    bool reverse = !string && explicit_sep && pl_tag(value) != VARIABLE;
    if (!pl_items(p, list, reverse, &items, &count))
        return false;
    if (reverse) {
        Term *tail = list;
        for (size_t i = 0; i < count; ++i) {
            if (pl_tag(items[i]) == VARIABLE)
                return split_fields(p, list, separator, sep, value);
            tail = arg(tail, 1);
        }
        if (pl_tag(tail) == VARIABLE)
            return split_fields(p, list, separator, sep, value);
    }
    Name *fields = pl_raw(p->heap, count * sizeof(*fields));
    size_t total = 0, width = strlen(sep);
    for (size_t i = 0; i < count; i++) {
        fields[i] = pl_text_of(p, items[i], PL_TEXT_NUMBER, "text");
        if (!fields[i])
            return false;
        size_t len = strlen(fields[i]);
        if (len >= SIZE_MAX - total || (i && width >= SIZE_MAX - total - len))
            pl_exhausted();
        total += len + (i ? width : 0);
    }
    char *buf = pl_raw(p->heap, total + 1), *s = buf;
    for (size_t i = 0; i < count; i++) {
        if (i) {
            memcpy(s, sep, width);
            s += width;
        }
        size_t len = strlen(fields[i]);
        memcpy(s, fields[i], len);
        s += len;
    }
    *s = 0;
    return unify(p, value, string ? pl_string_text(p, buf) : atom(p, buf));
}
bool pl_host_text(Pl *p, Term *t, bool *found) {
    *found = true;
    if (has(t, "atom_to_term", 3))
        return pl_read_term_text(p, arg(t, 0), arg(t, 1), arg(t, 2));
    if (has(t, "split_string", 4))
        return split(p, t);
    if (has(t, "atomic_list_concat", 3) ||
        (pl_swi(p) && (has(t, "atomic_list_concat", 2) || has(t, "atomics_to_string", 2) ||
                       has(t, "atomics_to_string", 3))))
        return join(p, t);
    if (pl_swi(p) && (has(t, "upcase_atom", 2) || has(t, "downcase_atom", 2) ||
                      has(t, "string_upper", 2) || has(t, "string_lower", 2)))
        return cased_text(p, t, strstr(pl_name(t), "up"), *pl_name(t) == 's');
    if (pl_swi(p) && has(t, "$text", 4)) {
        if (pl_tag(arg(t, 1)) != INTEGER)
            return pl_type(p, "integer", arg(t, 1));
        if (!is_atom(arg(t, 2)))
            return pl_type(p, "atom", arg(t, 2));
        Name text = pl_text_of(p, arg(t, 0), (unsigned)pl_i64(arg(t, 1)), pl_name(arg(t, 2)));
        return text && unify(p, arg(t, 3), pl_string_text(p, text));
    }
    *found = false;
    return false;
}
