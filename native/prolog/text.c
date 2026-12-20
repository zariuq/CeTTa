#include "activation.h"
#include "string_ops.h"
#include <ctype.h>

int pl_character(Pl *p, Term *x, bool codes) {
    if (codes) {
        if (pl_tag(x) != INTEGER) {
            pl_type(p, "integer", x);
            return -1;
        }
        if (pl_i64(x) < 0 || pl_i64(x) > 0x10ffff || (pl_i64(x) >= 0xd800 && pl_i64(x) <= 0xdfff)) {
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
static bool concat(Pl *p, Goal *g, Term *a, Term *b, Term *c) {
    if (pl_swi(p)) {
        Term **fields[] = {&a, &b, &c};
        for (size_t i = 0; i < 3; i++) {
            Term *value = *fields[i];
            if (pl_tag(value) == VARIABLE || is_atom(value))
                continue;
            Name text = pl_atomic_text(p, value);
            if (!text)
                return false;
            *fields[i] = atom(p, text);
        }
    }
    if (pl_tag(a) != VARIABLE && !is_atom(a))
        return pl_type(p, "atom", a);
    if (pl_tag(b) != VARIABLE && !is_atom(b))
        return pl_type(p, "atom", b);
    if (pl_tag(c) != VARIABLE && !is_atom(c))
        return pl_type(p, "atom", c);
    if (is_atom(a) && is_atom(b)) {
        size_t n = strlen(pl_name(a)), m = strlen(pl_name(b));
        char *joined = pl_raw(p->heap, n + m + 1);
        memcpy(joined, pl_name(a), n);
        memcpy(joined + n, pl_name(b), m + 1);
        return unify(p, c, atom(p, joined));
    }
    if (!is_atom(c))
        return pl_instantiation(p);
    if (is_atom(a)) {
        size_t n = strlen(pl_name(a));
        return !strncmp(pl_name(a), pl_name(c), n) && unify(p, b, atom(p, pl_name(c) + n));
    }
    if (is_atom(b)) {
        size_t n = strlen(pl_name(c)), m = strlen(pl_name(b));
        return m <= n && !strcmp(pl_name(c) + n - m, pl_name(b)) &&
               unify(p, a, part(p, pl_name(c), pl_name(c) + n - m));
    }
    const char *s = pl_name(c) + (g->op == RETRY_BUILTIN ? g->retry.pos : 0);
    if (*s) {
        const char *next = s;
        pl_code(&next);
        pl_retry(p, g, (uint64_t)(next - pl_name(c)), NULL);
    }
    return unify(p, a, part(p, pl_name(c), s)) && unify(p, b, atom(p, s));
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
Name pl_as_text(Pl *p, Term *x) {
    if (is_atom(x))
        return pl_name(x);
    if (pl_tag(x) == PL_TEXT_STRING)
        return pl_string_spelling(p, x);
    pl_type(p, "text", x);
    return NULL;
}
static Term *string_part(Pl *p, Name start, Name end) {
    size_t n = end - start;
    char *s = pl_raw(p->heap, n + 1);
    memcpy(s, start, n);
    s[n] = 0;
    return pl_string_text(p, s);
}
static bool start_slice(Pl *p, Slice *s, Term *call, bool string) {
    Term *a = arg(call, 0), *b = arg(call, 1), *l = arg(call, 2), *after = arg(call, 3),
         *sub = arg(call, 4);
    if (!string && !is_atom(a))
        return pl_type(p, "atom", a);
    Name input = pl_as_text(p, a);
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
    if (!string && pl_tag(sub) != VARIABLE && !is_atom(sub))
        return pl_type(p, "atom", sub);
    Name pattern = pl_tag(sub) == VARIABLE ? NULL : pl_as_text(p, sub);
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
    Goal *cursor = pl_goal(p, NEXT_SLICE, inputs ? NULL : call, g->next, g->handler, g->cut);
    cursor->row_inputs = inputs;
    cursor->slice = pl_alloc(p->heap, sizeof(*cursor->slice));
    if (!start_slice(p, cursor->slice, call, string))
        cursor->op = FAIL;
    return cursor;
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

static bool sub_text(Pl *p, Goal *g, Term *call, bool string) {
    Goal *cursor = pl_slice_goal(p, g, call, NULL, string);
    return cursor->op == NEXT_SLICE && pl_next_slice(p, cursor);
}

typedef enum { TEXT_ATOM, TEXT_NUMBER, TEXT_STRING } TextKind;
static bool convert(Pl *p, Term *x, Term *list, bool codes, TextKind kind) {
    bool numbers = kind == TEXT_NUMBER;
    bool string = kind == TEXT_STRING;
    if (pl_tag(x) != VARIABLE) {
        if (numbers && pl_tag(x) != INTEGER && pl_tag(x) != REAL && pl_tag(x) != PL_BIGINT)
            return pl_type(p, "number", x);
        if (!numbers && !is_atom(x) && !(string && pl_tag(x) == PL_TEXT_STRING))
            return pl_type(p, string ? "text" : "atom", x);
    }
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
        bool numeric = pl_swi(p) && !numbers ? !is_atom(items[i]) : codes;
        int code = pl_character(p, items[i], numeric);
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
        if (!numbers)
            return unify(p, list, pl_chars(p, pl_as_text(p, x), codes));
        if (pl_tag(x) == PL_BIGINT)
            return unify(p, list, pl_chars(p, pl_big_text(x), codes));
        char rendered[80];
        pl_number_string(x, rendered);
        return unify(p, list, pl_chars(p, rendered, codes));
    }
    *tail = 0;
    if (string)
        return is_atom(x) ? !strcmp(pl_name(x), buf) : unify(p, x, pl_string_text(p, buf));
    if (!numbers)
        return unify(p, x, atom(p, buf));
    Term *value = pl_read_number(p, buf);
    return value && unify(p, x, value);
}
Atom *pl_input_string(Pl *p, Term *input) {
    if (is_atom(input))
        input = pl_string_text(p, pl_name(input));
    else if (pl_is_cell(p, input) || pl_is_nil(p, input)) {
        Term *text = variable(p);
        if (!convert(p, text, input, true, TEXT_STRING))
            return NULL;
        input = deref(text);
    }
    if (pl_tag(input) == PL_TEXT_STRING)
        return pl_leaf_atom(input);
    pl_type(p, "string", input);
    return NULL;
}

bool pl_text(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    Term *a = pl_arity(t) ? arg(t, 0) : NULL, *b = pl_arity(t) > 1 ? arg(t, 1) : NULL;
    *found = true;
    if (pl_swi(p)) {
        if (has(t, "string_codes", 2) || has(t, "string_chars", 2))
            return convert(p, a, b, has(t, "string_codes", 2), TEXT_STRING);
        if (has(t, "atom_string", 2)) {
            if (pl_tag(a) == VARIABLE) {
                Name name = pl_as_text(p, b);
                return name && unify(p, a, atom(p, name));
            }
            char number[80];
            Name name;
            if (pl_tag(a) == PL_BIGINT)
                name = pl_big_text(a);
            else if (pl_tag(a) == INTEGER || pl_tag(a) == REAL) {
                pl_number_string(a, number);
                name = number;
            } else if (!(name = pl_as_text(p, a)))
                return false;
            if (is_atom(b))
                return !strcmp(pl_name(b), name);
            return unify(p, b, pl_string_text(p, name));
        }
    }
    if (has(t, "char_code", 2)) {
        if (pl_tag(a) == VARIABLE) {
            int c = pl_character(p, b, true);
            if (c < 0)
                return false;
            char s[5];
            pl_utf8(s, c);
            return unify(p, a, atom(p, s));
        }
        int c = pl_character(p, a, false);
        if (c < 0)
            return false;
        if (pl_tag(b) != VARIABLE && pl_character(p, b, true) < 0)
            return false;
        return unify(p, b, integer(p, c));
    }
    if (has(t, "atom_length", 2)) {
        if (!is_atom(a))
            return pl_type(p, "atom", a);
        if (pl_tag(b) != VARIABLE && pl_tag(b) != INTEGER)
            return pl_type(p, "integer", b);
        if (pl_tag(b) == INTEGER && pl_i64(b) < 0)
            return pl_domain(p, "not_less_than_zero", b);
        return unify(p, b, integer(p, length(pl_name(a))));
    }
    if (has(t, "atom_concat", 3))
        return concat(p, g, a, b, arg(t, 2));
    if (has(t, "sub_atom", 5))
        return sub_text(p, g, t, false);
    if (has(t, "number_chars", 2))
        return convert(p, a, b, false, TEXT_NUMBER);
    if (has(t, "number_codes", 2))
        return convert(p, a, b, true, TEXT_NUMBER);
    if (has(t, "atom_chars", 2))
        return convert(p, a, b, false, TEXT_ATOM);
    if (has(t, "atom_codes", 2))
        return convert(p, a, b, true, TEXT_ATOM);
    *found = false;
    return false;
}

bool pl_read_term_text(Pl *p, Term *source, Term *value, Term *names_out) {
    Name input = pl_as_text(p, source);
    if (!input)
        return false;
    size_t n = strlen(input);
    char *text = pl_raw(p->heap, n + 3);
    memcpy(text, input, n);
    memcpy(text + n, "\n.", 3);
    Input in = {.text = text, .line = 1};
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
static bool contains_code(Name chars, int code) {
    while (*chars)
        if (pl_code(&chars) == code)
            return true;
    return false;
}
static bool split(Pl *p, Term *call) {
    Name text = pl_as_text(p, arg(call, 0));
    Name sep = text ? pl_as_text(p, arg(call, 1)) : NULL;
    Name pad = sep ? pl_as_text(p, arg(call, 2)) : NULL;
    if (!pad)
        return false;
    Term *result = NULL, **next = &result;
    bool collapse = !strcmp(sep, pad);
    Name first = NULL, last = NULL;
    for (;;) {
        Name at = text;
        int code = *text ? pl_code(&text) : -1;
        if (code < 0 || contains_code(sep, code)) {
            if (first || !collapse || (code < 0 && !result)) {
                Term *item = first ? string_part(p, first, last) : pl_string_text(p, "");
                *next = cons(p, item, NULL);
                next = pl_arg_slot(*next, 1);
            }
            if (code < 0)
                break;
            first = last = NULL;
        } else if (!contains_code(pad, code)) {
            if (!first)
                first = at;
            last = text;
        }
    }
    *next = nil(p);
    return unify(p, arg(call, 3), result);
}
Name pl_atomic_text(Pl *p, Term *t) {
    if (pl_tag(t) == PL_BIGINT)
        return pl_big_text(t);
    if (pl_tag(t) == INTEGER || pl_tag(t) == REAL) {
        char *number = pl_raw(p->heap, 80);
        pl_number_string(t, number);
        return number;
    }
    return pl_as_text(p, t);
}

static bool split_fields(Pl *p, Term *list, Term *separator, Name sep, Term *value) {
    Name text = pl_as_text(p, value);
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
    Name sep = explicit_sep ? pl_as_text(p, separator) : "";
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
        fields[i] = pl_atomic_text(p, items[i]);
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
bool pl_host_text(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    *found = true;
    if (has(t, "atom_to_term", 3))
        return pl_read_term_text(p, arg(t, 0), arg(t, 1), arg(t, 2));
    if (has(t, "string", 1))
        return pl_tag(arg(t, 0)) == PL_TEXT_STRING;
    if (has(t, "sub_string", 5))
        return sub_text(p, g, t, true);
    if (has(t, "split_string", 4))
        return split(p, t);
    if (has(t, "atomic_list_concat", 3) ||
        (pl_swi(p) && (has(t, "atomic_list_concat", 2) || has(t, "atomics_to_string", 2) ||
                       has(t, "atomics_to_string", 3))))
        return join(p, t);
    if (has(t, "string_length", 2)) {
        Name text = pl_as_text(p, arg(t, 0));
        return text && unify(p, arg(t, 1), integer(p, length(text)));
    }
    *found = false;
    return false;
}
