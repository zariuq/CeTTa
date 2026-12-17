#include "internal.h"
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
    Atom *text = pl_string_value(value);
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
    return pl_string_leaf(p, atom_string_n(p->heap, name, n));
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
typedef struct {
    const char **offsets;
    size_t total, before, len;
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
static bool sub_text(Pl *p, Goal *g, Term *call, bool string) {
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
    Slice *s;
    if (g->op == RETRY_BUILTIN)
        s = g->retry.data;
    else {
        s = pl_alloc(p->heap, sizeof(*s));
        s->total = length(input);
        s->offsets = pl_raw(p->heap, (s->total + 1) * sizeof(*s->offsets));
        const char *q = input;
        s->offsets[0] = q;
        for (size_t i = 0; i < s->total; i++) {
            pl_code(&q);
            s->offsets[i + 1] = q;
        }
        if (pl_tag(b) == INTEGER)
            s->before = pl_i64(b);
    }
    size_t n = s->total;
    while (s->before <= n) {
        size_t i = s->before, k = s->len;
        if (pl_tag(l) == INTEGER)
            k = pl_i64(l);
        else if (pattern)
            k = length(pattern);
        else if (pl_tag(after) == INTEGER)
            k = n - i - (size_t)pl_i64(after);
        if (pl_tag(l) == VARIABLE && !pattern && pl_tag(after) == VARIABLE && k < n - i)
            s->len++;
        else {
            s->before = pl_tag(b) == INTEGER ? n + 1 : i + 1;
            s->len = 0;
        }
        if (k > n - i)
            continue;
        if (pl_tag(after) == INTEGER && pl_i64(after) != (int64_t)(n - i - k))
            continue;
        const char *start = s->offsets[i], *end = s->offsets[i + k];
        if (pattern &&
            (strlen(pattern) != (size_t)(end - start) || memcmp(pattern, start, end - start)))
            continue;
        if (s->before <= n)
            pl_retry(p, g, 0, s);
        return unify(p, b, integer(p, i)) && unify(p, l, integer(p, k)) &&
               unify(p, after, integer(p, n - i - k)) &&
               (pattern ||
                unify(p, sub, string ? string_part(p, start, end) : part(p, start, end)));
    }
    return false;
}

static bool convert(Pl *p, Term *x, Term *list, bool codes, bool numbers) {
    if (pl_tag(x) != VARIABLE) {
        if (numbers && pl_tag(x) != INTEGER && pl_tag(x) != REAL)
            return pl_type(p, "number", x);
        if (!numbers && !is_atom(x))
            return pl_type(p, "atom", x);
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
        if (!numbers)
            return unify(p, list, pl_chars(p, pl_name(x), codes));
        char rendered[80];
        pl_number_string(x, rendered);
        return unify(p, list, pl_chars(p, rendered, codes));
    }
    *tail = 0;
    if (!numbers)
        return unify(p, x, atom(p, buf));
    Term *value = pl_read_number(p, buf);
    return value && unify(p, x, value);
}
bool pl_text(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    Term *a = pl_arity(t) ? arg(t, 0) : NULL, *b = pl_arity(t) > 1 ? arg(t, 1) : NULL;
    *found = true;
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
        return convert(p, a, b, false, true);
    if (has(t, "number_codes", 2))
        return convert(p, a, b, true, true);
    if (has(t, "atom_chars", 2))
        return convert(p, a, b, false, false);
    if (has(t, "atom_codes", 2))
        return convert(p, a, b, true, false);
    *found = false;
    return false;
}

static bool read_term_text(Pl *p, Term *call) {
    Name input = pl_as_text(p, arg(call, 0));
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
    return term && unify(p, arg(call, 1), term) && unify(p, arg(call, 2), names);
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
static bool join(Pl *p, Term *call) {
    Name sep = pl_as_text(p, arg(call, 1));
    if (!sep)
        return false;
    Term **items;
    size_t count;
    if (!pl_items(p, arg(call, 0), false, &items, &count))
        return false;
    Name *fields = pl_raw(p->heap, count * sizeof(*fields));
    size_t total = 0, width = strlen(sep);
    for (size_t i = 0; i < count; i++) {
        Term *t = items[i];
        if (pl_tag(t) == INTEGER || pl_tag(t) == REAL) {
            char *number = pl_raw(p->heap, 80);
            pl_number_string(t, number);
            fields[i] = number;
        } else
            fields[i] = pl_as_text(p, t);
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
    return unify(p, arg(call, 2), atom(p, buf));
}
bool pl_host_text(Pl *p, Goal *g, bool *found) {
    Term *t = deref(g->term);
    *found = true;
    if (has(t, "atom_to_term", 3))
        return read_term_text(p, t);
    if (has(t, "string", 1))
        return pl_tag(arg(t, 0)) == PL_TEXT_STRING;
    if (has(t, "sub_string", 5))
        return sub_text(p, g, t, true);
    if (has(t, "split_string", 4))
        return split(p, t);
    if (has(t, "atomic_list_concat", 3))
        return join(p, t);
    if (has(t, "string_length", 2)) {
        Name text = pl_as_text(p, arg(t, 0));
        return text && unify(p, arg(t, 1), integer(p, length(text)));
    }
    *found = false;
    return false;
}
