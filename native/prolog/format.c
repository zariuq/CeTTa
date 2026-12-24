#define _GNU_SOURCE
#include "internal.h"
#include <locale.h>
#include <wchar.h>

/* The text of format/2 is made in memory. A column stop shares the missing
 * columns among the places marked by ~t since the stop before it, or puts
 * them at its own place if there is none. */
typedef struct {
    size_t place;
    uint32_t fill;
} Gap;
typedef struct {
    Pl *p;
    PlText *out;
    PlPosition at; /* where the text up to SEEN ends */
    size_t seen;
    uint64_t line, stop; /* of the last column stop */
    Gap *gaps;
    size_t n_gaps, gap_cap;
    Term **args;
    size_t used, n_args;
    const PlLocale *locale;
} Format;

static PlPosition here(Format *f) {
    pl_advance(&f->at, f->out->bytes + f->seen, f->out->len - f->seen);
    f->seen = f->out->len;
    return f->at;
}
static void put_code(PlText *out, uint32_t c) {
    char bytes[5];
    pl_utf8(bytes, c);
    pl_put(out, c ? bytes : "", c ? strlen(bytes) : 1);
}
static void column_stop(Format *f, int64_t n, bool relative) {
    PlText *out = f->out;
    PlPosition at = here(f);
    if (at.line != f->line)
        f->stop = 0;
    uint64_t target = relative ? f->stop + (n < 0 ? 8 : (uint64_t)n) : n < 0 ? 0 : (uint64_t)n;
    if (target > at.column) {
        uint64_t missing = target - at.column;
        if (!f->n_gaps)
            PUSH_TEMP(f->gaps, f->n_gaps, f->gap_cap, ((Gap){out->len, ' '}));
        size_t n_gaps = f->n_gaps, from = out->len;
        for (size_t i = 0; i < n_gaps; i++)
            for (uint64_t j = missing / n_gaps + (i >= n_gaps - missing % n_gaps); j; j--)
                put_code(out, f->gaps[i].fill);
        /* The filling now follows the text. Bring each piece to its place. */
        size_t to = out->len;
        char *fill = pl_raw(f->p->heap, to - from + 1);
        memcpy(fill, out->bytes + from, to - from);
        size_t filled = to - from;
        for (size_t i = n_gaps; i; i--) {
            Gap gap = f->gaps[i - 1];
            char bytes[5];
            pl_utf8(bytes, gap.fill);
            size_t width = (gap.fill ? strlen(bytes) : 1) *
                           (missing / n_gaps + (i > n_gaps - missing % n_gaps));
            size_t text = from - gap.place;
            to -= text;
            memmove(out->bytes + to, out->bytes + gap.place, text);
            to -= width;
            filled -= width;
            memcpy(out->bytes + to, fill + filled, width);
            from = gap.place;
        }
        f->at.column = target;
        f->at.characters += missing;
        f->seen = out->len;
    }
    f->line = f->at.line;
    f->stop = f->at.column;
    f->n_gaps = 0;
}

static Term *value_of(Pl *p, Term *t) {
    Term *value = variable(p);
    return pl_compute(p, value, t) ? deref(value) : NULL;
}
static Name exact_text(Pl *p, Term *x) {
    if (pl_exact_leaf(pl_tag(x)))
        return pl_exact_text(p, x);
    char *text = pl_raw(p->heap, 32);
    snprintf(text, 32, "%" PRId64, pl_i64(x));
    return text;
}
static bool whole_number(Term *x) {
    return pl_tag(x) == INTEGER || pl_tag(x) == PL_BIGINT;
}
/* The digits of an exact number's magnitude times 10 to the N, rounded to
 * the nearest integer, and halves away from zero. */
static Name scaled(Pl *p, Term *x, int64_t n) {
    Term *power = binary(p, "^", integer(p, 10), integer(p, n < 0 ? -n : n));
    x = unary(p, "abs", x);
    x = value_of(p, unary(p, "round", binary(p, n < 0 ? "rdiv" : "*", x, power)));
    return x ? exact_text(p, x) : NULL;
}
/* The first N + 1 digits and the power of ten that the first one counts. */
static Name leading(Pl *p, Term *x, int64_t n, int64_t *exponent) {
    Name text = exact_text(p, x);
    text += *text == '-';
    if (!strcmp(text, "0")) {
        *exponent = 0;
        return scaled(p, integer(p, 1), n);
    }
    size_t above = strcspn(text, "r/"), below = text[above] ? strlen(text + above + 1) : 1;
    int64_t e = (int64_t)above - (int64_t)below;
    for (;;) {
        Name digits = scaled(p, x, n - e);
        if (!digits)
            return NULL;
        size_t len = *digits == '0' ? 0 : strlen(digits);
        if (len == (size_t)n + 1) {
            *exponent = e;
            return digits;
        }
        e += len > (size_t)n + 1 ? 1 : -1;
    }
}
static const PlLocale ungrouped = {.point = ".", .separator = "", .grouping = ""},
                      with_commas = {.point = ".", .separator = ",", .grouping = "\3"},
                      /* as a program could write the number */
                      with_lines = {.point = ".", .separator = "_", .grouping = "\3"};

/* Does a group of digits start where RIGHT digits are still to come? */
static bool grouped(Name grouping, size_t right) {
    size_t size = 0;
    for (; *grouping; grouping++) {
        size = (size_t)*grouping;
        if (size == PL_UNGROUPED)
            return false;
        if (right <= size)
            return right == size;
        right -= size;
    }
    return size && right % size == 0;
}
static void put_whole(PlText *out, Name digits, size_t n, const PlLocale *style) {
    size_t separator = strlen(style->separator);
    if (!n)
        pl_put(out, "0", 1);
    for (size_t i = 0; i < n; i++) {
        if (separator && i && grouped(style->grouping, n - i))
            pl_put(out, style->separator, separator);
        pl_put(out, digits + i, 1);
    }
}
/* DIGITS with a point before the last PLACES of them. */
static void put_decimal(PlText *out, Name digits, size_t places, const PlLocale *style) {
    size_t len = strlen(digits), whole = len > places ? len - places : 0;
    put_whole(out, digits, whole, style);
    if (!places)
        return;
    pl_put(out, style->point, strlen(style->point));
    for (size_t i = len; i < places; i++)
        pl_put(out, "0", 1);
    pl_put(out, digits + whole, len - whole);
}
/* The text of a float as C writes it, in the style. */
static void put_fixed(PlText *out, Name text, const PlLocale *style) {
    if (*text == '-')
        pl_put(out, text++, 1);
    size_t whole = strspn(text, "0123456789");
    if (whole)
        put_whole(out, text, whole, style);
    text += whole;
    if (whole && *text == '.')
        pl_put(out, style->point, strlen(style->point)), text++;
    pl_put(out, text, strlen(text));
}
static void drop_zeros(PlText *out) {
    while (out->bytes[out->len - 1] == '0')
        out->len--;
    if (out->bytes[out->len - 1] == '.')
        out->len--;
}
/* As C's printf for a float. An exact number is written from its digits. */
static bool put_number(Pl *p, PlText *out, Term *x, char directive, int64_t n,
                       const PlLocale *locale) {
    bool capital = directive == 'E' || directive == 'G';
    char style = capital ? (char)(directive - 'A' + 'a') : directive;
    if (n < 0)
        n = 6;
    if (n > INT_MAX / 2)
        return pl_error(p, "format", "argument overflow", NULL);
    if (pl_tag(x) == REAL) {
        char format[] = {'%', '.', '*', directive, 0};
        int len = snprintf(NULL, 0, format, (int)n, pl_f64(x));
        char *text = pl_raw(p->heap, (size_t)len + 1);
        snprintf(text, (size_t)len + 1, format, (int)n, pl_f64(x));
        put_fixed(out, text, style == 'f' ? locale : &ungrouped);
        return true;
    }
    if (*exact_text(p, x) == '-')
        pl_put(out, "-", 1);
    bool shortest = style == 'g';
    int64_t exponent = 0;
    Name digits;
    if (style != 'f') {
        n = shortest ? n - (n > 0) : n;
        digits = leading(p, x, n, &exponent);
        if (!digits)
            return false;
        if (*exact_text(p, x) == '0')
            digits = NULL;
    }
    if (style == 'f' || (shortest && exponent >= -4 && exponent <= n)) {
        n -= shortest ? exponent : 0;
        digits = scaled(p, x, n);
        if (!digits)
            return false;
        put_decimal(out, digits, (size_t)n, style == 'f' ? locale : &ungrouped);
        if (shortest && n)
            drop_zeros(out);
        return true;
    }
    pl_put(out, digits ? digits : "0", 1);
    if (n) {
        pl_put(out, ".", 1);
        for (int64_t i = 1; i <= n; i++)
            pl_put(out, digits ? digits + i : "0", 1);
        if (shortest)
            drop_zeros(out);
    }
    char power[24];
    snprintf(power, sizeof(power), "%c%+03" PRId64, capital ? 'E' : 'e', exponent);
    pl_put(out, power, strlen(power));
    return true;
}
/* The number format of write_term/2 is a format text for one number. */
bool pl_format_number(Pl *p, PlText *out, Name format, Term *x) {
    return pl_format(p, out, (PlPosition){0}, NULL, atom(p, format), cons(p, x, nil(p)), NULL);
}

static bool wrong(Pl *p, char directive, Term *t) {
    char name[] = {directive, 0};
    return pl_error(p, "format_argument_type", name, t);
}
static bool unknown(Pl *p, int c) {
    char name[5];
    pl_utf8(name, c < 0 ? 0 : (uint32_t)c);
    return pl_error(p, "existence_error", "format_character", atom(p, name));
}
/* The number between ~ and the directive. Without one it is -1. */
static bool count(Format *f, Name *text, int64_t *n) {
    Pl *p = f->p;
    *n = -1;
    if (**text == '`') {
        ++*text;
        *n = pl_code(text);
        return *n >= 0 || unknown(p, -1);
    }
    if (**text == '*') {
        ++*text;
        if (f->used == f->n_args)
            return pl_error(p, "format", "not enough arguments", NULL);
        Term *t = f->args[f->used++], *value = value_of(p, t);
        if (!value)
            return false;
        if (pl_tag(value) != INTEGER || pl_i64(value) < 0)
            return wrong(p, '*', value);
        *n = pl_i64(value);
        return true;
    }
    bool negative = **text == '-' && (*text)[1] >= '0' && (*text)[1] <= '9';
    *text += negative;
    for (; **text >= '0' && **text <= '9'; ++*text) {
        *n = 10 * (*n < 0 ? 0 : *n) + (**text - '0');
        if (*n > INT_MAX)
            return pl_error(p, "format", "argument overflow", NULL);
        if (!(*text)[1])
            return unknown(p, **text);
    }
    if (negative)
        *n = -1;
    return true;
}
/* A COLON asks for the numbers of the stream's locale. */
static bool directive(Format *f, int c, int64_t n, bool colon, uint64_t *handed_on) {
    static const PlStyle plain = {.numbervars = true, .priority = 1200},
                         readable = {.quoted = true, .numbervars = true, .priority = 1200},
                         printed = {.quoted = true,
                                    .numbervars = true,
                                    .unicode = true,
                                    .priority = 1200};
    Pl *p = f->p;
    PlText *out = f->out;
    switch (c) {
    case '~': pl_put(out, "~", 1); return true;
    case 'n':
        for (n = n < 0 ? 1 : n; n; n--)
            pl_put(out, "\n", 1);
        return true;
    case 'N':
        if (here(f).column)
            pl_put(out, "\n", 1);
        return true;
    case 't':
        PUSH_TEMP(f->gaps, f->n_gaps, f->gap_cap, ((Gap){out->len, n < 0 ? ' ' : (uint32_t)n}));
        return true;
    case '|':
    case '+': column_stop(f, n, c == '+'); return true;
    }
    if (c < 0 || c > 127 || !strchr("waqpkWidDIeEfgGhHrRsc@", c))
        return unknown(p, c);
    if (f->used == f->n_args)
        return pl_error(p, "format", "not enough arguments", NULL);
    Term *t = f->args[f->used++], *x;
    switch (c) {
    case 'i': return true;
    case '@':
        if (!handed_on)
            return unknown(p, c);
        *handed_on = here(f).column + 1;
        return false;
    case 'p':
        if (handed_on && pl_portrays(p)) {
            *handed_on = here(f).column + 1;
            return false;
        }
        /* fallthrough */
    case 'q': {
        PlStyle style = pl_flagged(p, c == 'p' ? printed : readable);
        return pl_write(p, out, NULL, t, &style);
    }
    case 'w': return pl_write(p, out, NULL, t, &plain);
    case 'k': return pl_write(p, out, NULL, t, &pl_canonical_style);
    case 'W': {
        if (f->used == f->n_args)
            return pl_error(p, "format", "not enough arguments", NULL);
        bool hook = false, ok = pl_write_with(p, out, t, f->args[f->used++], &hook);
        if (hook && !handed_on)
            return unknown(p, c);
        if (hook)
            *handed_on = here(f).column + 1;
        return ok;
    }
    case 'a':
    case 's': {
        Name text = pl_text_of(p, t, c == 's' ? PL_TEXT_LIST : 0, NULL);
        if (!text)
            return p->error ? false : wrong(p, (char)c, t);
        if (c == 'a') {
            pl_put_text(out, text, strlen(text));
            return true;
        }
        for (; *text && n; n--)
            put_code(out, (uint32_t)pl_code(&text));
        for (; n > 0; n--)
            pl_put(out, " ", 1);
        return true;
    }
    case 'c': {
        char bytes[5];
        if (pl_tag(t) != INTEGER || pl_i64(t) < 0 || pl_i64(t) > 0x10ffff ||
            !pl_utf8(bytes, (uint32_t)pl_i64(t)))
            return wrong(p, 'c', t);
        for (n = n < 0 ? 1 : n; n; n--)
            put_code(out, (uint32_t)pl_i64(t));
        return true;
    }
    }
    bool shortest = c == 'h' || c == 'H';
    x = value_of(p, shortest ? unary(p, "float", t) : t);
    if (!x)
        return false;
    if (shortest) {
        char text[700];
        pl_float_string(pl_f64(x), n < 0 ? 3 : n > 320 ? 320 : (int)n, text);
        char *power = strchr(text, 'e');
        if (power && c == 'H')
            *power = 'E';
        pl_put(out, text, strlen(text));
        return true;
    }
    const PlLocale *locale = colon ? f->locale : &ungrouped;
    if (strchr("eEfgG", c))
        return put_number(p, out, x, (char)c, n, locale);
    if (!whole_number(x))
        return wrong(p, (char)c, x);
    if (c == 'r' || c == 'R') {
        if (n >= 0 && (n < 2 || n > 36))
            return pl_domain(p, "radix", integer(p, n));
        pl_radix_text(p, out, x, n < 0 ? 8 : (unsigned)n, c == 'R');
        return true;
    }
    Name digits = exact_text(p, x);
    if (*digits == '-')
        pl_put(out, digits++, 1);
    if (c == 'I') {
        if (n >= PL_UNGROUPED)
            return pl_error(p, "format", "invalid digit group size", NULL);
        char size[] = {n < 0 ? 3 : (char)n, 0};
        put_whole(out, digits, strlen(digits),
                  &(PlLocale){.separator = with_lines.separator, .grouping = size});
        return true;
    }
    if (c == 'D')
        locale = colon ? &with_lines : &with_commas;
    put_decimal(out, digits, n < 0 ? 0 : (size_t)n, locale);
    return true;
}
/* On an error OUT holds the text before the first mark that still waited
 * for its column stop. HANDED_ON tells that the format has to run a goal. */
bool pl_format(Pl *p, PlText *out, PlPosition at, const PlLocale *locale, Term *format, Term *values,
               uint64_t *handed_on) {
    Name text = pl_text_of(p, format, PL_TEXT_LIST, "text");
    if (!text)
        return false;
    Format f = {.p = p, .out = out, .at = at, .line = at.line, .args = &values, .n_args = 1,
                .locale = locale && locale->point ? locale : pl_locale(p)};
    if (pl_is_cell(p, values) || pl_is_nil(p, values)) {
        Term *end = pl_list_tail(values, NULL, true);
        if (!end || pl_tag(end) == VARIABLE)
            return pl_type(p, "list", values);
        pl_items(p, values, false, &f.args, &f.n_args);
    }
    bool ok = true;
    while (ok && *text) {
        const char *next = strchr(text, '~');
        size_t plain = next ? (size_t)(next - text) : strlen(text);
        pl_put_text(out, text, plain);
        text += plain;
        if (!next)
            break;
        text++;
        int64_t n;
        ok = count(&f, &text, &n);
        if (ok) {
            bool colon = *text == ':';
            text += colon;
            ok = directive(&f, pl_code(&text), n, colon, handed_on);
        }
    }
    if (ok && f.used < f.n_args)
        ok = pl_error(p, "format", "too many arguments", NULL);
    if (!ok && f.n_gaps)
        out->len = f.gaps->place;
    pl_drop(f.gaps);
    return ok;
}

/* A text in the encoding of the system's current locale. */
static Name system_text(Pl *p, const char *text) {
    PlText out = {0};
    mbstate_t state = {0};
    wchar_t c;
    for (size_t n = strlen(text), used; n; n -= used, text += used) {
        used = mbrtowc(&c, text, n, &state);
        if (!used || used > n)
            break;
        put_code(&out, (uint32_t)c);
    }
    pl_put(&out, "", 1);
    Name name = intern(p, out.bytes);
    pl_drop(out.bytes);
    return name;
}
/* The locale that the system has under a name, or the one of the environment
 * if the name is empty. */
static bool system_locale(Pl *p, Name name, PlLocale *found) {
    locale_t given = newlocale(LC_NUMERIC_MASK | LC_CTYPE_MASK, name, (locale_t)0);
    if (!given)
        return false;
    locale_t before = uselocale(given);
    const struct lconv *numbers = localeconv();
    size_t groups = strlen(numbers->grouping);
    while (groups > 1 && numbers->grouping[groups - 1] == numbers->grouping[groups - 2])
        groups--;
    char *grouping = pl_raw(p->heap, groups + 1);
    memcpy(grouping, numbers->grouping, groups);
    grouping[groups] = 0;
    *found = (PlLocale){.point = system_text(p, numbers->decimal_point),
                        .separator = system_text(p, numbers->thousands_sep),
                        .grouping = intern(p, grouping)};
    uselocale(before);
    freelocale(given);
    return true;
}
static void name_locale(Pl *p, PlLocale value) {
    PlLocale **last = &p->locales;
    while (*last && (*last)->alias)
        last = &(*last)->next;
    if (!*last)
        *last = memset(pl_alloc(&p->db, sizeof(value)), 0, sizeof(value));
    value.next = (*last)->next;
    **last = value;
}
static PlLocale *named_locale(Pl *p, Name alias) {
    PlLocale *l = p->locales;
    while (l && l->alias != alias)
        l = l->next;
    return l;
}
/* The locale of new streams. At first it is the one of the environment. */
const PlLocale *pl_locale(Pl *p) {
    if (!p->locale.point) {
        if (!system_locale(p, "", &p->locale) && !system_locale(p, "C", &p->locale))
            p->locale = ungrouped;
        p->locale.alias = intern(p, "default");
        name_locale(p, p->locale);
    }
    return &p->locale;
}
static bool read_groups(Pl *p, Term *list, Name *grouping) {
    PlText text = {0};
    bool ok = true, open = false;
    Term *rest = list;
    for (; ok && pl_is_cell(p, rest); rest = arg(rest, 1)) {
        Term *size = arg(rest, 0);
        open = !has(size, "repeat", 1);
        if (!open)
            size = arg(size, 0);
        ok = pl_tag(size) == VARIABLE  ? pl_instantiation(p)
             : pl_tag(size) != INTEGER ? pl_type(p, "integer", size)
             : pl_i64(size) < 1 || pl_i64(size) >= PL_UNGROUPED
                 ? pl_domain(p, "digit_group_size", size)
                 : open || pl_is_nil(p, arg(rest, 1));
        if (ok)
            put_code(&text, (uint32_t)pl_i64(size));
    }
    if (ok && !pl_is_nil(p, rest))
        ok = pl_tag(rest) == VARIABLE ? pl_instantiation(p) : pl_type(p, "list", list);
    if (ok && open)
        put_code(&text, PL_UNGROUPED);
    pl_put(&text, "", 1);
    *grouping = intern(p, text.bytes);
    pl_drop(text.bytes);
    return ok;
}
static Term *groups_term(Pl *p, Name grouping) {
    size_t n = strlen(grouping), sizes = n;
    if (n && grouping[n - 1] == PL_UNGROUPED)
        sizes--;
    Term *list = nil(p);
    for (size_t i = sizes; i; i--) {
        Term *size = integer(p, grouping[i - 1]);
        list = cons(p, i == n ? unary(p, "repeat", size) : size, list);
    }
    return list;
}
static Term *locale_parts(Pl *p, const PlLocale *l) {
    Term *t = functor(p, "$locale", 3);
    *pl_arg_slot(t, 0) = atom(p, l->point);
    *pl_arg_slot(t, 1) = atom(p, l->separator);
    *pl_arg_slot(t, 2) = groups_term(p, l->grouping);
    return t;
}
/* A locale is known by its name as long as it has one. */
Term *pl_locale_term(Pl *p, const PlLocale *l) {
    const PlLocale *named = l->alias ? named_locale(p, l->alias) : NULL;
    return named && named->point == l->point && named->separator == l->separator &&
                   named->grouping == l->grouping
               ? atom(p, l->alias)
               : locale_parts(p, l);
}
bool pl_read_locale(Pl *p, Term *t, PlLocale *found) {
    if (pl_tag(t) == VARIABLE)
        return pl_instantiation(p);
    const PlLocale *current = pl_locale(p), *l;
    if (is_atom(t)) {
        l = named_locale(p, pl_name(t));
        if (!l && !strcmp(pl_name(t), "current_locale"))
            l = current;
        if (!l)
            return pl_error(p, "existence_error", "locale", t);
        *found = *l;
        return true;
    }
    if (!has(t, "$locale", 3) || !is_atom(arg(t, 0)) || !is_atom(arg(t, 1)))
        return pl_type(p, "locale", t);
    *found = (PlLocale){.point = pl_name(arg(t, 0)), .separator = pl_name(arg(t, 1))};
    return read_groups(p, arg(t, 2), &found->grouping);
}
/* What the library builds the predicates about locales from. */
bool pl_locale_service(Pl *p, Term *call, bool *found) {
    PlLocale locale;
    *found = true;
    if (has(call, "current_locale", 1))
        return unify(p, arg(call, 0), pl_locale_term(p, pl_locale(p)));
    if (has(call, "set_locale", 1)) {
        if (!pl_read_locale(p, arg(call, 0), &locale))
            return false;
        p->locale = locale;
        for (Stream *s = p->streams; s; s = s->next)
            if (s->standard || s == p->in || s == p->out)
                s->locale = locale;
        return true;
    }
    if (has(call, "locale_destroy", 1)) {
        if (!pl_read_locale(p, arg(call, 0), &locale))
            return false;
        PlLocale *named = locale.alias ? named_locale(p, locale.alias) : NULL;
        if (named)
            named->alias = NULL;
        return true;
    }
    if (has(call, "locale_names", 1)) {
        Term **names = NULL;
        size_t n = 0, cap = 0;
        pl_locale(p);
        for (const PlLocale *l = p->locales; l; l = l->next)
            if (l->alias)
                PUSH_TEMP(names, n, cap, atom(p, l->alias));
        Term *list = pl_list(p, names, n);
        pl_drop(names);
        return unify(p, arg(call, 0), list);
    }
    /* locale_parts(Default, Parts) */
    if (has(call, "locale_parts", 2)) {
        Term *t = arg(call, 0);
        Name name = is_atom(t) || pl_tag(t) == PL_TEXT_STRING ? pl_text_of(p, t, 0, NULL) : NULL;
        bool named = !name || (is_atom(t) && (pl_locale(p), named_locale(p, name)));
        if (!named && system_locale(p, name, &locale))
            return unify(p, arg(call, 1), locale_parts(p, &locale));
        return pl_read_locale(p, t, &locale) && unify(p, arg(call, 1), locale_parts(p, &locale));
    }
    /* locale_create(Parts, Alias, Locale) */
    if (has(call, "locale_create", 3)) {
        Term *alias = arg(call, 1);
        if (!pl_read_locale(p, arg(call, 0), &locale))
            return false;
        if (is_atom(alias)) {
            locale.alias = pl_name(alias);
            if (named_locale(p, locale.alias))
                return pl_permission(p, "create", "locale", alias);
            name_locale(p, locale);
        }
        return unify(p, arg(call, 2), pl_locale_term(p, &locale));
    }
    *found = false;
    return false;
}
