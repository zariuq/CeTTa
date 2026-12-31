#define _GNU_SOURCE
#include "activation.h"
#include "utf8.h"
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
static void fill_codes(char *dst, const uint8_t bytes[4], size_t width, size_t count) {
    if (width == 1) {
        memset(dst, bytes[0], count);
        return;
    }
    for (size_t j = 0; j < count; ++j)
        memcpy(dst + j * width, bytes, width);
}
static bool repeat_code(Format *f, uint32_t code, uint64_t count) {
    uint8_t bytes[4];
    size_t width = cetta_utf8_encode(code, bytes);
    if (!pl_result_fits(f->p, f->out->len, count, width))
        return false;
    if (count)
        fill_codes(pl_extend_text(f->out, count * width), bytes, width, count);
    return true;
}
static bool column_stop(Format *f, int64_t n, bool relative) {
    PlText *out = f->out;
    PlPosition at = here(f);
    if (at.line != f->line)
        f->stop = 0;
    uint64_t target = n < 0 ? (relative ? 8 : at.column) : (uint64_t)n;
    if (relative && __builtin_add_overflow(target, f->stop, &target))
        target = UINT64_MAX;
    if (target > at.column) {
        uint64_t missing = target - at.column;
        if (!f->n_gaps)
            PUSH_TEMP(f->gaps, f->n_gaps, f->gap_cap, ((Gap){out->len, ' '}));
        size_t n_gaps = f->n_gaps, from = out->len;
        /* Reserve the final extent once. Moving from right to left
         * preserves every unread piece of the original text. */
        size_t to = from;
        uint64_t each = missing / n_gaps, extra = n_gaps - missing % n_gaps;
        uint8_t bytes[4];
        for (size_t i = 0; i < n_gaps; ++i) {
            uint64_t count = each + (i >= extra);
            size_t width = cetta_utf8_encode(f->gaps[i].fill, bytes);
            if (!pl_result_fits(f->p, to, count, width))
                return false;
            to += count * width;
        }
        pl_extend_text(out, to - from);
        for (size_t i = n_gaps; i; i--) {
            Gap gap = f->gaps[i - 1];
            size_t width = cetta_utf8_encode(gap.fill, bytes);
            size_t count = each + (i > extra);
            size_t text = from - gap.place;
            to -= text;
            memmove(out->bytes + to, out->bytes + gap.place, text);
            to -= count * width;
            fill_codes(out->bytes + to, bytes, width, count);
            from = gap.place;
        }
        f->at.characters += missing;
        f->seen = out->len;
    }
    /* A field wider than its stop keeps all its bytes. The next
     * field starts counting at the requested stop even in that case.
     * Stream emission counts the physical columns independently. */
    f->at.column = target;
    f->line = f->at.line;
    f->stop = target;
    f->n_gaps = 0;
    return true;
}

static Term *value_of(Pl *p, Term *t) {
    Term *value = variable(p);
    return pl_compute(p, value, t) ? deref(value) : NULL;
}
static Name exact_text(Pl *p, Term *x) {
    if (pl_exact_leaf(pl_tag(x)))
        return pl_exact_text(p, pl_leaf_atom(x), p->heap);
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
                      with_commas = {.point = ".", .separator = ",", .grouping = "3,"},
                      /* as a program could write the number */
                      with_lines = {.point = ".", .separator = "_", .grouping = "3,"};

/* The next size, or the largest number if it is still larger. */
static size_t next_group(Name *grouping) {
    char *end;
    size_t size = strtoull(*grouping, &end, 10);
    *grouping = end + 1;
    return size;
}

/* Does a group of digits start where RIGHT digits are still to come? */
static bool grouped(Name grouping, size_t right) {
    size_t size = 0;
    while (*grouping) {
        if (*grouping == '-')
            return false;
        size = next_group(&grouping);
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
    if (pl_tag(x) == REAL) {
        /* No float has as many digits as this. What follows them are zeros. */
        enum { DIGITS = 1100 };
        int exact = n < DIGITS ? (int)n : DIGITS;
        bool number = isfinite(pl_f64(x)), point = style != 'g' && number;
        if (point && !pl_result_fits(p, out->len, (uint64_t)(n - exact), 1))
            return false;
        char format[] = {'%', '.', '*', directive, 0};
        int len = snprintf(NULL, 0, format, exact, pl_f64(x));
        char *text = pl_raw(p->heap, (size_t)len + 1);
        snprintf(text, (size_t)len + 1, format, exact, pl_f64(x));
        char *power = style == 'e' && number ? strpbrk(text, "eE") : NULL;
        char mark = power ? *power : 0;
        if (power)
            *power = 0;
        put_fixed(out, text, style == 'f' ? locale : &ungrouped);
        if (point && n > exact)
            memset(pl_extend_text(out, (size_t)(n - exact)), '0', (size_t)(n - exact));
        if (power) {
            pl_put(out, &mark, 1);
            pl_put(out, power + 1, strlen(power + 1));
        }
        return true;
    }
    if (!pl_result_fits(p, out->len, (uint64_t)n, 1))
        return false;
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
        bool big = pl_tag(value) == PL_BIGINT;
        if (big ? *exact_text(p, value) == '-' : pl_tag(value) != INTEGER || pl_i64(value) < 0)
            return wrong(p, '*', value);
        *n = big ? INT64_MAX : pl_i64(value);
        return true;
    }
    bool negative = **text == '-' && (*text)[1] >= '0' && (*text)[1] <= '9';
    *text += negative;
    for (; **text >= '0' && **text <= '9'; ++*text) {
        if (*n < 0)
            *n = 0;
        if (__builtin_mul_overflow(*n, 10, n) || __builtin_add_overflow(*n, **text - '0', n))
            *n = INT64_MAX;
        if (!(*text)[1])
            return unknown(p, **text);
    }
    if (negative)
        *n = -1;
    return true;
}
static bool defined_directive(const Pl *p, int c) {
    for (size_t i = 0; i < p->n_directives; ++i)
        if (p->directives[i] == (uint32_t)c)
            return true;
    return false;
}
/* '$format_predicate'(+Code): the library runs a goal for ~Code. */
static bool format_predicate(Pl *p, const PlCall *call) {
    const Atom *code = pl_value(p, call->args[0]);
    if (!pl_is_int64(code) || defined_directive(p, (int)code->ground.ival))
        return pl_is_int64(code);
    PUSH(p->directives, p->n_directives, p->directive_cap, (uint32_t)code->ground.ival);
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
    if (p->n_directives && c > 0) {
        /* what such a goal has written, not meant for a definition of ~a */
        if (c == 'a' && f->used < f->n_args && has(f->args[f->used], "$portrayed", 1)) {
            Name text = pl_text_of(p, arg(f->args[f->used++], 0), 0, NULL);
            if (text)
                pl_put_text(out, text, strlen(text));
            return text != NULL;
        }
        if (defined_directive(p, c)) {
            if (!handed_on)
                return unknown(p, c);
            *handed_on = here(f).column + 1;
            return false;
        }
    }
    switch (c) {
    case '~': pl_put(out, "~", 1); return true;
    case 'n': return repeat_code(f, '\n', n < 0 ? 1 : (uint64_t)n);
    case 'N':
        if (here(f).column)
            pl_put(out, "\n", 1);
        return true;
    case 't':
        if (n >= 0 && (n > 0x10ffff || !cetta_utf8_scalar_valid((uint32_t)n)))
            return pl_error(p, "representation_error", "character_code", NULL);
        PUSH_TEMP(f->gaps, f->n_gaps, f->gap_cap, ((Gap){out->len, n < 0 ? ' ' : (uint32_t)n}));
        return true;
    case '|':
    case '+': return column_stop(f, n, c == '+');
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
    case 'q':
    case 'w': {
        PlStyle style = pl_flagged(p, c == 'p' ? printed : c == 'q' ? readable : plain);
        if (handed_on && ((c == 'p' && pl_portrays(p)) || pl_wants_attributes(p, &style))) {
            *handed_on = here(f).column + 1;
            return false;
        }
        return pl_write(p, out, NULL, t, &style);
    }
    case 'k':
        if (handed_on && pl_wants_attributes(p, &pl_canonical_style)) {
            *handed_on = here(f).column + 1;
            return false;
        }
        return pl_write(p, out, NULL, t, &pl_canonical_style);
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
        return n <= 0 || repeat_code(f, ' ', (uint64_t)n);
    }
    case 'c': {
        if (pl_tag(t) != INTEGER || pl_i64(t) < 0 || pl_i64(t) > 0x10ffff ||
            !cetta_utf8_scalar_valid((uint32_t)pl_i64(t)))
            return wrong(p, 'c', t);
        return repeat_code(f, (uint32_t)pl_i64(t), n < 0 ? 1 : (uint64_t)n);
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
        char size[24] = "";
        if (n)
            snprintf(size, sizeof(size), "%" PRId64 ",", n < 0 ? 3 : n);
        put_whole(out, digits, strlen(digits),
                  &(PlLocale){.separator = with_lines.separator, .grouping = size});
        return true;
    }
    if (c == 'D')
        locale = colon ? &with_lines : &with_commas;
    if (n > 0 && !pl_result_fits(p, out->len, (uint64_t)n, 1))
        return false;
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
    /* A byte for each size. The largest one says that no more groups follow. */
    char *grouping = pl_raw(p->heap, 5 * groups + 1), *end = grouping;
    *end = 0;
    for (size_t i = 0; i < groups; ++i)
        end += numbers->grouping[i] == CHAR_MAX ? sprintf(end, "-") : sprintf(end, "%d,", numbers->grouping[i]);
    *found = (PlLocale){.point = system_text(p, numbers->decimal_point),
                        .separator = system_text(p, numbers->thousands_sep),
                        .grouping = intern(p, grouping)};
    uselocale(before);
    freelocale(given);
    return true;
}
/* A new locale, which can lose its alias, but keeps its number. */
static void add_locale(Pl *p, PlLocale *value) {
    PlLocale **last = &p->locales;
    value->number = 1;
    for (; *last; last = &(*last)->next)
        value->number = (*last)->number + 1;
    *last = pl_alloc(&p->db, sizeof(**last));
    value->next = NULL;
    **last = *value;
}
static PlLocale *named_locale(Pl *p, Name alias) {
    PlLocale *l = p->locales;
    while (l && l->alias != alias)
        l = l->next;
    return l;
}
static const PlLocale *numbered_locale(Pl *p, const Atom *handle) {
    uint64_t number;
    const PlLocale *l = pl_locale_number(p, handle, &number) ? p->locales : NULL;
    while (l && l->number != number)
        l = l->next;
    return l;
}
/* The locale of new streams. At first it is the one of the environment. */
const PlLocale *pl_locale(Pl *p) {
    if (!p->locale.point) {
        if (!system_locale(p, "", &p->locale) && !system_locale(p, "C", &p->locale))
            p->locale = ungrouped;
        p->locale.alias = intern(p, "default");
        add_locale(p, &p->locale);
    }
    return &p->locale;
}
/* Only the last size can be repeat(Size). The digits before all groups stay
 * together without one. */
static bool read_groups(Pl *p, Atom *list, Name *grouping) {
    PlText sizes = {0};
    PlListWalk walk = pl_walk_list(list);
    PlListPart part;
    Atom *item;
    bool ok = true, repeats = false;
    while ((part = pl_next_item(p, &walk, &item)) == PL_ITEM && (ok = !repeats)) {
        int64_t size;
        const Atom *v = pl_value(p, item);
        if ((repeats = pl_has(v, "repeat", 1)))
            item = pl_part(p, v, 0);
        ok = pl_int_argument(p, item, &size) &&
             (size > 0 || pl_atom_domain(p, "digit_group_size", item));
        if (!ok)
            break;
        char digits[24];
        const Atom *number = pl_value(p, item);
        Name whole = pl_is_bigint(number) ? pl_exact_text(p, number, &p->scratch) : digits;
        snprintf(digits, sizeof(digits), "%" PRId64, size);
        pl_put(&sizes, whole, strlen(whole));
        pl_put(&sizes, ",", 1);
    }
    if (ok && part != PL_LIST_END)
        ok = pl_atom_type(p, "list", walk.rest);
    if (ok && walk.count && !repeats)
        pl_put(&sizes, "-", 1);
    pl_put(&sizes, "", 1);
    *grouping = intern(p, sizes.bytes);
    pl_drop(sizes.bytes);
    return ok;
}
static Atom *groups(Pl *p, Name grouping) {
    Atom **items = pl_raw(&p->scratch, (strlen(grouping) + 1) * sizeof(*items));
    size_t n = 0;
    while (*grouping && *grouping != '-') {
        size_t width = strcspn(grouping, ",");
        char *digits = pl_raw(&p->scratch, width + 1);
        memcpy(digits, grouping, width);
        digits[width] = 0;
        items[n++] = width < 19 ? pl_integer_atom(p, strtoll(digits, NULL, 10))
                                : pl_require_atom(atom_bigint(&p->run.scan->terms, digits));
        grouping += width + 1;
    }
    if (n && !*grouping)
        items[n - 1] = pl_term(p, "repeat", items[n - 1]);
    return pl_atom_list(p, items, n, NULL);
}
static Atom *parts(Pl *p, const PlLocale *l) {
    return pl_term(p, "$locale", pl_symbol_atom(p, l->point), pl_symbol_atom(p, l->separator),
                   groups(p, l->grouping));
}
/* A locale is known by its name as long as it has one. */
Atom *pl_locale_atom(Pl *p, const PlLocale *l) {
    const PlLocale *named = l->alias ? named_locale(p, l->alias) : NULL;
    return named && named->number == l->number ? pl_symbol_atom(p, l->alias)
                                               : pl_locale_handle(p, l->number);
}
bool pl_read_locale(Pl *p, Atom *x, PlLocale *found) {
    const Atom *v = pl_value(p, x);
    const PlLocale *current = pl_locale(p), *l = numbered_locale(p, v);
    if (!l && v->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "locale", x);
    if (!l)
        l = named_locale(p, pl_symbol_spelling(p, atom_symbol_current_id(v)));
    if (!l && pl_has(v, "current_locale", 0))
        l = current;
    if (!l)
        return pl_atom_existence(p, "locale", x);
    *found = *l;
    return true;
}
static bool read_parts(Pl *p, Atom *x, PlLocale *found) {
    const Atom *v = pl_value(p, x);
    if (!pl_has(v, "$locale", 3))
        return pl_atom_type(p, "locale", x);
    const Atom *point = pl_part(p, v, 0), *separator = pl_part(p, v, 1);
    if (point->kind != ATOM_SYMBOL || separator->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "locale", x);
    *found = (PlLocale){.point = pl_symbol_spelling(p, atom_symbol_current_id(point)),
                        .separator = pl_symbol_spelling(p, atom_symbol_current_id(separator))};
    return read_groups(p, pl_part(p, v, 2), &found->grouping);
}
static bool current_locale(Pl *p, const PlCall *call) {
    return meet(p, call->args[0], pl_locale_atom(p, pl_locale(p)));
}
static bool set_locale(Pl *p, const PlCall *call) {
    PlLocale locale;
    if (!pl_read_locale(p, call->args[0], &locale))
        return false;
    p->locale = locale;
    for (Stream *s = p->streams; s; s = s->next)
        if (s->standard || s == p->in || s == p->out)
            s->locale = locale;
    return true;
}
static bool locale_destroy(Pl *p, const PlCall *call) {
    PlLocale locale;
    if (!pl_read_locale(p, call->args[0], &locale))
        return false;
    PlLocale *named = locale.alias ? named_locale(p, locale.alias) : NULL;
    if (named)
        named->alias = NULL;
    return true;
}
/* '$locale_names'(-Names), and '$locale_handles'(-Handles) of those without one */
static bool locale_names(Pl *p, const PlCall *call) {
    Atom **names = NULL;
    size_t n = 0, room = 0;
    pl_locale(p);
    for (const PlLocale *l = p->locales; l; l = l->next)
        if ((l->alias == NULL) == (bool)call->signature->variant)
            PUSH_TEMP(names, n, room, pl_locale_atom(p, l));
    Atom *list = pl_atom_list(p, names, n, NULL);
    pl_drop(names);
    return meet(p, call->args[0], list);
}
/* '$locale_parts'(+Default, -Parts): Default is a locale, or what the system
 * calls one. */
static bool locale_parts(Pl *p, const PlCall *call) {
    PlLocale locale;
    Atom *x = call->args[0];
    const Atom *v = pl_value(p, x);
    pl_locale(p);
    if (pl_is_string(v) ||
        (v->kind == ATOM_SYMBOL && !named_locale(p, pl_symbol_spelling(p, atom_symbol_current_id(v))))) {
        Name name = pl_system_text(p, x, 0, "locale");
        if (!name)
            return false;
        if (system_locale(p, name, &locale))
            return meet(p, call->args[1], parts(p, &locale));
        if (pl_is_string(v))
            return pl_atom_existence(p, "locale", x);
    }
    return pl_read_locale(p, x, &locale) && meet(p, call->args[1], parts(p, &locale));
}
/* '$locale_create'(+Parts, ?Alias, -Locale) */
static bool locale_create(Pl *p, const PlCall *call) {
    PlLocale locale;
    pl_locale(p);
    if (!read_parts(p, call->args[0], &locale))
        return false;
    const Atom *alias = pl_value(p, call->args[1]);
    if (alias->kind == ATOM_SYMBOL) {
        locale.alias = pl_symbol_spelling(p, atom_symbol_current_id(alias));
        if (named_locale(p, locale.alias))
            return pl_atom_permission(p, "create", "locale", call->args[1]);
    }
    add_locale(p, &locale);
    return meet(p, call->args[2], pl_locale_atom(p, &locale));
}
const PlSignature pl_locale_operations[] = {
    {"$format_predicate", 1, PL_COMMAND, .holds = format_predicate},
    {"current_locale", 1, PL_COMMAND, .holds = current_locale},
    {"set_locale", 1, PL_COMMAND, .holds = set_locale},
    {"locale_destroy", 1, PL_COMMAND, .holds = locale_destroy},
    {"$locale_names", 1, PL_COMMAND, .holds = locale_names},
    {"$locale_handles", 1, PL_COMMAND, .holds = locale_names, .variant = 1},
    {"$locale_parts", 2, PL_COMMAND, .holds = locale_parts},
    {"$locale_create", 3, PL_COMMAND, .holds = locale_create},
    {0}};
