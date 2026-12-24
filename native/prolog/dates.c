/* Time stamps, civil dates, and the locale of the C library, which knows how
 * a place writes them and how it sorts its words. */
#define _GNU_SOURCE
#include "internal.h"
#include "petta_runtime.h"
#include "petta_numeric.h"
#include <locale.h>
#include <time.h>
#include <wchar.h>

/* A session has a locale of its own, so that a program that embeds it keeps
 * the one it has. */
enum { CATEGORIES = 6 };
static const struct {
    const char *name, *variable;
    int mask;
    bool environment; /* the others start as C */
} categories[CATEGORIES] = {{"ctype", "LC_CTYPE", LC_CTYPE_MASK, true},
                            {"numeric", "LC_NUMERIC", LC_NUMERIC_MASK, false},
                            {"time", "LC_TIME", LC_TIME_MASK, true},
                            {"collate", "LC_COLLATE", LC_COLLATE_MASK, true},
                            {"monetary", "LC_MONETARY", LC_MONETARY_MASK, false},
                            {"messages", "LC_MESSAGES", LC_MESSAGES_MASK, true}};
struct PlHostLocale {
    locale_t chosen, plain;
    Name names[CATEGORIES];
};

static const char *environment(const char *variable) {
    const char *order[] = {"LC_ALL", variable, "LANG"};
    for (unsigned i = 0; i < 3; i++) {
        const char *value = getenv(order[i]);
        if (value && *value)
            return value;
    }
    return "C";
}
/* The empty name is that of the environment. */
static bool choose(Pl *p, struct PlHostLocale *l, unsigned i, const char *name) {
    if (!*name)
        name = environment(categories[i].variable);
    locale_t changed = newlocale(categories[i].mask, name, l->chosen);
    if (!changed)
        return false;
    l->chosen = changed;
    l->names[i] = intern(p, name);
    return true;
}
static struct PlHostLocale *host_locale(Pl *p) {
    struct PlHostLocale *l = p->host_locale;
    if (l)
        return l;
    l = calloc(1, sizeof(*l));
    if (l && (l->plain = newlocale(LC_ALL_MASK, "C", (locale_t)0)))
        l->chosen = duplocale(l->plain);
    p->host_locale = l;
    if (!l || !l->chosen) {
        pl_free_host_locale(p);
        pl_exhausted();
    }
    for (unsigned i = 0; i < CATEGORIES; i++) {
        l->names[i] = intern(p, "C");
        if (categories[i].environment)
            choose(p, l, i, "");
    }
    return l;
}
void pl_free_host_locale(Pl *p) {
    struct PlHostLocale *l = p->host_locale;
    p->host_locale = NULL;
    if (l && l->chosen)
        freelocale(l->chosen);
    if (l && l->plain)
        freelocale(l->plain);
    free(l);
}

/* One name if the categories agree, else LC_CTYPE=A;LC_NUMERIC=B and so on. */
static Name all_names(Pl *p, const struct PlHostLocale *l) {
    PlText all = {0};
    bool same = true;
    for (unsigned i = 0; i < CATEGORIES; i++) {
        same = same && l->names[i] == l->names[0];
        const char *parts[] = {i ? ";" : "", categories[i].variable, "=", l->names[i]};
        for (unsigned j = 0; j < 4; j++)
            pl_put(&all, parts[j], strlen(parts[j]));
    }
    pl_put(&all, "", 1);
    Name name = same ? l->names[0] : intern(p, all.bytes);
    pl_drop(all.bytes);
    return name;
}
/* All categories change or none. */
static bool choose_all(Pl *p, struct PlHostLocale *l, const char *name) {
    struct PlHostLocale old = *l;
    if (!(l->chosen = duplocale(old.chosen))) {
        *l = old;
        pl_exhausted();
    }
    bool ok = true;
    for (unsigned i = 0; ok && i < CATEGORIES; i++) {
        const char *one = name;
        char *part = NULL;
        if (strchr(name, '=')) {
            size_t n = strlen(categories[i].variable);
            for (one = name; one && (strncmp(one, categories[i].variable, n) || one[n] != '=');)
                if ((one = strchr(one, ';')))
                    one++;
            if (!one)
                continue;
            one = part = strndup(one + n + 1, strcspn(one + n + 1, ";"));
        }
        ok = one && choose(p, l, i, one);
        free(part);
    }
    if (ok)
        freelocale(old.chosen);
    else {
        freelocale(l->chosen);
        *l = old;
    }
    return ok;
}
static bool set_locale(Pl *p, Term *category, Term *old, Term *new) {
    if (!is_atom(category))
        return pl_type(p, "atom", category);
    unsigned i = 0;
    bool all = has(category, "all", 0);
    while (!all && i < CATEGORIES && !has(category, categories[i].name, 0))
        i++;
    if (i == CATEGORIES)
        return pl_domain(p, "category", category);
    struct PlHostLocale *l = host_locale(p);
    if (!unify(p, old, atom(p, all ? all_names(p, l) : l->names[i])))
        return false;
    new = deref(new);
    if (pl_tag(new) == VARIABLE)
        return true;
    if (!is_atom(new))
        return pl_type(p, "atom", new);
    return (all ? choose_all(p, l, pl_name(new)) : choose(p, l, i, pl_name(new))) ||
           pl_error(p, "existence_error", "locale", new);
}

/* A text whose characters are in the order in which the locale sorts the
 * original. The C library's weights can be larger than any character. */
static bool collation_key(Pl *p, Term *text, Term *key) {
    Name name = pl_text_of(p, text, PL_TEXT_LIST, "string");
    if (!name)
        return false;
    ArenaMark mark = arena_mark(&p->scratch);
    size_t n = strlen(name);
    wchar_t *from = pl_raw(&p->scratch, (n + 1) * sizeof(*from)), *end = from;
    while (*name)
        *end++ = (wchar_t)pl_code(&name);
    *end = 0;
    locale_t chosen = host_locale(p)->chosen;
    size_t size = wcsxfrm_l(NULL, from, 0, chosen);
    wchar_t *to = pl_raw(&p->scratch, (size + 1) * sizeof(*to));
    wcsxfrm_l(to, from, size + 1, chosen);
    PlText out = {0};
    for (; *to; to++) {
        uint32_t weight = (uint32_t)*to, parts[2] = {weight, 0};
        if (weight >= 0xd800) {
            parts[0] = 0xe000 + (weight >> 15);
            parts[1] = 1 + (weight & 0x7fff);
        }
        for (unsigned i = 0; i < 2 && parts[i]; i++) {
            char code[8];
            pl_utf8(code, parts[i]);
            pl_put(&out, code, strlen(code));
        }
    }
    pl_put(&out, "", 1);
    arena_reset(&p->scratch, mark);
    Term *result = pl_string_text(p, out.bytes);
    pl_drop(out.bytes);
    return unify(p, key, result);
}

static bool number(Pl *p, Term *x, const char *type, double *out) {
    if (pl_tag(x) == INTEGER)
        *out = (double)pl_i64(x);
    else if (pl_tag(x) == REAL)
        *out = pl_f64(x);
    else if (pl_number(pl_tag(x))) {
        Term *value = variable(p);
        if (!pl_compute(p, value, unary(p, "float", x)))
            return false;
        *out = pl_f64(deref(value));
    } else
        return pl_type(p, type, x);
    return true;
}

/* The fields of a time stamp, WEST seconds west of UTC or in the time zone
 * of this place. */
static bool calendar(Pl *p, Term *stamp, double instant, const int64_t *west, struct tm *tm) {
    double seconds = floor(instant) - (west ? (double)*west : 0);
    if (!(seconds >= -0x1p62 && seconds < 0x1p62))
        return pl_domain(p, "time_stamp", stamp);
    time_t t = (time_t)seconds;
    if (!(west ? gmtime_r(&t, tm) : localtime_r(&t, tm)))
        return pl_domain(p, "time_stamp", stamp);
    if (west) {
        tm->tm_gmtoff = -(long)*west;
        tm->tm_zone = "-";
    }
    return true;
}
static bool stamp_date(Pl *p, Term *stamp, Term *date, Term *zone) {
    double instant;
    int64_t west = 0;
    struct tm tm;
    bool local = has(zone, "local", 0), utc = has(zone, "UTC", 0);
    if (!number(p, stamp, "float", &instant))
        return false;
    if (pl_tag(zone) == INTEGER) {
        west = pl_i64(zone);
        if (west < INT32_MIN || west > INT32_MAX)
            return pl_domain(p, "timezone", zone);
    } else if (!local && !utc)
        return is_atom(zone) ? pl_domain(p, "timezone", zone) : pl_type(p, "integer", zone);
    if (!calendar(p, stamp, instant, local ? NULL : &west, &tm))
        return false;
    Term *fields[] = {integer(p, (int64_t)tm.tm_year + 1900),
                      integer(p, (int64_t)tm.tm_mon + 1),
                      integer(p, tm.tm_mday),
                      integer(p, tm.tm_hour),
                      integer(p, tm.tm_min),
                      real(p, tm.tm_sec + (instant - floor(instant))),
                      integer(p, -tm.tm_gmtoff),
                      atom(p, utc ? "UTC" : tm.tm_zone),
                      atom(p, !local ? "-" : tm.tm_isdst > 0 ? "true" : "false")};
    Term *d = functor(p, "date", 9);
    pl_fill(d, 0, fields, 9);
    return unify(p, date, d);
}

/* The time that a date names. Its fields need not be within their ranges: the
 * 31st of February is a day in March. A date/9 can leave out fields from the
 * right, which then get their least values, and what it does not know about
 * its time zone, which then is the one of this place. TM has the fields of a
 * date/9 as they were given, and the day of the week and of the year that
 * they mean. */
static bool civil(Pl *p, Term *d, double *stamp, struct tm *tm) {
    if (!has(d, "date", 9) && !has(d, "date", 3))
        return pl_type(p, "time", d);
    bool full = pl_arity(d) == 9, left_out = false;
    int field[5] = {0, 1, 1, 0, 0};
    double seconds = 0;
    for (unsigned i = 0; i < (full ? 6u : 3u); i++) {
        Term *f = arg(d, i);
        if (pl_tag(f) == VARIABLE && full && i) {
            left_out = true;
            if (!unify(p, f, i < 5 ? integer(p, field[i]) : real(p, 0)))
                return false;
        } else if (pl_tag(f) == VARIABLE || left_out)
            return pl_instantiation(p);
        else if (i == 5) {
            if (!number(p, f, "float", &seconds))
                return false;
        } else if (pl_tag(f) != INTEGER && pl_tag(f) != PL_BIGINT)
            return pl_type(p, "integer", f);
        else if (pl_tag(f) == PL_BIGINT || pl_i64(f) < INT_MIN + 1900 || pl_i64(f) > INT_MAX)
            return pl_fault(p, unary(p, "representation_error", unary(p, "int", f)));
        else
            field[i] = (int)pl_i64(f);
    }
    double whole = fabs(seconds) < INT_MAX ? floor(seconds) : 0;
    *tm = (struct tm){.tm_year = field[0] - 1900,
                      .tm_mon = field[1] - 1,
                      .tm_mday = field[2],
                      .tm_hour = field[3],
                      .tm_min = field[4],
                      .tm_sec = (int)whole,
                      .tm_zone = "-"};
    struct tm day = *tm;
    day.tm_wday = -1;
    double wall = (double)timegm(&day);
    if (day.tm_wday < 0)
        return pl_domain(p, "date", d);
    tm->tm_wday = day.tm_wday;
    tm->tm_yday = day.tm_yday;
    if (!full) {
        tm->tm_year = day.tm_year;
        tm->tm_mon = day.tm_mon;
        tm->tm_mday = day.tm_mday;
    }

    Term *west = full ? arg(d, 6) : NULL, *zone = full ? arg(d, 7) : NULL,
         *saving = full ? arg(d, 8) : NULL;
    int given = !full                        ? -1
                : has(saving, "true", 0)     ? 1
                : has(saving, "false", 0)    ? 0
                : pl_tag(saving) == VARIABLE ? -1
                : has(saving, "-", 0)        ? -1
                                             : -2;
    bool named = full && pl_tag(zone) != VARIABLE;
    bool placed = full && pl_tag(west) != VARIABLE;
    if (placed && pl_tag(west) != INTEGER)
        return pl_type(p, "integer", west);
    if (named && !is_atom(zone))
        return pl_type(p, "atom", zone);
    if (given == -2)
        return pl_type(p, "bool", saving);
    named = named && strcmp(pl_name(zone), "-");
    if (placed) {
        *stamp = wall + (seconds - whole) + (double)pl_i64(west);
        tm->tm_gmtoff = -(long)pl_i64(west);
    }
    if (!placed || !named) {
        struct tm here = *tm;
        here.tm_isdst = given;
        here.tm_wday = -1;
        time_t t = mktime(&here);
        bool known = here.tm_wday >= 0;
        if (!known && !placed)
            return pl_error(p, "representation_error", "dst", NULL);
        /* A winter day can be given in summer time, and has its offset. */
        bool other = known && given >= 0 && (here.tm_isdst > 0) != given;
        if (known)
            tm->tm_zone = other ? tzname[given] : here.tm_zone;
        if (!placed) {
            *stamp = (double)t + (seconds - whole);
            tm->tm_gmtoff = other ? (long)(wall - (double)t) : here.tm_gmtoff;
            tm->tm_isdst = given >= 0 ? given : here.tm_isdst > 0;
            if (full && (!unify(p, west, integer(p, -tm->tm_gmtoff)) ||
                         (pl_tag(zone) == VARIABLE && !unify(p, zone, atom(p, tm->tm_zone))) ||
                         (pl_tag(saving) == VARIABLE &&
                          !unify(p, saving, atom(p, tm->tm_isdst ? "true" : "false")))))
                return false;
        }
    }
    if (named)
        tm->tm_zone = pl_name(zone);
    return true;
}
static bool date_stamp(Pl *p, Term *date, Term *stamp) {
    double instant;
    struct tm tm;
    return civil(p, date, &instant, &tm) && unify(p, stamp, real(p, instant));
}

/* One directive of the C library, in wide characters because the names of a
 * locale need not be in UTF-8. The space tells an empty text, such as %p in
 * a locale without day periods, from one that is too long. */
static void library_text(PlText *out, const wchar_t *directive, const struct tm *tm,
                         locale_t names) {
    wchar_t piece[512];
    if (!wcsftime_l(piece, sizeof(piece) / sizeof(*piece), directive, tm, names))
        pl_exhausted();
    for (wchar_t *c = piece + 1; *c; c++) {
        char code[8];
        pl_utf8(code, (uint32_t)*c);
        pl_put(out, code, strlen(code));
    }
}
static bool time_text(Pl *p, PlText *out, Name format, double stamp, const struct tm *tm,
                      bool posix) {
    struct PlHostLocale *l = host_locale(p);
    for (Name s = format; *s;) {
        size_t plain = strcspn(s, "%");
        pl_put(out, s, plain);
        s += plain;
        if (!*s)
            break;
        s++;
        size_t digits = *s >= '0' && *s <= '9' ? 0 : 6;
        for (; *s >= '0' && *s <= '9'; s++)
            if (digits < INT_MAX / 16)
                digits = digits * 10 + (size_t)(*s - '0');
        char c = *s, text[64];
        text[0] = 0;
        long minutes = tm->tm_gmtoff / 60;
        bool colon = c == ':' && s[1] == 'z';
        if (c == '%')
            strcpy(text, "%");
        else if (c == 's')
            snprintf(text, sizeof(text), "%.0f", stamp);
        else if (c == 'z' || colon)
            snprintf(text, sizeof(text), colon ? "%c%02ld:%02ld" : "%c%02ld%02ld",
                     minutes < 0 ? '-' : '+', labs(minutes) / 60, labs(minutes) % 60);
        else if (c == 'Z')
            pl_put(out, tm->tm_zone, strlen(tm->tm_zone));
        else if (c == '+')
            library_text(out, L" %a %b %e %H:%M:%S %Y", tm, l->plain);
        else if (c == 'f') {
            char *fraction = malloc(digits + 1);
            bool ok = fraction &&
                      cetta_petta_number_format_fraction(fraction, digits + 1, stamp, digits);
            if (ok)
                pl_put(out, fraction, digits);
            free(fraction);
            if (!ok)
                pl_exhausted();
        } else if (c == 'C') {
            int64_t year = (int64_t)tm->tm_year + 1900;
            if (year < 0 || year > 9999)
                return pl_domain(p, "%C", integer(p, year));
            snprintf(text, sizeof(text), "%02d", (int)year / 100);
        }
        else if (c && strchr("aAbBcdDeFgGhHIjklmMnpPrRStTuUVwWxXyY", c)) {
            wchar_t directive[] = {L' ', L'%', (wchar_t)c, 0};
            library_text(out, directive, tm, posix && strchr("aAbBh", c) ? l->plain : l->chosen);
        } else {
            size_t n = 1;
            text[0] = '%';
            while (c && n < 8 && (n == 1 || ((unsigned char)s[n - 1] & 0xc0) == 0x80)) {
                text[n] = s[n - 1];
                n++;
            }
            text[n] = 0;
            return pl_error(p, "existence_error", "format", atom(p, text));
        }
        pl_put(out, text, strlen(text));
        s += colon ? 2 : 1;
    }
    return true;
}
static bool format_time(Pl *p, Term *t) {
    Term *when = arg(t, 2);
    double stamp;
    struct tm tm;
    bool posix = pl_arity(t) == 4;
    if (posix && !is_atom(arg(t, 3)))
        return pl_type(p, "atom", arg(t, 3));
    if (posix && !has(arg(t, 3), "posix", 0))
        return pl_domain(p, "locale", arg(t, 3));
    Name format = pl_text_of(p, arg(t, 1), PL_TEXT_LIST, "string");
    if (!format)
        return false;
    if (pl_number(pl_tag(when))
            ? !number(p, when, "float", &stamp) || !calendar(p, when, stamp, NULL, &tm)
            : !civil(p, when, &stamp, &tm))
        return false;
    PlText text = {0};
    return pl_hand_over(p, arg(t, 0), &text, time_text(p, &text, format, stamp, &tm, posix));
}

bool pl_time_service(Pl *p, Term *t, bool *found) {
    *found = true;
    if (has(t, "get_time", 1)) {
        double instant;
        return cetta_wall_time(&instant) ? unify(p, arg(t, 0), real(p, instant))
                                         : pl_error(p, "system_error", NULL, NULL);
    }
    if (has(t, "stamp_date_time", 3))
        return stamp_date(p, arg(t, 0), arg(t, 1), arg(t, 2));
    if (has(t, "date_time_stamp", 2))
        return date_stamp(p, arg(t, 0), arg(t, 1));
    if (has(t, "format_time", 3) || has(t, "format_time", 4))
        return format_time(p, t);
    if (has(t, "setlocale", 3))
        return set_locale(p, arg(t, 0), arg(t, 1), arg(t, 2));
    if (has(t, "collation_key", 2))
        return collation_key(p, arg(t, 0), arg(t, 1));
    *found = false;
    return false;
}
