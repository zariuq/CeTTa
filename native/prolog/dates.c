/* Time stamps, civil dates, and the locale of the C library, which knows how
 * a place writes them and how it sorts its words. */
#define _GNU_SOURCE
#include "activation.h"
#include "petta_runtime.h"
#include "petta_numeric.h"
#include "utf8.h"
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
/* The language that the user wants to read, such as nl_NL, or C. */
Atom *pl_message_language(Pl *p) {
    const char *name = environment("LC_MESSAGES");
    char *language = pl_raw(&p->scratch, strlen(name) + 1);
    strcpy(language, name)[strcspn(name, ".@")] = '\0';
    return pl_symbol_atom(p, strcmp(language, "POSIX") ? language : "C");
}
static bool message_language(Pl *p, const PlCall *call) {
    return meet(p, call->args[0], pl_message_language(p));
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
static bool set_locale(Pl *p, const PlCall *call) {
    Atom *category = pl_value(p, call->args[0]), *new = pl_value(p, call->args[2]);
    if (category->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", call->args[0]);
    if (new->kind != ATOM_SYMBOL && new->kind != ATOM_VAR)
        return pl_atom_type(p, "atom", call->args[2]);
    unsigned i = 0;
    bool all = pl_has(category, "all", 0);
    while (!all && i < CATEGORIES && !pl_has(category, categories[i].name, 0))
        i++;
    if (i == CATEGORIES)
        return pl_atom_domain(p, "category", call->args[0]);
    struct PlHostLocale *l = host_locale(p);
    if (!meet(p, call->args[1], pl_symbol_atom(p, all ? all_names(p, l) : l->names[i])))
        return false;
    if (new->kind == ATOM_VAR)
        return true;
    Name name = pl_symbol_spelling(p, atom_symbol_current_id(new));
    return (all ? choose_all(p, l, name) : choose(p, l, i, name)) ||
           pl_atom_existence(p, "locale", new);
}

/* A text whose characters are in the order in which the locale sorts the
 * original. The C library's weights can be larger than any character. */
static bool collation_key(Pl *p, const PlCall *call) {
    CettaText text;
    if (!pl_argument_text(p, call->args[0], 0, "string", &text))
        return false;
    wchar_t *from = pl_raw(&p->scratch, (text.len + 1) * sizeof(*from)), *end = from;
    uint32_t c, width;
    for (size_t at = 0; at < text.len; at += width) {
        if (!cetta_utf8_decode_one((const uint8_t *)text.bytes, text.len, at, &c, &width))
            return pl_error(p, "representation_error", "character", NULL);
        *end++ = (wchar_t)c;
    }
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
    Atom *key = pl_text_atom(p, true, out.bytes, out.len);
    pl_drop(out.bytes);
    return meet(p, call->args[1], key);
}

/* The fields of a time stamp, WEST seconds west of UTC or in the time zone
 * of this place. */
static bool calendar(Pl *p, Atom *stamp, double instant, const int64_t *west, struct tm *tm) {
    double seconds = floor(instant) - (west ? (double)*west : 0);
    if (!(seconds >= -0x1p62 && seconds < 0x1p62))
        return pl_atom_domain(p, "time_stamp", stamp);
    time_t t = (time_t)seconds;
    if (!(west ? gmtime_r(&t, tm) : localtime_r(&t, tm)))
        return pl_atom_domain(p, "time_stamp", stamp);
    if (west) {
        tm->tm_gmtoff = -(long)*west;
        tm->tm_zone = "-";
    }
    return true;
}
static bool stamp_date(Pl *p, const PlCall *call) {
    Atom *stamp = call->args[0], *zone = pl_value(p, call->args[2]);
    double instant;
    int64_t west = 0;
    struct tm tm;
    bool local = pl_has(zone, "local", 0), utc = pl_has(zone, "UTC", 0);
    if (!pl_float_argument(p, stamp, "float", &instant))
        return false;
    if (pl_is_int64(zone)) {
        west = zone->ground.ival;
        if (west < INT32_MIN || west > INT32_MAX)
            return pl_atom_domain(p, "timezone", zone);
    } else if (!local && !utc)
        return zone->kind == ATOM_SYMBOL ? pl_atom_domain(p, "timezone", zone)
               : pl_is_bigint(zone)      ? pl_unrepresentable(p, "long", zone)
                                         : pl_atom_type(p, "integer", zone);
    if (!calendar(p, stamp, instant, local ? NULL : &west, &tm))
        return false;
    Atom *fields[] = {pl_integer_atom(p, (int64_t)tm.tm_year + 1900),
                      pl_integer_atom(p, (int64_t)tm.tm_mon + 1),
                      pl_integer_atom(p, tm.tm_mday),
                      pl_integer_atom(p, tm.tm_hour),
                      pl_integer_atom(p, tm.tm_min),
                      pl_float_atom(p, tm.tm_sec + (instant - floor(instant))),
                      pl_integer_atom(p, -tm.tm_gmtoff),
                      pl_symbol_atom(p, utc ? "UTC" : tm.tm_zone),
                      pl_symbol_atom(p, !local ? "-" : tm.tm_isdst > 0 ? "true" : "false")};
    return meet(p, call->args[1], pl_term_of(p, "date", fields, 9));
}

/* The time that a date names. Its fields need not be within their ranges: the
 * 31st of February is a day in March. A date/9 can leave out fields from the
 * right, which then get their least values, and what it does not know about
 * its time zone, which then is the one of this place. TM has the fields of a
 * date/9 as they were given, and the day of the week and of the year that
 * they mean. */
static bool civil(Pl *p, Atom *date, double *stamp, struct tm *tm) {
    Atom *d = pl_value(p, date);
    bool full = pl_has(d, "date", 9), left_out = false;
    if (!full && !pl_has(d, "date", 3))
        return pl_atom_type(p, "time", date);
    int field[5] = {0, 1, 1, 0, 0};
    double seconds = 0;
    for (unsigned i = 0; i < (full ? 6u : 3u); i++) {
        Atom *f = pl_part(p, d, i);
        int64_t n;
        if (f->kind == ATOM_VAR && full && i) {
            left_out = true;
            if (!meet(p, f, i < 5 ? pl_integer_atom(p, field[i]) : pl_float_atom(p, 0)))
                return false;
        } else if (f->kind == ATOM_VAR || left_out)
            return pl_instantiation(p);
        else if (i == 5) {
            if (!pl_float_argument(p, f, "float", &seconds))
                return false;
        } else if (!pl_int_argument(p, f, &n))
            return false;
        else if (n < INT_MIN + 1900)
            return pl_unrepresentable(p, "int", f);
        else
            field[i] = (int)n;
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
        return pl_atom_domain(p, "date", date);
    tm->tm_wday = day.tm_wday;
    tm->tm_yday = day.tm_yday;
    if (!full) {
        tm->tm_year = day.tm_year;
        tm->tm_mon = day.tm_mon;
        tm->tm_mday = day.tm_mday;
    }

    Atom *west = full ? pl_part(p, d, 6) : NULL, *zone = full ? pl_part(p, d, 7) : NULL,
         *saving = full ? pl_part(p, d, 8) : NULL;
    int given = !full                         ? -1
                : pl_has(saving, "true", 0)   ? 1
                : pl_has(saving, "false", 0)  ? 0
                : saving->kind == ATOM_VAR    ? -1
                : pl_has(saving, "-", 0)      ? -1
                                              : -2;
    bool named = full && zone->kind != ATOM_VAR;
    bool placed = full && west->kind != ATOM_VAR;
    if (placed && !pl_is_int64(west))
        return pl_atom_type(p, "integer", west);
    if (named && zone->kind != ATOM_SYMBOL)
        return pl_atom_type(p, "atom", zone);
    if (given == -2)
        return pl_atom_type(p, "bool", saving);
    named = named && !pl_has(zone, "-", 0);
    if (placed) {
        *stamp = wall + (seconds - whole) + (double)west->ground.ival;
        tm->tm_gmtoff = -(long)west->ground.ival;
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
            if (full &&
                (!meet(p, west, pl_integer_atom(p, -tm->tm_gmtoff)) ||
                 (zone->kind == ATOM_VAR && !meet(p, zone, pl_symbol_atom(p, tm->tm_zone))) ||
                 (saving->kind == ATOM_VAR &&
                  !meet(p, saving, pl_symbol_atom(p, tm->tm_isdst ? "true" : "false")))))
                return false;
        }
    }
    if (named)
        tm->tm_zone = pl_symbol_spelling(p, atom_symbol_current_id(zone));
    return true;
}
static bool date_stamp(Pl *p, const PlCall *call) {
    double instant;
    struct tm tm;
    return civil(p, call->args[0], &instant, &tm) &&
           meet(p, call->args[1], pl_float_atom(p, instant));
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
static bool time_text(Pl *p, PlText *out, CettaText format, double stamp, const struct tm *tm,
                      bool posix) {
    struct PlHostLocale *l = host_locale(p);
    const char *s = format.bytes, *end = s + format.len, *next;
    while (s < end) {
        next = memchr(s, '%', (size_t)(end - s));
        pl_put(out, s, (size_t)((next ? next : end) - s));
        if (!next)
            break;
        s = next + 1;
        size_t digits = s < end && *s >= '0' && *s <= '9' ? 0 : 6;
        for (; s < end && *s >= '0' && *s <= '9'; s++)
            if (digits < INT_MAX / 16)
                digits = digits * 10 + (size_t)(*s - '0');
        char c = s < end ? *s : 0, text[64];
        text[0] = 0;
        long minutes = tm->tm_gmtoff / 60;
        bool colon = c == ':' && end - s > 1 && s[1] == 'z';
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
        else if (c == 'r')
            library_text(out, L" %I:%M:%S %p", tm, l->chosen);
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
                return pl_atom_domain(p, "%C", pl_integer_atom(p, year));
            snprintf(text, sizeof(text), "%02d", (int)year / 100);
        } else if (c && strchr("aAbBcdDeFgGhHIjklmMnpPRStTuUVwWxXyY", c)) {
            wchar_t directive[] = {L' ', L'%', (wchar_t)c, 0};
            library_text(out, directive, tm, posix && strchr("aAbBh", c) ? l->plain : l->chosen);
        } else {
            size_t n = 1;
            text[0] = '%';
            while (s < end && n < 8 && (n == 1 || ((unsigned char)*s & 0xc0) == 0x80))
                text[n++] = *s++;
            return pl_error(p, "existence_error", "format",
                            pl_fault_culprit(p, pl_text_atom(p, false, text, n)));
        }
        pl_put(out, text, strlen(text));
        s += colon ? 2 : 1;
    }
    return true;
}
static bool format_time(Pl *p, const PlCall *call) {
    Atom *when = call->args[2];
    double stamp;
    struct tm tm;
    bool posix = call->signature->arity == 4;
    if (posix) {
        Atom *names = pl_value(p, call->args[3]);
        if (names->kind != ATOM_SYMBOL)
            return pl_atom_type(p, "atom", names);
        if (!pl_has(names, "posix", 0))
            return pl_atom_domain(p, "locale", names);
    }
    CettaText format;
    if (!pl_argument_text(p, call->args[1], PL_TEXT_LIST, "string", &format))
        return false;
    if (pl_is_number(pl_value(p, when))
            ? !pl_float_argument(p, when, "float", &stamp) || !calendar(p, when, stamp, NULL, &tm)
            : !civil(p, when, &stamp, &tm))
        return false;
    PlText text = {0};
    bool ok = time_text(p, &text, format, stamp, &tm, posix);
    return pl_hand_over(p, call->args[0], &text, ok);
}
static bool wall_time(Pl *p, const PlCall *call) {
    double now;
    return cetta_wall_time(&now) ? meet(p, call->args[0], pl_float_atom(p, now))
                                 : pl_error(p, "system_error", NULL, NULL);
}

const PlSignature pl_time_operations[] = {
    {"get_time", 1, PL_COMMAND, .holds = wall_time},
    {"stamp_date_time", 3, PL_COMMAND, .holds = stamp_date},
    {"date_time_stamp", 2, PL_COMMAND, .holds = date_stamp},
    {"format_time", 3, PL_COMMAND, .holds = format_time},
    {"format_time", 4, PL_COMMAND, .holds = format_time},
    {"setlocale", 3, PL_COMMAND, .holds = set_locale},
    {"$message_language", 1, PL_COMMAND, .holds = message_language},
    {"collation_key", 2, PL_COMMAND, .holds = collation_key},
    {0}};
