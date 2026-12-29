#ifndef CETTA_LEAN_JSON_H
#define CETTA_LEAN_JSON_H

/* Borrowed fields of a JSON GSLT value, valid until the next record. */
#include "atom.h"
#include "lean_kernel.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static inline const char *string(const Atom *a) {
    return a && a->kind == ATOM_GROUNDED && a->ground.gkind == GV_STRING &&
        !memchr(a->ground.sval, 0, atom_string_len(a)) ? a->ground.sval : NULL;
}

static inline bool is(const Atom *a, const char *s) {
    const char *v = string(a);
    return v && !strcmp(v, s);
}

/* Each decoded JSON string contains two lowercase hex digits per byte. */
static inline bool lean_json_byte(const char *s, uint8_t *value) {
    static const char digits[] = "0123456789abcdef";
    const char *high = memchr(digits, s[0], 16), *low = memchr(digits, s[1], 16);
    if (!high || !low) return false;
    *value = (uint8_t)((high-digits) << 4 | (low-digits));
    return true;
}

static inline bool natural(const Atom *a, uint64_t *v) {
    if (!a || a->kind != ATOM_GROUNDED || a->ground.gkind != GV_INT || a->ground.ival < 0)
        return false;
    *v = (uint64_t)a->ground.ival;
    return true;
}

/* The decimal digits of a natural number, in SMALL if it is below 2^63. */
static inline const char *natural_digits(const Atom *a, char small[24]) {
    uint64_t n;
    if (natural(a, &n)) {
        snprintf(small, 24, "%" PRIu64, n);
        return small;
    }
    if (!a || a->kind != ATOM_GROUNDED || a->ground.gkind != GV_BIGINT) return NULL;
    const char *digits = atom_bigint_cstr(a);
    return *digits != '-' ? digits : NULL;
}

/* The height of a definition. Lean takes any natural number modulo 2^32. */
static inline bool height(const Atom *a, uint64_t *v) {
    uint32_t low = 0;
    if (natural(a, v)) low = (uint32_t)*v;
    else {
        const char *digits = a && a->kind == ATOM_GROUNDED && a->ground.gkind == GV_BIGINT ?
            atom_bigint_cstr(a) : NULL;
        if (!digits || *digits == '-') return false;
        while (*digits) low = 10u*low + (uint32_t)(*digits++ - '0');
    }
    *v = low;
    return true;
}

static inline bool boolean(const Atom *a, bool *v) {
    if (!a || a->kind != ATOM_GROUNDED || a->ground.gkind != GV_BOOL) return false;
    *v = a->ground.bval;
    return true;
}

static inline Atom *body(Atom *a, const char *tag) {
    return a && a->kind == ATOM_EXPR && a->expr.len == 2 &&
        a->expr.elems[0]->kind == ATOM_SYMBOL && !strcmp(atom_name_cstr(a->expr.elems[0]), tag) &&
        a->expr.elems[1]->kind == ATOM_EXPR ? a->expr.elems[1] : NULL;
}
static inline Atom *array(Atom *a) { return body(a, "JsonArray"); }

static inline Atom *field(Atom *a, const char *key) {
    Atom *fields = body(a, "JsonObject");
    if (fields) for (size_t i = 0; i < fields->expr.len; ++i) {
        Atom **kv = fields->expr.elems[i]->expr.elems;
        if (is(kv[1], key)) return kv[2];
    }
    return NULL;
}

static inline bool lean_json_has_all(Atom *a, const char *required) {
    Atom *obj = body(a, "JsonObject");
    if (!obj) return false;
    const char *at = required;
    while (*at) {
        const char *sp = strchr(at, ' ');
        size_t len = sp ? (size_t)(sp - at) : strlen(at);
        bool found = false;
        for (size_t i = 0; i < obj->expr.len; ++i) {
            const char *s = string(obj->expr.elems[i]->expr.elems[1]);
            if (s && strlen(s) == len && !memcmp(s, at, len)) {
                found = true;
                break;
            }
        }
        if (!found) return false;
        if (!sp) break;
        at = sp + 1;
    }
    return true;
}

static inline int lean_json_fields(Atom *a, const char *names) {
    Atom *obj = body(a, "JsonObject");
    if (!obj) return -1;
    for (size_t i = 0; i < obj->expr.len; ++i) {
        Atom *key = obj->expr.elems[i]->expr.elems[1];
        const char *s = string(key);
        if (!s || !*s || strchr(s, ' ')) return -1;
        size_t len = strlen(s);
        const char *at = names;
        while (*at && (strncmp(at, s, len) || (at[len] && at[len] != ' '))) {
            at = strchr(at, ' ');
            if (!at) return 0;
            ++at;
        }
        for (size_t j = 0; j < i; ++j)
            if (is(obj->expr.elems[j]->expr.elems[1], s)) return -1;
    }
    return 1;
}

/* A table record is a closed tagged union in each supported edition.
 * An unknown tag cannot stand for a missing constructor. Extra fields of
 * a complete declaration or payload are handled separately. */
static inline bool lean_json_entry(Atom *a) {
    if (field(a, "in")) return lean_json_fields(a, "in str num") > 0;
    if (field(a, "il")) return lean_json_fields(a, "il param succ max imax") > 0;
    return field(a, "ie") &&
        lean_json_fields(a, "ie bvar sort const app lam forallE letE natVal strVal proj byteArrayVal mdata") > 0;
}

/* Strict SemVer 2.0.0 syntax check: M.m.p[-pre][+build] without leading
 * zeroes on numeric core or prerelease identifiers. Distinguishes malformed
 * version strings from syntactically valid unsupported editions. */
static inline bool lean_semver_num(const char **pp) {
    const char *p = *pp;
    if (*p < '0' || *p > '9') return false;
    if (*p == '0') {
        ++p;
        if (*p >= '0' && *p <= '9') return false;
    } else {
        while (*p >= '0' && *p <= '9') ++p;
    }
    *pp = p;
    return true;
}

static inline bool lean_semver_ident(const char **pp, bool allow_leading_zero) {
    const char *p = *pp, *start = p;
    bool all_digits = true;
    while ((*p >= '0' && *p <= '9') || (*p >= 'A' && *p <= 'Z') ||
           (*p >= 'a' && *p <= 'z') || *p == '-') {
        if (*p < '0' || *p > '9') all_digits = false;
        ++p;
    }
    if (p == start) return false;
    if (!allow_leading_zero && all_digits && (p - start) > 1 && *start == '0') return false;
    *pp = p;
    return true;
}

static inline bool lean_valid_semver(const char *s) {
    if (!s) return false;
    const char *p = s;
    if (!lean_semver_num(&p) || *p++ != '.' ||
        !lean_semver_num(&p) || *p++ != '.' ||
        !lean_semver_num(&p)) return false;
    if (*p == '-') {
        ++p;
        for (;;) {
            if (!lean_semver_ident(&p, false)) return false;
            if (*p != '.') break;
            ++p;
        }
    }
    if (*p == '+') {
        ++p;
        for (;;) {
            if (!lean_semver_ident(&p, true)) return false;
            if (*p != '.') break;
            ++p;
        }
    }
    return *p == '\0';
}

/* Leave auxiliary metadata opaque. Two compiler labels may not select
 * different interpretations of the same stream. A missing label uses
 * the original rules of its format. So the format and the first label
 * determine the version. Structural/syntactic malformation sets *malformed
 * so malformed headers are refused rather than declined as unknown editions. */
static inline const LeanVersion *header_version_checked(Atom *meta, const char **label,
                                                        bool *malformed) {
    if (malformed) *malformed = false;
    Atom *fields = body(meta, "JsonObject");
    Atom *fmt = fields ? field(meta, "format") : NULL;
    if (!fields || !body(fmt, "JsonObject")) {
        if (malformed) *malformed = true;
        return NULL;
    }
    const char *format = string(field(fmt, "version"));
    if (!format || !lean_valid_semver(format)) {
        if (malformed) *malformed = true;
        return NULL;
    }
    const LeanVersion *selected = NULL;
    for (size_t j = 0; j < fields->expr.len; ++j) {
        Atom **entry = fields->expr.elems[j]->expr.elems;
        if (!is(entry[1], "lean")) continue;
        Atom *build = body(entry[2], "JsonObject");
        if (!build) continue;
        for (size_t i = 0; i < build->expr.len; ++i) {
            Atom **kv = build->expr.elems[i]->expr.elems;
            if (!is(kv[1], "version")) continue;
            const char *release = string(kv[2]);
            if (!release && kv[2]->kind == ATOM_GROUNDED && kv[2]->ground.gkind == GV_STRING)
                return NULL;
            const LeanVersion *current = lean_export_version(format, release);
            if (!current || (selected && current != selected)) return NULL;
            if (!selected && label) *label = release;
            selected = current;
        }
    }
    return selected ? selected : lean_version(format);
}

static inline const LeanVersion *header_version(Atom *meta, const char **label) {
    return header_version_checked(meta, label, NULL);
}

#endif
