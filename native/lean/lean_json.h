#ifndef CETTA_LEAN_JSON_H
#define CETTA_LEAN_JSON_H

/* Borrowed fields of a JSON GSLT value, valid until the next record. */
#include "atom.h"
#include <string.h>

static inline const char *string(const Atom *a) {
    return a && a->kind == ATOM_GROUNDED && a->ground.gkind == GV_STRING &&
        !memchr(a->ground.sval, 0, atom_string_len(a)) ? a->ground.sval : NULL;
}

static inline bool is(const Atom *a, const char *s) {
    const char *v = string(a);
    return v && !strcmp(v, s);
}

static inline bool natural(const Atom *a, uint64_t *v) {
    if (!a || a->kind != ATOM_GROUNDED || a->ground.gkind != GV_INT || a->ground.ival < 0)
        return false;
    *v = (uint64_t)a->ground.ival;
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

#endif
