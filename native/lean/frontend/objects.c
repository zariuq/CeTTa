/* Declarations as they stand in the memory of a Lean program: a third form of an export beside lines and the
 * compact one. The caller holds what it hands over for as long as the reading takes, and nothing of it changes. */
#include "native/lean/frontend/objects.h"

#include <inttypes.h>
#include <lean/version.h>
#if LEAN_VERSION_MINOR < 38 /* later releases have large numbers of their own */
#include <gmp.h>
#include <lean/config.h>
#ifndef LEAN_USE_GMP
#define LEAN_USE_GMP
#endif
#include <lean/lean_gmp.h>
#endif
#include <lean/lean.h>
#undef LeanRef /* there the tag of a memory cell, here what an entry is worth */
#include <stdlib.h>
#include <string.h>

/* What the constructors of Lean's types are, in their order. */
enum { NAME_NONE, NAME_STRING, NAME_NUMBER };
enum { LEVEL_ZERO, LEVEL_SUCC, LEVEL_MAX, LEVEL_IMAX, LEVEL_PARAM };
enum { EXPR_BVAR, EXPR_FVAR, EXPR_MVAR, EXPR_SORT, EXPR_CONST, EXPR_APP, EXPR_LAM, EXPR_PI, EXPR_LET, EXPR_LIT, EXPR_MDATA, EXPR_PROJ };

/* An object that was read, and what it became. Lean shares parts, and so each one is read once in a block. */
typedef struct { const lean_object *key; LeanRef value; uint32_t block; } Seen;

typedef struct {
    LeanSource source;
    lean_object *blocks;
    Seen *seen;
    size_t room, used;           /* a power of two */
    uint32_t block;
    lean_object **waiting;       /* terms whose parts come first */
    size_t waiting_room;
    LeanRef *levels;             /* of the constant that is read */
    size_t level_room;
} Objects;

static bool wrong(Objects *o) { return lean_malformed(o->source.kernel); }
static bool no_memory(Objects *o) { return lean_fail(o->source.kernel, LEAN_RESOURCE, "export record"); }

static inline lean_object *member(const lean_object *x, unsigned i) { return lean_ctor_get((lean_object *)x, i); }

static size_t slot(const Objects *o, const lean_object *key) {
    uint64_t h = (uint64_t)(uintptr_t)key * UINT64_C(0x9E3779B97F4A7C15);
    size_t i = (size_t)(h >> 32) & (o->room - 1);
    while (o->seen[i].block == o->block && o->seen[i].key != key) i = (i + 1) & (o->room - 1);
    return i;
}
static LeanRef known(const Objects *o, const lean_object *key) {
    if (!o->room) return 0;
    const Seen *s = &o->seen[slot(o, key)];
    return s->block == o->block ? s->value : 0;
}
static LeanRef keep(Objects *o, const lean_object *key, LeanRef value) {
    if (!value) return 0;
    if (2 * (o->used + 1) > o->room) {
        Seen *before = o->seen;
        const size_t room = o->room;
        o->room = room ? 2 * room : 4096;
        if (!(o->seen = calloc(o->room, sizeof *o->seen))) {
            o->seen = before;
            o->room = room;
            no_memory(o);
            return 0;
        }
        for (size_t i = 0; i < room; ++i) if (before[i].block == o->block) o->seen[slot(o, before[i].key)] = before[i];
        free(before);
    }
    o->seen[slot(o, key)] = (Seen){key, value, o->block};
    ++o->used;
    return value;
}

static LeanRef enter(Objects *o, const LeanEntry *e) { return o->source.receiver.entry(o->source.receiver.to, e); }

static LeanEntry with_text(LeanEntry e, lean_object *text) {
    e.text = lean_string_cstr(text);
    e.length = lean_string_size(text) - 1;
    return e;
}

/* A natural number as its digits. A large one is an object. */
static LeanRef enter_number(Objects *o, LeanEntry e, lean_object *n) {
    char few[24], *digits = few;
    if (lean_is_scalar(n)) snprintf(few, sizeof few, "%zu", lean_unbox(n));
    else {
#if LEAN_VERSION_MINOR >= 38
        lean_object *text = lean_nat_big_to_decimal(n);
        e = with_text(e, text);
        LeanRef x = enter(o, &e);
        lean_dec_ref(text);
        return x;
#else
        mpz_t value;
        mpz_init(value);
        lean_extract_mpz_value(n, value);
        digits = malloc(mpz_sizeinbase(value, 10) + 2);
        if (digits) mpz_get_str(digits, 10, value);
        mpz_clear(value);
        if (!digits) { no_memory(o); return 0; }
#endif
    }
    e.text = digits;
    e.length = strlen(digits);
    LeanRef x = enter(o, &e);
    if (digits != few) free(digits);
    return x;
}

static bool small_number(Objects *o, lean_object *n, uint32_t *out) {
    if (!lean_is_scalar(n) || lean_unbox(n) > UINT32_MAX) return wrong(o);
    *out = (uint32_t)lean_unbox(n);
    return true;
}

static LeanRef name(Objects *o, lean_object *x) {
    if (lean_is_scalar(x)) return o->source.receiver.anonymous;
    LeanRef value = known(o, x);
    if (value) return value;
    LeanRef prefix = name(o, member(x, 0));
    if (!prefix) return 0;
    const bool number = lean_obj_tag(x) == NAME_NUMBER;
    LeanEntry e = {.tag = number ? L_NUMBER : L_NAME, .left = prefix};
    if (number) value = enter_number(o, e, member(x, 1));
    else {
        e = with_text(e, member(x, 1));
        value = enter(o, &e);
    }
    return keep(o, x, value);
}

static LeanRef level(Objects *o, lean_object *x) {
    const unsigned kind = lean_obj_tag(x);
    if (kind == LEVEL_ZERO) return o->source.receiver.zero;
    LeanRef value = known(o, x);
    if (value) return value;
    LeanEntry e = {0};
    switch (kind) {
    case LEVEL_SUCC:
        e = (LeanEntry){.tag = L_SUCC, .left = level(o, member(x, 0))};
        break;
    case LEVEL_MAX: case LEVEL_IMAX:
        e = (LeanEntry){.tag = kind == LEVEL_MAX ? L_MAX : L_IMAX, .left = level(o, member(x, 0)), .right = level(o, member(x, 1))};
        if (!e.right) return 0;
        break;
    case LEVEL_PARAM:
        e = (LeanEntry){.tag = L_PARAM, .name = name(o, member(x, 0))};
        return e.name ? keep(o, x, enter(o, &e)) : 0;
    default:
        wrong(o);
        return 0;
    }
    return e.left ? keep(o, x, enter(o, &e)) : 0;
}

static LeanRef constant_entry(Objects *o, lean_object *x) {
    LeanEntry e = {.tag = L_CONST, .name = name(o, member(x, 0))};
    if (!e.name) return 0;
    for (lean_object *l = member(x, 1); !lean_is_scalar(l); l = member(l, 1)) {
        if (e.count == o->level_room) {
            size_t room = o->level_room ? 2 * o->level_room : 16;
            LeanRef *grown = realloc(o->levels, room * sizeof *grown);
            if (!grown) { no_memory(o); return 0; }
            o->levels = grown;
            o->level_room = room;
        }
        if (!(o->levels[e.count++] = level(o, member(l, 0)))) return 0;
    }
    e.levels = o->levels;
    return enter(o, &e);
}

/* The parts of a term that are terms. */
static unsigned parts_of(const lean_object *x, lean_object **parts) {
    switch (lean_obj_tag((lean_object *)x)) {
    case EXPR_APP: parts[0] = member(x, 0); parts[1] = member(x, 1); return 2;
    case EXPR_LAM: case EXPR_PI: parts[0] = member(x, 1); parts[1] = member(x, 2); return 2;
    case EXPR_LET: parts[0] = member(x, 1); parts[1] = member(x, 2); parts[2] = member(x, 3); return 3;
    case EXPR_MDATA: parts[0] = member(x, 1); return 1;
    case EXPR_PROJ: parts[0] = member(x, 2); return 1;
    default: return 0;
    }
}

/* All parts have been read. */
static LeanRef term_entry(Objects *o, lean_object *x, const LeanRef *parts) {
    LeanEntry e = {0};
    switch (lean_obj_tag(x)) {
    case EXPR_BVAR:
        e.tag = L_VAR;
        return small_number(o, member(x, 0), &e.index) ? enter(o, &e) : 0;
    case EXPR_SORT:
        e = (LeanEntry){.tag = L_SORT, .left = level(o, member(x, 0))};
        return e.left ? enter(o, &e) : 0;
    case EXPR_CONST: return constant_entry(o, x);
    case EXPR_APP: e = (LeanEntry){.tag = L_APP, .left = parts[0], .right = parts[1]}; break;
    case EXPR_LAM: e = (LeanEntry){.tag = L_LAM, .left = parts[0], .right = parts[1]}; break;
    case EXPR_PI: e = (LeanEntry){.tag = L_PI, .left = parts[0], .right = parts[1]}; break;
    case EXPR_LET: e = (LeanEntry){.tag = L_LET, .left = parts[0], .value = parts[1], .right = parts[2]}; break;
    case EXPR_LIT: {
        lean_object *literal = member(x, 0);
        if (lean_obj_tag(literal) == 0) return enter_number(o, (LeanEntry){.tag = L_NAT}, member(literal, 0));
        e = with_text((LeanEntry){.tag = L_STRING}, member(literal, 0));
        break;
    }
    case EXPR_MDATA: return parts[0];
    case EXPR_PROJ:
        e = (LeanEntry){.tag = L_PROJ, .name = name(o, member(x, 0)), .left = parts[0]};
        return e.name && small_number(o, member(x, 1), &e.index) ? enter(o, &e) : 0;
    default: wrong(o); return 0; /* an open term */
    }
    return enter(o, &e);
}

/* Terms nest far deeper than a stack reaches. */
static LeanRef term(Objects *o, lean_object *whole) {
    LeanRef value = known(o, whole);
    size_t n = 0;
    if (value) return value;
    for (lean_object *x = whole;;) {
        lean_object *parts[3];
        LeanRef values[3];
        const unsigned count = parts_of(x, parts);
        unsigned missing = 0;
        if (n + 4 > o->waiting_room) {
            size_t room = o->waiting_room ? 2 * o->waiting_room : 1024;
            lean_object **grown = realloc(o->waiting, room * sizeof *grown);
            if (!grown) { no_memory(o); return 0; }
            o->waiting = grown;
            o->waiting_room = room;
        }
        o->waiting[n] = x;
        for (unsigned i = count; i-- > 0;)
            if (!(values[i] = known(o, parts[i]))) o->waiting[n + ++missing] = parts[i];
        if (missing) {
            n += missing;
            x = o->waiting[n];
            continue;
        }
        if (!(value = keep(o, x, term_entry(o, x, values)))) return 0;
        do {
            if (!n) return value;
            x = o->waiting[--n];
        } while (known(o, x));
    }
}

/* What the glue needs to know before it hands terms over: the constants in a list of terms, and if there are literals.
 * The structure `Mentioned` of CettaKernel.lean. Only one thread asks at a time. */
static struct { const lean_object **seen; uint32_t *stamps, stamp; size_t room, used; lean_object **waiting; size_t waiting_room; } walk;

/* Is this the first time? Names count by what they say, terms by where they stand. */
static bool first_time(const lean_object *x, uint64_t hash, bool is_name) {
    if (2 * (walk.used + 1) > walk.room) {
        const size_t room = walk.room ? 2 * walk.room : 4096;
        const lean_object **seen = calloc(room, sizeof *seen);
        uint32_t *stamps = calloc(room, sizeof *stamps);
        if (!seen || !stamps) lean_internal_panic_out_of_memory();
        for (size_t i = 0; i < walk.room; ++i) {
            if (walk.stamps[i] != walk.stamp) continue;
            const lean_object *y = walk.seen[i];
            const uint64_t h = (uintptr_t)y & 1 ? lean_name_hash_ptr((lean_object *)((uintptr_t)y - 1)) : (uint64_t)(uintptr_t)y * UINT64_C(0x9E3779B97F4A7C15) >> 20;
            size_t j = (size_t)h & (room - 1);
            while (stamps[j]) j = (j + 1) & (room - 1);
            seen[j] = y;
            stamps[j] = walk.stamp;
        }
        free(walk.seen);
        free(walk.stamps);
        walk.seen = seen;
        walk.stamps = stamps;
        walk.room = room;
    }
    size_t i = (size_t)hash & (walk.room - 1);
    for (; walk.stamps[i] == walk.stamp; i = (i + 1) & (walk.room - 1)) {
        const uintptr_t y = (uintptr_t)walk.seen[i];
        if (is_name ? (y & 1) && lean_name_eq((lean_object *)x, (lean_object *)(y - 1)) : y == (uintptr_t)x) return false;
    }
    walk.seen[i] = (const lean_object *)((uintptr_t)x + is_name);
    walk.stamps[i] = walk.stamp;
    ++walk.used;
    return true;
}
static void wait_for(lean_object *x, size_t *n) {
    if (*n == walk.waiting_room) {
        walk.waiting_room = walk.waiting_room ? 2 * walk.waiting_room : 1024;
        if (!(walk.waiting = realloc(walk.waiting, walk.waiting_room * sizeof *walk.waiting))) lean_internal_panic_out_of_memory();
    }
    walk.waiting[(*n)++] = x;
}
static void mention(lean_object **names, lean_object *name) {
    if (lean_is_scalar(name) || !first_time(name, lean_name_hash_ptr(name), true)) return;
    lean_inc(name);
    *names = lean_array_push(*names, name);
}

LEAN_EXPORT lean_obj_res cetta_mentioned(b_lean_obj_arg terms) {
    lean_object *names = lean_mk_empty_array();
    bool number = false, string = false;
    size_t n = 0;
    walk.used = 0;
    if (!++walk.stamp) {
        if (walk.room) memset(walk.stamps, 0, walk.room * sizeof *walk.stamps);
        walk.stamp = 1;
    }
    for (; !lean_is_scalar(terms); terms = member(terms, 1)) wait_for(member(terms, 0), &n);
    while (n) {
        lean_object *x = walk.waiting[--n], *parts[3];
        switch (lean_obj_tag(x)) {
        case EXPR_CONST: mention(&names, member(x, 0)); continue;
        case EXPR_LIT:
            if (lean_obj_tag(member(x, 0)) == 0) number = true;
            else string = true;
            continue;
        case EXPR_BVAR: case EXPR_SORT: continue;
        case EXPR_PROJ: mention(&names, member(x, 0)); break;
        default: break;
        }
        if (!first_time(x, (uint64_t)(uintptr_t)x * UINT64_C(0x9E3779B97F4A7C15) >> 20, false)) continue;
        for (unsigned i = parts_of(x, parts); i-- > 0;) wait_for(parts[i], &n);
    }
    lean_object *found = lean_alloc_ctor(0, 1, 2);
    lean_ctor_set(found, 0, names);
    lean_ctor_set_uint8(found, sizeof(void *), number);
    lean_ctor_set_uint8(found, sizeof(void *) + 1, string);
    return found;
}

static bool add_names(Objects *o, lean_object *list, LeanSpan *out) {
    *out = (LeanSpan){(uint32_t)o->source.used, 0};
    for (; !lean_is_scalar(list); list = member(list, 1), ++out->count) {
        LeanRef x = name(o, member(list, 0));
        if (!x || !lean_add_ref(&o->source, x)) return false;
    }
    return true;
}

static bool add_rules(Objects *o, lean_object *list, LeanSpan *out) {
    LeanSource *s = &o->source;
    *out = (LeanSpan){(uint32_t)s->used, 0};
    for (; !lean_is_scalar(list); list = member(list, 1), ++out->count) {
        lean_object *rule = member(list, 0);
        LeanRef constructor = name(o, member(rule, 0)), value = 0;
        uint32_t fields = 0;
        if (!constructor || !small_number(o, member(rule, 1), &fields) || !(value = term(o, member(rule, 2))) ||
            !lean_add_ref(s, constructor) || !lean_add_ref(s, fields) || !lean_add_ref(s, value)) return false;
    }
    return true;
}

/* A declaration is a structure `Declared` of CettaKernel.lean. All of its fields are objects. */
static bool declaration(Objects *o, lean_object *x) {
    enum { KIND, NAME, PARAMS, TYPE, VALUE, MEMBERS, CONSTRUCTORS, RULES, NUMBERS, RECORDED };
    LeanSource *s = &o->source;
    const size_t kind = lean_unbox(member(x, KIND));
    lean_object *numbers = member(x, NUMBERS), *value = member(x, VALUE);
    uint32_t n[6] = {0};
    const size_t count = lean_array_size(numbers);
    if (kind > LD_QUOT || count > 6) return wrong(o);
    for (size_t i = 0; i < count; ++i) if (!small_number(o, lean_array_get_core(numbers, i), &n[i])) return false;
    LeanDeclForm *d = lean_add_form(s, (LeanDeclKind)kind);
    if (!d) return false;
    d->mentioned = true;
    d->on_record = lean_unbox(member(x, RECORDED)) != 0;
    if (!(d->name = name(o, member(x, NAME)))) return false;
    lean_attempt(s, d->name);
    if (!add_names(o, member(x, PARAMS), &d->params) || !(d->type = term(o, member(x, TYPE)))) return false;
    if (!lean_is_scalar(value) && !(d->value = term(o, member(value, 0)))) return false;
    if (kind <= LD_OPAQUE && !d->value && (!d->on_record || kind == LD_DEF)) return wrong(o);
    if (!add_names(o, member(x, MEMBERS), &d->members)) return false;
    switch (kind) {
    case LD_DEF: /* no hint, an abbreviation, or a definition of this height */
        d->regular = n[0] == 2;
        d->height = n[0] == 1 ? LEAN_ABBREVIATION : n[1];
        return true;
    case LD_FAMILY: /* the last number since 4.38: what its values may be used for */
        d->num_params = n[0], d->indices = n[1], d->nested = n[2], d->recursive = n[3], d->reflexive = n[4];
        d->declares = count == 6, d->features = n[5];
        return add_names(o, member(x, CONSTRUCTORS), &d->ctors);
    case LD_CTOR: { /* the only member is the family */
        if (d->members.count != 1) return wrong(o);
        d->family = s->refs[d->members.at];
        d->members = (LeanSpan){0};
        d->num_params = n[0], d->ordinal = n[1], d->fields = n[2];
        return true;
    }
    case LD_REC:
        d->num_params = n[0], d->indices = n[1], d->motives = n[2], d->minors = n[3], d->singleton = n[4];
        return add_rules(o, member(x, RULES), &d->rules);
    case LD_QUOT: d->ordinal = n[0]; return true;
    default: return true;
    }
}

/* What was read of one block is forgotten before the next: the kernel may give the place of a term away. */
static void next_block(Objects *o) {
    o->used = 0;
    if (++o->block) return;
    if (o->room) memset(o->seen, 0, o->room * sizeof *o->seen);
    o->block = 1;
}

static bool read_objects(LeanSource *s) {
    Objects *o = (Objects *)s;
    const char *format = LEAN_VERSION_MINOR >= 38 ? "3.2.0" : "3.1.0";
    const LeanVersion *version = lean_export_version(format, LEAN_VERSION_STRING);
    if (!version) return lean_fail(s->kernel, LEAN_DECLINE, "export version");
    if (!lean_next_record(s, 1) || !s->receiver.header(s->receiver.to, format, LEAN_VERSION_STRING, version)) return false;
    for (size_t i = 0; i < lean_array_size(o->blocks); ++i) {
        lean_object *block = lean_array_get_core(o->blocks, i);
        const size_t n = lean_array_size(block);
        uint32_t parts[3] = {0};
        if (!lean_next_record(s, i + 2)) return false;
        next_block(o);
        if (!n || n > UINT32_MAX) return wrong(o);
        for (size_t j = 0; j < n; ++j) {
            lean_object *x = lean_array_get_core(block, j);
            const size_t kind = lean_unbox(member(x, 0));
            if (kind >= LD_FAMILY && kind <= LD_REC) ++parts[kind - LD_FAMILY];
            if (!declaration(o, x)) return wrong(o);
        }
        LeanBlockForm form = {s->decls, parts[0], parts[1], parts[2], (uint32_t)s->size, s->refs};
        if (!s->receiver.block(s->receiver.to, &form)) return wrong(o);
    }
    return true;
}

static bool retain_nothing(const LeanSource *s, TcRetainer *r) { (void)s; (void)r; return true; }
static void kept(LeanSource *s) { (void)s; }

static void close_objects(LeanSource *s) {
    Objects *o = (Objects *)s;
    free(o->seen);
    free(o->waiting);
    free(o->levels);
}

LeanSource *lean_objects_open(LeanKernel *k, void *blocks, const LeanReceiver *receiver) {
    Objects *o = calloc(1, sizeof *o);
    if (!o) return NULL;
    o->source = (LeanSource){.kernel = k, .receiver = *receiver, .read = read_objects, .retain = retain_nothing,
        .kept = kept, .close = close_objects};
    o->blocks = blocks;
    return &o->source;
}
