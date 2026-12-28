/* A lean4export stream is an ordered graph, not a collection of claims.
 * Each line can refer only to entries of earlier lines. A binder names an
 * earlier entry, which plays no part in checking. */
#define _GNU_SOURCE
#include "lean_record.h"
#include "lean_json.h"
#include "record_index.h"
#include "native/json_direct_v1.h"

#include <inttypes.h>
#include <string.h>

typedef struct {
    CettaRecordIndex ids;
    LeanRef *values;
    size_t capacity;
    uint64_t base;
    uint32_t count;
    bool contiguous;
} InputTable;

/* A historical proof can be demanded by a later elimination. Mark
 * names mentioned by constant expressions, including occurrences in
 * other proofs. Name indices may alias. Propagate a fingerprint along
 * the prefix chain so a second spelling shares the same mark. A
 * collision retains extra bodies. The anonymous name has no mark, and a
 * proof with this name is always kept. If we cannot read the names
 * conservatively the ordinary checked history keeps all of them. */
typedef struct {
    uint64_t *keys;
    size_t size, capacity;
    CettaRecordIndex mentioned;
    bool unknown;
} ProofUses;

typedef struct {
    uint64_t name, pre, part, reference;
    bool definition, prefix, component, constant, argument;
} NameRow;

static void register_use(ProofUses *uses, const NameRow *r) {
    if (uses->unknown) return;
    if (r->definition) {
        if (r->name != uses->size + 1 || !r->prefix || r->pre > uses->size || !r->component) {
            uses->unknown = true;
            return;
        }
        if (uses->size == uses->capacity) {
            size_t n = uses->capacity ? uses->capacity * 2 : 256;
            uint64_t *keys = n > SIZE_MAX / sizeof(*keys) || n <= uses->capacity ?
                NULL : realloc(uses->keys, n * sizeof(*keys));
            if (!keys) { uses->unknown = true; return; }
            uses->keys = keys;
            uses->capacity = n;
        }
        uint64_t parent = r->pre ? uses->keys[r->pre-1] : 0;
        uses->keys[uses->size++] = (parent * UINT64_C(0x9e3779b97f4a7c15)) ^ r->part;
    }
    if (r->constant) {
        if (!r->argument || r->reference > uses->size || (r->reference &&
            cetta_record_append(&uses->mentioned, uses->keys[r->reference-1]) ==
                CETTA_GSLT_U32_INDEX_RESOURCE_V1)) uses->unknown = true;
    }
}

static bool may_demand(const ProofUses *uses, uint64_t name) {
    uint32_t position;
    return uses->unknown || !name || name > uses->size ||
        cetta_record_find(&uses->mentioned, uses->keys[name-1], &position);
}

/* Most expressions serve a single declaration, usually its proof. Read a
 * seekable export ahead and mark each expression that is mentioned after
 * the block of records that introduced it, where a declaration ends each
 * block. The others leave the table as soon as that declaration is
 * checked. A document that this pass cannot follow keeps them all. */
typedef struct {
    ProofUses uses;
    uint64_t *later;  /* one bit per expression, by position */
    size_t words;
    uint32_t first;   /* the first expression of the next block */
    bool known;
} Document;

typedef struct {
    LeanSource source;
    InputTable names, levels, exprs;
    Document document;
    size_t published[3];
    char *bytes;      /* of a literal that a line writes in hexadecimal digits */
    size_t room;
    char number[24];  /* a component of a name in digits, if it is small */
    bool meta;
    bool unsupported_header;
    bool explicit_safety; /* applies to opaque declarations in this input dialect */
} Lines;

static bool bad(Lines *l) { return lean_malformed(l->source.kernel); }

static bool fields(Lines *l, Atom *a, const char *allowed) {
    int valid = lean_json_fields(a, allowed);
    return valid > 0 || (valid < 0 ? bad(l) :
        lean_fail(l->source.kernel, LEAN_DECLINE, "unknown field"));
}

static bool object_fields(Lines *l, Atom *a, const char *required, const char *allowed) {
    return lean_json_has_all(a, required) ? fields(l, a, allowed) : bad(l);
}

static bool materialize_index(LeanKernel *k, InputTable *t) {
    for (uint32_t j = 0; j < t->count; ++j) {
        if (cetta_record_append(&t->ids, t->base + j) != CETTA_GSLT_U32_INDEX_INSERTED_V1)
            return lean_fail(k, LEAN_RESOURCE, "export index");
    }
    t->contiguous = false;
    return true;
}

static bool append(LeanKernel *k, InputTable *t, uint64_t id, LeanRef x) {
    uint32_t position = t->count;
    if (position == UINT32_MAX) return lean_fail(k, LEAN_RESOURCE, "export index");
    if (!lean_reserve(k, (void **)&t->values, &t->capacity, (size_t)position+1, sizeof *t->values))
        return false;
    if (position == 0) {
        t->base = id;
        t->contiguous = true;
        t->values[0] = x;
        t->count = 1;
        return true;
    }
    if (t->contiguous) {
        if (id == t->base + position) {
            t->values[position] = x;
            t->count = position + 1;
            return true;
        }
        if (id >= t->base && id - t->base < position) return lean_malformed(k);
        if (!materialize_index(k, t)) return false;
    }
    CettaGsltU32IndexInsertResultV1 status = cetta_record_append(&t->ids, id);
    if (status == CETTA_GSLT_U32_INDEX_DUPLICATE_V1) return lean_malformed(k);
    if (status != CETTA_GSLT_U32_INDEX_INSERTED_V1)
        return lean_fail(k, LEAN_RESOURCE, "export index");
    t->values[position] = x;
    t->count = position + 1;
    return true;
}

static inline LeanRef indexed(LeanKernel *k, const InputTable *t, uint64_t key) {
    uint32_t at;
    if (__builtin_expect(t->contiguous, 1)) {
        if (__builtin_expect(key < t->base || key - t->base >= t->count, 0)) {
            lean_fail(k, LEAN_REFUSE, "unknown or forward reference");
            return 0;
        }
        at = (uint32_t)(key - t->base);
    } else if (!cetta_record_find(&t->ids, key, &at)) {
        lean_fail(k, LEAN_REFUSE, "unknown or forward reference");
        return 0;
    }
    LeanRef out = t->values[at];
    if (__builtin_expect(!out, 0)) lean_fail(k, LEAN_FAULT, "released expression");
    return out;
}

static LeanRef prior(Lines *l, const InputTable *index, Atom *id) {
    uint64_t key;
    if (!natural(id, &key)) {
        lean_fail(l->source.kernel, LEAN_REFUSE, "unknown or forward reference");
        return 0;
    }
    return indexed(l->source.kernel, index, key);
}

static LeanRef name_at(Lines *l, Atom *v) { return prior(l, &l->names, v); }
static LeanRef expr_at(Lines *l, Atom *v) { return prior(l, &l->exprs, v); }
static LeanRef level_at(Lines *l, Atom *v) { return prior(l, &l->levels, v); }

static bool small_nat(Lines *l, Atom *a, uint32_t *out) {
    uint64_t n;
    if (!natural(a, &n) || n >= UINT32_MAX) return bad(l);
    *out = (uint32_t)n;
    return true;
}

static bool vector(Lines *l, Atom *v, const InputTable *index, LeanSpan *out) {
    Atom *list = array(v);
    if (!list || list->expr.len > UINT32_MAX) return bad(l);
    *out = (LeanSpan){(uint32_t)l->source.used, (uint32_t)list->expr.len};
    for (uint32_t i = 0; i < out->count; ++i) {
        LeanRef x = prior(l, index, list->expr.elems[i]);
        if (!x || !lean_add_ref(&l->source, x)) return false;
    }
    return true;
}

/* The characters of a string, in which a zero is one like any other. */
static bool read_text(Lines *l, const Atom *v, LeanEntry *e) {
    if (!v || v->kind != ATOM_GROUNDED || v->ground.gkind != GV_STRING) return bad(l);
    e->text = v->ground.sval;
    e->length = atom_string_len(v);
    return true;
}

static bool read_number(Lines *l, const Atom *v, LeanEntry *e) {
    if (!(e->text = natural_digits(v, l->number))) return bad(l);
    e->length = strlen(e->text);
    return true;
}

static bool read_name(Lines *l, Atom *a, LeanEntry *e) {
    Atom *s = field(a, "str");
    Atom *v = s ? s : field(a, "num");
    const char *req = s ? "pre str" : "pre i";
    if (!object_fields(l, v, req, req)) return false;
    e->tag = s ? L_NAME : L_NUMBER;
    return (e->left = name_at(l, field(v, "pre"))) &&
        (s ? read_text(l, field(v, "str"), e) : read_number(l, field(v, "i"), e));
}

static bool read_level(Lines *l, Atom *a, LeanEntry *e) {
    Atom *v = field(a, "param");
    if (v) {
        e->tag = L_PARAM;
        return (e->name = name_at(l, v)) != 0;
    }
    if ((v = field(a, "succ"))) {
        e->tag = L_SUCC;
        return (e->left = level_at(l, v)) != 0;
    }
    bool ordinary = field(a, "max") != NULL;
    e->tag = ordinary ? L_MAX : L_IMAX;
    v = array(field(a, ordinary ? "max" : "imax"));
    if (!v || v->expr.len != 2u) return bad(l);
    return (e->left = level_at(l, v->expr.elems[0])) && (e->right = level_at(l, v->expr.elems[1]));
}

/* The bytes of an array, each written as two lowercase hexadecimal digits. */
static bool read_bytes(Lines *l, Atom *v, LeanEntry *e) {
    if (v->kind != ATOM_GROUNDED || v->ground.gkind != GV_STRING || atom_string_len(v) % 2) return bad(l);
    const char *s = v->ground.sval;
    size_t n = atom_string_len(v) / 2;
    if (!lean_reserve(l->source.kernel, (void **)&l->bytes, &l->room, n + 1, 1)) return false;
    for (size_t i = 0; i < n; ++i) {
        uint8_t byte;
        if (!lean_json_byte(s + 2*i, &byte)) return bad(l);
        l->bytes[i] = (char)byte;
    }
    e->text = l->bytes;
    e->length = n;
    return true;
}

static bool binder_info(const Atom *a, uint8_t *out) {
    static const char *const infos[] = {"default", "implicit", "strictImplicit", "instImplicit"};
    for (uint8_t i = 0; i < 4; ++i)
        if (is(a, infos[i])) { *out = i; return true; }
    return false;
}

static bool read_expr(Lines *l, Atom *a, LeanEntry *e) {
    Atom *v;
    if ((v = field(a, "bvar"))) {
        e->tag = L_VAR;
        return small_nat(l, v, &e->index);
    }
    if ((v = field(a, "sort"))) {
        e->tag = L_SORT;
        return (e->left = level_at(l, v)) != 0;
    }
    if ((v = field(a, "const"))) {
        LeanSpan us;
        e->tag = L_CONST;
        if (!object_fields(l, v, "name us", "name us") || !(e->name = name_at(l, field(v, "name"))) ||
            !vector(l, field(v, "us"), &l->levels, &us)) return false;
        e->levels = l->source.refs + us.at;
        e->count = us.count;
        return true;
    }
    if ((v = field(a, "app"))) {
        e->tag = L_APP;
        return object_fields(l, v, "fn arg", "fn arg") && (e->left = expr_at(l, field(v, "fn"))) &&
            (e->right = expr_at(l, field(v, "arg")));
    }
    if ((v = field(a, "proj"))) {
        e->tag = L_PROJ;
        return object_fields(l, v, "typeName idx struct", "typeName idx struct") &&
            small_nat(l, field(v, "idx"), &e->index) &&
            (e->name = name_at(l, field(v, "typeName"))) && (e->left = expr_at(l, field(v, "struct")));
    }
    if ((v = field(a, "mdata"))) {
        if (!object_fields(l, v, "data expr", "data expr")) return false;
        if (!body(field(v, "data"), "JsonObject")) return bad(l);
        e->alias = true;
        return (e->left = expr_at(l, field(v, "expr"))) != 0;
    }
    if ((v = field(a, "natVal"))) {
        e->tag = L_NAT;
        e->text = string(v);
        if (!e->text || !*e->text || e->text[strspn(e->text, "0123456789")]) return bad(l);
        e->length = strlen(e->text);
        return true;
    }
    if ((v = field(a, "strVal"))) {
        e->tag = L_STRING;
        return read_text(l, v, e);
    }
    if ((v = field(a, "byteArrayVal"))) {
        e->tag = L_BYTES;
        return read_bytes(l, v, e);
    }
    bool let = field(a, "letE") != NULL;
    bool lambda = field(a, "lam") != NULL;
    e->tag = let ? L_LET : lambda ? L_LAM : L_PI;
    v = field(a, let ? "letE" : lambda ? "lam" : "forallE");
    const char *req = let ? "name type value body nondep" : "name type body binderInfo";
    if (!object_fields(l, v, req, req)) return false;
    if (let ? !boolean(field(v, "nondep"), &e->nondep) : !binder_info(field(v, "binderInfo"), &e->binder))
        return bad(l);
    return (e->name = name_at(l, field(v, "name"))) && (e->left = expr_at(l, field(v, "type"))) &&
        (e->right = expr_at(l, field(v, "body"))) && (!let || (e->value = expr_at(l, field(v, "value"))));
}

static const struct { const char *key; unsigned feature; } declared[] = {
    {"isImpredicative", LEAN_IMPREDICATIVE}, {"isK", LEAN_K}, {"hasProjections", LEAN_PROJECTIONS},
    {"hasEta", LEAN_ETA}, {"hasLargeElim", LEAN_LARGE}
};

static bool declaration(Lines *l, LeanDeclKind kind, Atom *obj) {
    static const char *const keys[] = {
        [LD_DEF] = "name levelParams type value safety hints all",
        [LD_THM] = "name levelParams type value all",
        [LD_OPAQUE] = "name levelParams type value isUnsafe all",
        [LD_AXIOM] = "name levelParams type isUnsafe",
        [LD_FAMILY] = "name levelParams type isUnsafe numParams numIndices numNested all ctors isRec isReflexive",
        [LD_CTOR] = "name levelParams type isUnsafe numParams cidx numFields induct",
        [LD_REC] = "name levelParams type isUnsafe numParams numIndices numMotives numMinors all rules k",
        [LD_QUOT] = "name levelParams type kind"
    };
    static const char *const required_keys[] = {
        [LD_DEF] = "name levelParams type value safety hints all",
        [LD_THM] = "name levelParams type value all",
        [LD_OPAQUE] = "name levelParams type value all",
        [LD_AXIOM] = "name levelParams type isUnsafe",
        [LD_FAMILY] = "name levelParams type isUnsafe numParams numIndices numNested all ctors isRec",
        [LD_CTOR] = "name levelParams type isUnsafe numParams cidx numFields induct",
        [LD_REC] = "name levelParams type isUnsafe numParams numIndices numMotives numMinors all rules k",
        [LD_QUOT] = "name levelParams type kind"
    };
    LeanDeclForm *d = lean_add_form(&l->source, kind);
    if (!d) return false;
    /* A family has the complete older shape or the complete newer one. */
    if (kind == LD_FAMILY) {
        size_t count = 0, required = sizeof declared / sizeof *declared;
        for (size_t i = 0; i < required; ++i) count += field(obj, declared[i].key) != NULL;
        if (count && (count != required || field(obj, "isReflexive"))) return bad(l);
        d->declares = count != 0;
        if (d->declares) l->explicit_safety = true;
    }
    /* Read the version from the stream. An encoder has no checking environment. */
    const char *required = kind == LD_OPAQUE && l->explicit_safety
        ? "name levelParams type value all isUnsafe" : required_keys[kind];
    if (!object_fields(l, obj, required,
                       d->declares ? "name levelParams type isUnsafe numParams numIndices numNested all ctors isRec "
                                     "isImpredicative isK hasProjections hasEta hasLargeElim" : keys[kind]))
        return false;
    if (!(d->name = name_at(l, field(obj, "name"))) ||
        !vector(l, field(obj, "levelParams"), &l->names, &d->params) ||
        !(d->type = expr_at(l, field(obj, "type")))) return false;
    lean_attempt(&l->source, d->name);
    if (kind == LD_QUOT) {
        const char *names[] = {"type", "ctor", "lift", "ind"};
        while (d->ordinal < 4 && !is(field(obj, "kind"), names[d->ordinal])) ++d->ordinal;
        return d->ordinal < 4 || bad(l);
    }
    if (kind == LD_DEF) {
        Atom *safety = field(obj, "safety");
        if (!string(safety)) return bad(l);
        if (is(safety, "unsafe")) d->safety = LEAN_UNSAFE;
        else if (is(safety, "partial")) d->safety = LEAN_PARTIAL;
        else if (!is(safety, "safe")) return bad(l);
        Atom *hints = field(obj, "hints");
        if (is(hints, "abbrev")) d->height = LEAN_ABBREVIATION;
        else if (!is(hints, "opaque")) {
            if (!object_fields(l, hints, "regular", "regular")) return false;
            if (!height(field(hints, "regular"), &d->height)) return bad(l);
            d->regular = true;
        }
    } else if (kind != LD_THM) {
        /* Opaque declarations acquired a mandatory flag in Lean 4.38.
         * The edition also covers transitional files under a 3.1 header. */
        Atom *flag = field(obj, "isUnsafe");
        bool unsafe = false;
        if ((flag || kind != LD_OPAQUE) && !boolean(flag, &unsafe)) return bad(l);
        if (unsafe) d->safety = LEAN_UNSAFE;
    }
    if (kind == LD_AXIOM) return true;
    if (kind != LD_CTOR && !vector(l, field(obj, "all"), &l->names, &d->members)) return false;
    if (kind <= LD_OPAQUE) return (d->value = expr_at(l, field(obj, "value"))) != 0;
    if (!small_nat(l, field(obj, "numParams"), &d->num_params)) return false;
    if (kind == LD_CTOR)
        return (d->family = name_at(l, field(obj, "induct"))) && small_nat(l, field(obj, "cidx"), &d->ordinal) &&
            small_nat(l, field(obj, "numFields"), &d->fields);
    if (!small_nat(l, field(obj, "numIndices"), &d->indices)) return false;
    if (kind == LD_FAMILY) {
        if (!vector(l, field(obj, "ctors"), &l->names, &d->ctors) ||
            !small_nat(l, field(obj, "numNested"), &d->nested) ||
            !boolean(field(obj, "isRec"), &d->recursive)) return bad(l);
        if (!d->declares) return boolean(field(obj, "isReflexive"), &d->reflexive) || bad(l);
        for (size_t i = 0; i < sizeof declared / sizeof *declared; ++i) {
            bool holds;
            if (!boolean(field(obj, declared[i].key), &holds)) return bad(l);
            if (holds) d->features |= declared[i].feature;
        }
        return true;
    }
    Atom *rules = array(field(obj, "rules"));
    if (!rules || rules->expr.len > UINT32_MAX || !boolean(field(obj, "k"), &d->singleton) ||
        !small_nat(l, field(obj, "numMotives"), &d->motives) ||
        !small_nat(l, field(obj, "numMinors"), &d->minors))
        return bad(l);
    d->rules = (LeanSpan){(uint32_t)l->source.used, (uint32_t)rules->expr.len};
    for (uint32_t i = 0; i < d->rules.count; ++i) {
        Atom *rule = rules->expr.elems[i];
        uint32_t count;
        LeanRef constructor, value;
        if (!object_fields(l, rule, "ctor nfields rhs", "ctor nfields rhs") ||
            !small_nat(l, field(rule, "nfields"), &count) ||
            !(constructor = name_at(l, field(rule, "ctor"))) || !(value = expr_at(l, field(rule, "rhs"))) ||
            !lean_add_ref(&l->source, constructor) || !lean_add_ref(&l->source, count) ||
            !lean_add_ref(&l->source, value)) return false;
    }
    return true;
}

static bool mark(Document *d, size_t at) {
    size_t word = at / 64;
    if (word >= d->words) {
        size_t words = 2 * word + 64;
        uint64_t *later = realloc(d->later, words * sizeof *later);
        if (!later) return false;
        memset(later + d->words, 0, (words - d->words) * sizeof *later);
        d->later = later;
        d->words = words;
    }
    d->later[word] |= UINT64_C(1) << (at % 64);
    return true;
}

static inline bool mentions_expression_fast(const char *key, size_t n) {
    switch (n) {
    case 2: return key[0] == 'f' && key[1] == 'n';
    case 3: return (key[0] == 'a' && key[1] == 'r' && key[2] == 'g') ||
                   (key[0] == 'r' && key[1] == 'h' && key[2] == 's');
    case 4: return (key[0] == 't' && !memcmp(key, "type", 4)) ||
                   (key[0] == 'b' && !memcmp(key, "body", 4));
    case 5: return key[0] == 'v' && !memcmp(key, "value", 5);
    case 6: return key[0] == 's' && !memcmp(key, "struct", 6);
    default: return false;
    }
}

static inline bool la_u32(const uint8_t **pp, const uint8_t *end, uint32_t *out) {
    const uint8_t *p = *pp;
    if (p >= end || (unsigned)(*p - '0') > 9u) return false;
    uint64_t v = *p++ - '0';
    if (v) {
        while (p < end && (unsigned)(*p - '0') <= 9u) {
            v = v * 10u + (unsigned)(*p++ - '0');
            if (v > UINT32_MAX) return false;
        }
    }
    *pp = p;
    *out = (uint32_t)v;
    return true;
}

static inline bool la_lit(const uint8_t **pp, const uint8_t *end, const char *s, size_t n) {
    if ((size_t)(end - *pp) < n || memcmp(*pp, s, n)) return false;
    *pp += n;
    return true;
}

static bool look_ahead_line_general(Document *d, const uint8_t *p, const uint8_t *end,
                                    uint64_t *first, uint64_t *count, uint64_t *block) {
    char key[8];
    NameRow row = {0};
    bool published = false;
    while (p < end) {
        uint8_t c = *p++;
        if (c != '"') continue;
        bool escaped = false;
        size_t n = 0;
        while (p < end && *p != '"') {
            uint8_t ch = *p++;
            if (n < sizeof key) key[n++] = (char)ch;
            if (ch == '\\') { escaped = true; if (p < end) ++p; }
        }
        if (p < end) ++p; /* consume closing '"' */
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
        if (p >= end || *p != ':') continue;
        ++p;
        if (escaped) return false;
        if (n == 5 && !memcmp(key, "mdata", 5)) return false;
        if (n == 2 && key[0] == 'i' && (key[1] == 'n' || key[1] == 'l' || key[1] == 'e'))
            published = true;
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
        if (p >= end) return false;
        bool own = n == 2 && key[0] == 'i' && key[1] == 'e';
        bool expression = own || mentions_expression_fast(key, n);
        if (!d->uses.unknown && !expression) {
            if (n == 5 && !memcmp(key, "const", 5)) row.constant = true;
            if (n == 3 && !memcmp(key, "str", 3) && *p == '"') {
                ++p;
                if (row.component) d->uses.unknown = true;
                row.component = true;
                row.part = UINT64_C(14695981039346656037);
                while (p < end && *p != '"') {
                    int ch = *p++;
                    if (ch == '\\') {
                        if (p >= end) break;
                        ch = *p++;
                        if (ch == 'u') {
                            if (end - p < 4) return false;
                            char digits[5] = {(char)p[0], (char)p[1], (char)p[2], (char)p[3], 0};
                            p += 4;
                            char *eptr;
                            ch = (int)strtoul(digits, &eptr, 16);
                            if (eptr != digits + 4) return false;
                        } else if (ch != '/' && ch != '"' && ch != '\\') continue;
                    }
                    if (ch >= 32 && ch < 127)
                        row.part = (row.part ^ (unsigned)ch) * UINT64_C(1099511628211);
                }
                if (p < end) ++p;
                continue;
            }
            if (*p < '0' || *p > '9') continue;
            if (!((n == 2 && key[0] == 'i' && key[1] == 'n') ||
                  (n == 3 && !memcmp(key, "pre", 3)) ||
                  (n == 1 && key[0] == 'i') ||
                  (n == 4 && !memcmp(key, "name", 4))))
                continue;
        } else if (!expression) continue;
        uint64_t id = 0;
        bool index = expression || n > 1; /* a component of a name has no bound, but a fingerprint has */
        if (*p < '0' || *p > '9') return false;
        while (p < end && *p >= '0' && *p <= '9') {
            unsigned dg = (unsigned)(*p++ - '0');
            if (index && id > (UINT64_MAX - dg) / 10u) return false;
            id = 10u * id + dg;
        }
        if (p < end && *p != ',' && *p != '}' && *p != ' ' && *p != '\t' && *p != '\r') return false;
        if (!expression) {
            if (n == 4) {
                if (row.argument && row.constant) d->uses.unknown = true;
                row.argument = true;
                row.reference = id;
            } else if (n == 3) {
                if (row.prefix) d->uses.unknown = true;
                row.prefix = true;
                row.pre = id;
            } else if (n == 2) {
                if (row.definition) d->uses.unknown = true;
                row.definition = true;
                row.name = id;
            } else {
                if (row.component) d->uses.unknown = true;
                row.component = true;
                row.part = id;
            }
            continue;
        }
        if (id > UINT32_MAX) return false;
        if (own) {
            if (!*count) *first = id;
            if (id != *first + (*count)++) return false;
        } else if (id >= *first && id - *first < *block && !mark(d, (size_t)(id - *first)))
            return false;
    }
    if (!published) *block = *count;
    register_use(&d->uses, &row);
    return true;
}

#define LA_LIT(text) la_lit(&p, end, (text), sizeof(text) - 1)
static bool look_ahead_line(Document *d, const uint8_t *line, size_t len,
                            uint64_t *first, uint64_t *count, uint64_t *block) {
    while (len && line[len - 1] == '\r') --len;
    if (!len) {
        *block = *count;
        return true;
    }
    const uint8_t *p = line, *end = line + len;
    if (len >= 20 && line[0] == '{' && line[1] == '"') {
        uint8_t c2 = line[2];
        if (c2 == 'a' && LA_LIT("{\"app\":{\"arg\":")) {
            uint32_t a, fn, ie;
            if (la_u32(&p, end, &a) && LA_LIT(",\"fn\":") &&
                la_u32(&p, end, &fn) && LA_LIT("},\"ie\":") &&
                la_u32(&p, end, &ie) && p + 1 == end && *p == '}') {
                if ((uint64_t)a >= *first && (uint64_t)a - *first < *block &&
                    !mark(d, (size_t)((uint64_t)a - *first))) return false;
                if ((uint64_t)fn >= *first && (uint64_t)fn - *first < *block &&
                    !mark(d, (size_t)((uint64_t)fn - *first))) return false;
                if (!*count) *first = ie;
                return (uint64_t)ie == *first + (*count)++;
            }
        } else if (c2 == 'i' && line[3] == 'e' && LA_LIT("{\"ie\":")) {
            uint32_t ie, bd, nm, ty;
            if (la_u32(&p, end, &ie) && LA_LIT(",\"lam\":{\"binderInfo\":\"")) {
                if ((LA_LIT("default") || LA_LIT("implicit") ||
                     LA_LIT("strictImplicit") || LA_LIT("instImplicit")) &&
                    LA_LIT("\",\"body\":") && la_u32(&p, end, &bd) &&
                    LA_LIT(",\"name\":") && la_u32(&p, end, &nm) &&
                    LA_LIT(",\"type\":") && la_u32(&p, end, &ty) &&
                    LA_LIT("}}") && p == end) {
                    if (!*count) *first = ie;
                    if ((uint64_t)ie != *first + (*count)++) return false;
                    if ((uint64_t)bd >= *first && (uint64_t)bd - *first < *block &&
                        !mark(d, (size_t)((uint64_t)bd - *first))) return false;
                    if ((uint64_t)ty >= *first && (uint64_t)ty - *first < *block &&
                        !mark(d, (size_t)((uint64_t)ty - *first))) return false;
                    return true;
                }
            }
        } else if (c2 == 'f' && LA_LIT("{\"forallE\":{\"binderInfo\":\"")) {
            uint32_t bd, nm, ty, ie;
            if ((LA_LIT("default") || LA_LIT("implicit") ||
                 LA_LIT("strictImplicit") || LA_LIT("instImplicit")) &&
                LA_LIT("\",\"body\":") && la_u32(&p, end, &bd) &&
                LA_LIT(",\"name\":") && la_u32(&p, end, &nm) &&
                LA_LIT(",\"type\":") && la_u32(&p, end, &ty) &&
                LA_LIT("},\"ie\":") && la_u32(&p, end, &ie) &&
                p + 1 == end && *p == '}') {
                if ((uint64_t)bd >= *first && (uint64_t)bd - *first < *block &&
                    !mark(d, (size_t)((uint64_t)bd - *first))) return false;
                if ((uint64_t)ty >= *first && (uint64_t)ty - *first < *block &&
                    !mark(d, (size_t)((uint64_t)ty - *first))) return false;
                if (!*count) *first = ie;
                return (uint64_t)ie == *first + (*count)++;
            }
        } else if (c2 == 'c' && LA_LIT("{\"const\":{\"name\":")) {
            uint32_t nm, ie, u;
            if (la_u32(&p, end, &nm) && LA_LIT(",\"us\":[")) {
                bool ok_us = true;
                if (!LA_LIT("]")) {
                    for (;;) {
                        if (!la_u32(&p, end, &u)) { ok_us = false; break; }
                        if (LA_LIT("]")) break;
                        if (!LA_LIT(",")) { ok_us = false; break; }
                    }
                }
                if (ok_us && LA_LIT("},\"ie\":") && la_u32(&p, end, &ie) && p + 1 == end && *p == '}') {
                    if (!*count) *first = ie;
                    if ((uint64_t)ie != *first + (*count)++) return false;
                    if (!d->uses.unknown) {
                        NameRow r = {.reference=nm, .constant=true, .argument=true};
                        register_use(&d->uses, &r);
                    }
                    return true;
                }
            }
        } else if (c2 == 'i' && line[3] == 'n' && LA_LIT("{\"in\":")) {
            uint32_t id, pre;
            if (la_u32(&p, end, &id)) {
                if (LA_LIT(",\"str\":{\"pre\":") && la_u32(&p, end, &pre) &&
                    LA_LIT(",\"str\":\"")) {
                    uint64_t hash = UINT64_C(14695981039346656037);
                    bool ok_str = true;
                    while (p < end && *p != '"') {
                        uint8_t ch = *p++;
                        if (ch == '\\' || ch < 32 || ch >= 127) { ok_str = false; break; }
                        hash = (hash ^ (unsigned)ch) * UINT64_C(1099511628211);
                    }
                    if (ok_str && p + 3 == end && p[0] == '"' && p[1] == '}' && p[2] == '}') {
                        if (!d->uses.unknown) {
                            NameRow r = {.name=id, .pre=pre, .part=hash,
                                         .definition=true, .prefix=true, .component=true};
                            register_use(&d->uses, &r);
                        }
                        return true;
                    }
                } else if (LA_LIT(",\"num\":{\"i\":")) {
                    uint64_t nv = 0;
                    if (p < end && *p >= '0' && *p <= '9') {
                        while (p < end && *p >= '0' && *p <= '9') nv = nv * 10u + (unsigned)(*p++ - '0');
                        if (LA_LIT(",\"pre\":") &&
                            la_u32(&p, end, &pre) && LA_LIT("}}") && p == end) {
                            if (!d->uses.unknown) {
                                NameRow r = {.name=id, .pre=pre, .part=nv,
                                             .definition=true, .prefix=true, .component=true};
                                register_use(&d->uses, &r);
                            }
                            return true;
                        }
                    }
                }
            }
        }
    }
    return look_ahead_line_general(d, line, end, first, count, block);
}
#undef LA_LIT

static bool look_ahead(Document *d, FILE *f) {
    enum { LA_BUF = 262144 };
    uint8_t *buf = malloc(LA_BUF);
    if (!buf) return false;
    uint8_t *carry = NULL;
    size_t carry_len = 0, carry_cap = 0;
    uint64_t first = 0, count = 0, block = 0;
    bool first_line = true, ok = true;
    for (;;) {
        size_t got = fread(buf, 1, LA_BUF, f);
        if (!got) break;
        const uint8_t *p = buf, *end = buf + got;
        while (p < end) {
            const uint8_t *nl = memchr(p, '\n', (size_t)(end - p));
            if (!nl) {
                size_t rem = (size_t)(end - p);
                if (carry_len + rem > carry_cap) {
                    size_t ncap = carry_cap ? carry_cap * 2 : 4096;
                    while (ncap < carry_len + rem) ncap *= 2;
                    uint8_t *nc = realloc(carry, ncap);
                    if (!nc) { ok = false; goto done; }
                    carry = nc;
                    carry_cap = ncap;
                }
                memcpy(carry + carry_len, p, rem);
                carry_len += rem;
                break;
            }
            const uint8_t *line_ptr;
            size_t line_len;
            if (carry_len) {
                size_t seg = (size_t)(nl - p);
                if (carry_len + seg > carry_cap) {
                    size_t ncap = carry_cap ? carry_cap * 2 : 4096;
                    while (ncap < carry_len + seg) ncap *= 2;
                    uint8_t *nc = realloc(carry, ncap);
                    if (!nc) { ok = false; goto done; }
                    carry = nc;
                    carry_cap = ncap;
                }
                memcpy(carry + carry_len, p, seg);
                line_ptr = carry;
                line_len = carry_len + seg;
                carry_len = 0;
            } else {
                line_ptr = p;
                line_len = (size_t)(nl - p);
            }
            p = nl + 1;
            if (first_line) {
                first_line = false;
                /* Format 3.2.0 never reveals theorems, so ProofUses isn't needed! */
                if (line_len >= 27 && memmem(line_ptr, line_len, "\"format\":{\"version\":\"3.2.0\"}", 28))
                    d->uses.unknown = true;
                continue;
            }
            if (!look_ahead_line(d, line_ptr, line_len, &first, &count, &block)) {
                ok = false;
                goto done;
            }
        }
    }
    if (ok && carry_len && !first_line)
        ok = look_ahead_line(d, carry, carry_len, &first, &count, &block);
done:
    free(carry);
    free(buf);
    return ok && !ferror(f);
}

static void open_document(Document *d, FILE *input) {
    off_t start = ftello(input);
    if (start < 0 || fseeko(input, start, SEEK_SET)) return;
    d->known = look_ahead(d, input);
    clearerr(input);
    if (fseeko(input, start, SEEK_SET)) d->known = false;
}

static bool needed(const Document *d, size_t at) {
    return !d->known || (at / 64 < d->words && (d->later[at / 64] >> (at % 64) & 1));
}

/* Hand a declaration on, together with what it mentions. Its line ends a
 * block of expressions: forget those that nothing mentions again. A term
 * survives as long as another one or the receiver holds it. */
static bool publish(Lines *l, uint32_t families, uint32_t constructors, uint32_t recursors) {
    LeanSource *s = &l->source;
    LeanBlockForm block = {s->decls, families, constructors, recursors, (uint32_t)s->size, s->refs};
    for (uint32_t i = l->document.first; l->document.known && i < l->exprs.count; ++i)
        if (!needed(&l->document, i)) l->exprs.values[i] = 0;
    l->document.first = l->exprs.count;
    return s->receiver.block(s->receiver.to, &block);
}

static bool read_block(Lines *l, const char *kind, Atom *value) {
    static const struct { const char *key; LeanDeclKind kind; } kinds[] = {
        {"def", LD_DEF}, {"thm", LD_THM}, {"opaque", LD_OPAQUE}, {"axiom", LD_AXIOM}, {"quot", LD_QUOT}
    };
    for (size_t i = 0; i < sizeof kinds / sizeof *kinds; ++i) {
        if (strcmp(kind, kinds[i].key)) continue;
        if (!declaration(l, kinds[i].kind, value)) return false;
        uint64_t name;
        l->source.decls->mentioned = !l->document.known || !natural(field(value, "name"), &name) ||
            may_demand(&l->document.uses, name);
        return publish(l, 0, 0, 0);
    }
    if (strcmp(kind, "inductive")) return bad(l);
    if (!object_fields(l, value, "types ctors recs", "types ctors recs")) return false;
    Atom *parts[] = {array(field(value, "types")), array(field(value, "ctors")), array(field(value, "recs"))};
    size_t n = 0;
    for (size_t i = 0; i < 3; ++i) {
        if (!parts[i] || parts[i]->expr.len > UINT32_MAX - n) return bad(l);
        n += parts[i]->expr.len;
    }
    if (!parts[0]->expr.len || !parts[2]->expr.len) return bad(l);
    for (uint32_t i = 0; i < 3; ++i)
        for (uint32_t j = 0; j < parts[i]->expr.len; ++j)
            if (!declaration(l, (LeanDeclKind)(LD_FAMILY+i), parts[i]->expr.elems[j])) return false;
    return publish(l, (uint32_t)parts[0]->expr.len, (uint32_t)parts[1]->expr.len, (uint32_t)parts[2]->expr.len);
}

static bool read_record(Lines *l, Atom *a) {
    LeanSource *s = &l->source;
    LeanKernel *k = s->kernel;
    Atom *obj = body(a, "JsonObject");
    if (l->unsupported_header) {
        if (field(a, "meta")) return bad(l);
        k->line = 1;
        return lean_fail(k, LEAN_DECLINE, "export version");
    }
    if (!obj || !obj->expr.len || obj->expr.len > 2) return bad(l);
    if (!l->meta) {
        if (obj->expr.len != 1 || !field(a, "meta")) return bad(l);
        Atom *meta = field(a, "meta");
        const char *release = NULL;
        const LeanVersion *version = header_version(meta, &release);
        if (!version) { l->unsupported_header = true; return true; }
        l->meta = true;
        l->explicit_safety = version->declares_features;
        return s->receiver.header(s->receiver.to, string(field(field(meta, "format"), "version")), release, version);
    }
    if (obj->expr.len == 1) {
        Atom **kv = obj->expr.elems[0]->expr.elems;
        const char *kind = string(kv[1]);
        if (!kind || !strcmp(kind, "meta") || !strcmp(kind, "in") ||
            !strcmp(kind, "il") || !strcmp(kind, "ie")) return bad(l);
        return read_block(l, kind, kv[2]) || bad(l);
    }
    if (!lean_json_entry(a)) return bad(l);
    uint64_t id;
    InputTable *table;
    LeanEntry e = {0};
    bool ok;
    if (natural(field(a, "in"), &id)) {
        table = &l->names;
        ok = read_name(l, a, &e);
    } else if (natural(field(a, "il"), &id)) {
        table = &l->levels;
        ok = read_level(l, a, &e);
    } else if (natural(field(a, "ie"), &id)) {
        table = &l->exprs;
        ok = read_expr(l, a, &e);
    } else return bad(l);
    LeanRef x = ok ? s->receiver.entry(s->receiver.to, &e) : 0;
    return x ? append(k, table, id, x) : bad(l);
}

/* Common export records have a fixed spelling apart from natural
 * indices. Match the entire line before touching either table. Other
 * member orders, escaped keys, whitespace and wide indices go through
 * the general JSON reader with all its original diagnostics. */
typedef struct { const uint8_t *at, *end; } Cursor;

static inline bool literal(Cursor *c, const char *s, size_t n) {
    if ((size_t)(c->end - c->at) < n || memcmp(c->at, s, n)) return false;
    c->at += n;
    return true;
}

static inline bool index_at(Cursor *c, uint32_t *id) {
    if (c->at == c->end || (unsigned)(*c->at - '0') > 9u) return false;
    uint64_t n = *c->at++ - '0';
    if (n) {
        while (c->at != c->end && (unsigned)(*c->at - '0') <= 9u) {
            n = 10 * n + (*c->at++ - '0');
            if (n > UINT32_MAX) return false;
        }
    }
    *id = (uint32_t)n;
    return true;
}

#define LITERAL(text) literal(&c, text, sizeof(text) - 1)
static inline bool binder_at(Cursor *cursor, uint8_t *binder) {
    Cursor c = *cursor;
    if (LITERAL("default")) *binder = 0;
    else if (LITERAL("implicit")) *binder = 1;
    else if (LITERAL("strictImplicit")) *binder = 2;
    else if (LITERAL("instImplicit")) *binder = 3;
    else return false;
    *cursor = c;
    return true;
}

/* Until the whole line has matched, the places for values hold indices. */
static inline bool known(Lines *l, const InputTable *t, LeanRef *x) {
    return (*x = indexed(l->source.kernel, t, *x)) != 0;
}

enum { USUAL_LEVELS = 8 };
static bool usual_record(Lines *l, const uint8_t *bytes, size_t n, bool *handled) {
    if (!l->meta || n < 14u) return true;
    Cursor c = {bytes, bytes + n};
    LeanEntry e = {0};
    LeanRef levels[USUAL_LEVELS];
    uint32_t id;
    if (LITERAL("{\"app\":{\"arg\":")) {
        e.tag = L_APP;
        if (!index_at(&c, &e.right) || !LITERAL(",\"fn\":") ||
            !index_at(&c, &e.left) || !LITERAL("},\"ie\":") ||
            !index_at(&c, &id) || !LITERAL("}")) return true;
    } else if (LITERAL("{\"const\":{\"name\":")) {
        e.tag = L_CONST;
        if (!index_at(&c, &e.name) || !LITERAL(",\"us\":[")) return true;
        if (!LITERAL("]")) {
            for (;;) {
                if (e.count >= USUAL_LEVELS || !index_at(&c, &levels[e.count++])) return true;
                if (LITERAL("]")) break;
                if (!LITERAL(",")) return true;
            }
        }
        if (!LITERAL("},\"ie\":") || !index_at(&c, &id) || !LITERAL("}")) return true;
    } else if (LITERAL("{\"bvar\":")) {
        e.tag = L_VAR;
        if (!index_at(&c, &e.index) || e.index == UINT32_MAX ||
            !LITERAL(",\"ie\":") || !index_at(&c, &id) || !LITERAL("}")) return true;
    } else if (LITERAL("{\"forallE\":{")) {
        e.tag = L_PI;
        if (!LITERAL("\"binderInfo\":\"") || !binder_at(&c, &e.binder) || !LITERAL("\",\"body\":") ||
            !index_at(&c, &e.right) || !LITERAL(",\"name\":") ||
            !index_at(&c, &e.name) || !LITERAL(",\"type\":") ||
            !index_at(&c, &e.left) || !LITERAL("},\"ie\":") ||
            !index_at(&c, &id) || !LITERAL("}")) return true;
    } else if (LITERAL("{\"ie\":")) {
        if (!index_at(&c, &id)) return true;
        if (LITERAL(",\"lam\":{")) {
            e.tag = L_LAM;
            if (!LITERAL("\"binderInfo\":\"") || !binder_at(&c, &e.binder) || !LITERAL("\",\"body\":") ||
                !index_at(&c, &e.right) || !LITERAL(",\"name\":") ||
                !index_at(&c, &e.name) || !LITERAL(",\"type\":") ||
                !index_at(&c, &e.left) || !LITERAL("}}")) return true;
        } else if (LITERAL(",\"proj\":{\"idx\":")) {
            e.tag = L_PROJ;
            if (!index_at(&c, &e.index) || e.index == UINT32_MAX ||
                !LITERAL(",\"struct\":") || !index_at(&c, &e.left) ||
                !LITERAL(",\"typeName\":") || !index_at(&c, &e.name) ||
                !LITERAL("}}")) return true;
        } else if (LITERAL(",\"letE\":{\"body\":")) {
            e.tag = L_LET;
            if (!index_at(&c, &e.right) || !LITERAL(",\"name\":") ||
                !index_at(&c, &e.name) || !LITERAL(",\"nondep\":")) return true;
            e.nondep = LITERAL("true");
            if ((!e.nondep && !LITERAL("false")) || !LITERAL(",\"type\":") ||
                !index_at(&c, &e.left) || !LITERAL(",\"value\":") ||
                !index_at(&c, &e.value) || !LITERAL("}}")) return true;
        } else if (LITERAL(",\"sort\":")) {
            e.tag = L_SORT;
            if (!index_at(&c, &e.left) || !LITERAL("}")) return true;
        } else return true;
    } else if (LITERAL("{\"in\":")) {
        if (!index_at(&c, &id)) return true;
        if (LITERAL(",\"str\":{\"pre\":")) {
            e.tag = L_NAME;
            if (!index_at(&c, &e.left) || !LITERAL(",\"str\":\"")) return true;
            const uint8_t *start = c.at;
            while (c.at < c.end) {
                uint8_t ch = *c.at;
                if (ch == '"') break;
                if (ch < 0x20u || ch == '\\' || ch >= 0x80u) return true;
                ++c.at;
            }
            if (c.at == c.end) return true;
            e.text = (const char *)start;
            e.length = (size_t)(c.at - start);
            ++c.at;
            if (!LITERAL("}}")) return true;
        } else if (LITERAL(",\"num\":{\"i\":")) {
            e.tag = L_NUMBER;
            const uint8_t *start = c.at;
            if (c.at == c.end || (unsigned)(*c.at - '0') > 9u) return true;
            if (*c.at++ != '0') while (c.at < c.end && (unsigned)(*c.at - '0') <= 9u) ++c.at;
            e.text = (const char *)start;
            e.length = (size_t)(c.at - start);
            if (!LITERAL(",\"pre\":") || !index_at(&c, &e.left) || !LITERAL("}}")) return true;
        } else return true;
    } else return true;
    if (c.at != c.end) return true;
    *handled = true;
    LeanSource *s = &l->source;
    InputTable *table = e.tag == L_NAME || e.tag == L_NUMBER ? &l->names : &l->exprs;
    switch (e.tag) {
    case L_NAME: case L_NUMBER:
        if (!known(l, &l->names, &e.left)) return false;
        break;
    case L_APP:
        if (!known(l, &l->exprs, &e.left) || !known(l, &l->exprs, &e.right)) return false;
        break;
    case L_LAM: case L_PI: case L_LET:
        if (!known(l, &l->names, &e.name) || !known(l, &l->exprs, &e.left) ||
            (e.tag == L_LET && !known(l, &l->exprs, &e.value)) || !known(l, &l->exprs, &e.right)) return false;
        break;
    case L_CONST:
        if (!known(l, &l->names, &e.name)) return false;
        for (uint32_t i = 0; i < e.count; ++i)
            if (!known(l, &l->levels, &levels[i])) return false;
        e.levels = levels;
        break;
    case L_SORT:
        if (!known(l, &l->levels, &e.left)) return false;
        break;
    case L_PROJ:
        if (!known(l, &l->names, &e.name) || !known(l, &l->exprs, &e.left)) return false;
        break;
    default: break;
    }
    LeanRef x = s->receiver.entry(s->receiver.to, &e);
    return x && append(s->kernel, table, id, x);
}
#undef LITERAL

static void input_error(LeanKernel *k, CettaJsonRuntimeV1Status status) {
    switch (status) {
    case CETTA_JSON_RUNTIME_V1_ALLOCATION_FAILURE:
    case CETTA_JSON_RUNTIME_V1_RESOURCE_LIMIT:
        lean_fail(k, LEAN_RESOURCE, "reading JSON");
        break;
    case CETTA_JSON_RUNTIME_V1_INVALID_UTF8:
    case CETTA_JSON_RUNTIME_V1_INVALID_UNICODE_ESCAPE:
    case CETTA_JSON_RUNTIME_V1_MALFORMED_VALUE:
    case CETTA_JSON_RUNTIME_V1_SYNTAX_REJECTED:
        lean_fail(k, LEAN_REFUSE, "malformed JSON");
        break;
    default:
        lean_fail(k, LEAN_FAULT, "read input");
    }
}

/* One line, with the characters that end it. */
static bool read_line(Lines *l, const uint8_t *bytes, size_t n) {
    LeanSource *s = &l->source;
    LeanKernel *k = s->kernel;
    if (s->digest) cetta_native_sha256_update(s->digest, bytes, n);
    while (n && (bytes[n - 1] == '\n' || bytes[n - 1] == '\r')) --n;
    if (!lean_next_record(s, k->line + 1)) return false;
    bool handled = false;
    if (!usual_record(l, bytes, n, &handled)) return bad(l);
    if (handled) return true;
    Arena arena;
    arena_init(&arena);
    Atom *value = NULL;
    CettaJsonRuntimeV1Status status = CETTA_JSON_RUNTIME_V1_OK;
    bool ok = cetta_json_direct_v1_parse(&arena, bytes, n, true, false, 0, &value, &status, NULL, 0);
    if (ok) ok = read_record(l, value);
    else if (l->unsupported_header && status != CETTA_JSON_RUNTIME_V1_ALLOCATION_FAILURE) {
        k->line = 1;
        ok = lean_fail(k, LEAN_DECLINE, "export version");
    } else input_error(k, status);
    arena_free(&arena);
    return ok;
}

enum { READ_SIZE = 262144 };

/* What has been read is checked at once, as far as it has complete lines.
 * A pipe gives one line at a time, since another program can wait for the
 * verdict on it. */
static bool read_lines(LeanSource *s) {
    Lines *l = (Lines *)s;
    LeanKernel *k = s->kernel;
    uint8_t *bytes = NULL;
    size_t have = 0, room = 0;
    bool ok = true;
    if (ftello(s->input) < 0) {
        ssize_t n;
        while (ok && (n = getline((char **)&bytes, &room, s->input)) >= 0) ok = read_line(l, bytes, (size_t)n);
    } else while (ok) {
        if ((ok = lean_reserve(k, (void **)&bytes, &room, have + READ_SIZE, 1))) {
            size_t got = fread(bytes + have, 1, READ_SIZE, s->input), from = have, at = 0;
            if (!got) break;
            have += got;
            for (const uint8_t *end; ok && (end = memchr(bytes + from, '\n', have - from)); at = from) {
                from = (size_t)(end - bytes) + 1;
                ok = read_line(l, bytes + at, from - at);
            }
            have -= at;
            if (at) memmove(bytes, bytes + at, have);
        }
    }
    if (ok && have) ok = read_line(l, bytes, have);
    if (ok && !feof(s->input)) {
        lean_record_fails(s);
        ok = ferror(s->input) ? lean_fail(k, LEAN_FAULT, "read input") : lean_fail(k, LEAN_RESOURCE, "reading JSON");
    }
    if (ok && l->unsupported_header) ok = lean_fail(k, LEAN_DECLINE, "export version");
    free(bytes);
    return ok;
}

static bool retain_lines(const LeanSource *s, TcRetainer *r) {
    const Lines *l = (const Lines *)s;
    const InputTable *tables[] = {&l->names, &l->levels, &l->exprs};
    for (size_t i = 0; i < sizeof tables / sizeof *tables; ++i) {
        const InputTable *t = tables[i];
        for (size_t j = l->published[i]; j < t->count; ++j)
            if (t->values[j] && !tc_retain_term(r, t->values[j])) return false;
    }
    return true;
}

static void lines_kept(LeanSource *s) {
    Lines *l = (Lines *)s;
    l->published[0] = l->names.count;
    l->published[1] = l->levels.count;
    l->published[2] = l->exprs.count;
}

static void close_lines(LeanSource *s) {
    Lines *l = (Lines *)s;
    InputTable *tables[] = {&l->names, &l->levels, &l->exprs};
    for (size_t i = 0; i < sizeof tables / sizeof *tables; ++i) {
        cetta_record_index_free(&tables[i]->ids);
        free(tables[i]->values);
    }
    free(l->document.later);
    free(l->document.uses.keys);
    cetta_record_index_free(&l->document.uses.mentioned);
    free(l->bytes);
}

LeanSource *lean_ndjson_open(LeanKernel *k, FILE *input, const LeanReceiver *receiver, bool forget) {
    Lines *l = calloc(1, sizeof *l);
    if (!l) return NULL;
    l->source = (LeanSource){.kernel=k, .input=input, .receiver=*receiver, .read=read_lines,
        .retain=retain_lines, .kept=lines_kept, .close=close_lines};
    if (append(k, &l->names, 0, receiver->anonymous) && append(k, &l->levels, 0, receiver->zero) && forget)
        open_document(&l->document, input);
    return &l->source;
}
