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

#if !defined(NDJSON_STRICT_ISO_C11) && (defined(__GNUC__) || defined(__clang__))
#define NDJSON_LIKELY(x)   __builtin_expect(!!(x), 1)
#define NDJSON_UNLIKELY(x) __builtin_expect(!!(x), 0)
#define NDJSON_INLINE      static inline __attribute__((always_inline))
#define NDJSON_NOINLINE    static __attribute__((noinline))
#else
#define NDJSON_LIKELY(x)   (x)
#define NDJSON_UNLIKELY(x) (x)
#define NDJSON_INLINE      static inline
#define NDJSON_NOINLINE    static
#endif

typedef struct {
    CettaRecordIndex ids;
    LeanRef *values;
    size_t capacity;
    uint64_t base;
    uint32_t count;
    bool contiguous;
} InputTable;

/* Chunk-boundary-invariant 128-bit diagnostic digest of raw stream bytes read
 * in pass 1 vs pass 2 to detect a seekable file modified between passes.
 * Soundness does not rest on this checksum: stale liveness can only clear dead
 * slots to 0 (which fail closed on lookup) or mark a 3.1.0 theorem unmentioned. */
typedef struct {
    uint64_t bytes, h0, h1;
    uint8_t tail[8];
    uint8_t carry;
} StreamHash;

static void stream_hash_init(StreamHash *h) {
    h->bytes = 0;
    h->h0 = UINT64_C(0x243f6a8885a308d3);
    h->h1 = UINT64_C(0x13198a2e03707344);
    h->carry = 0;
}

NDJSON_INLINE void stream_hash_word(StreamHash *h, uint64_t w) {
    h->h0 = (h->h0 ^ w) * UINT64_C(0x9e3779b97f4a7c15);
    h->h1 = (h->h1 + w) * UINT64_C(0xbf58476d1ce4e5b9);
}

static void stream_hash_update(StreamHash *h, const uint8_t *data, size_t len) {
    h->bytes += (uint64_t)len;
    if (h->carry) {
        size_t need = 8u - h->carry;
        size_t take = len < need ? len : need;
        memcpy(h->tail + h->carry, data, take);
        h->carry = (uint8_t)(h->carry + take);
        data += take;
        len -= take;
        if (h->carry == 8u) {
            uint64_t w;
            memcpy(&w, h->tail, 8u);
            stream_hash_word(h, w);
            h->carry = 0;
        }
    }
    while (len >= 16u) {
        uint64_t w0, w1;
        memcpy(&w0, data, 8u);
        memcpy(&w1, data + 8u, 8u);
        stream_hash_word(h, w0);
        stream_hash_word(h, w1);
        data += 16u;
        len -= 16u;
    }
    while (len >= 8u) {
        uint64_t w;
        memcpy(&w, data, 8u);
        stream_hash_word(h, w);
        data += 8u;
        len -= 8u;
    }
    if (len) {
        memcpy(h->tail, data, len);
        h->carry = (uint8_t)len;
    }
}

static uint64_t stream_hash_mix(uint64_t x) {
    x ^= x >> 30;
    x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27;
    x *= UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static void stream_hash_finish(StreamHash *h) {
    if (h->carry) {
        memset(h->tail + h->carry, 0, 8u - h->carry);
        uint64_t w;
        memcpy(&w, h->tail, 8u);
        stream_hash_word(h, w ^ ((uint64_t)h->carry << 56));
        h->carry = 0;
    }
    stream_hash_word(h, h->bytes);
    uint64_t a = stream_hash_mix(h->h0 ^ h->h1);
    uint64_t b = stream_hash_mix(h->h1 + a);
    h->h0 = a;
    h->h1 = b;
}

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
    StreamHash hash;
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
    uint32_t *scratch_ids; /* raw u32 IDs staged before direct resolution */
    size_t scratch_cap;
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

static bool append_slow(LeanKernel *k, InputTable *t, uint64_t id, LeanRef x) {
    uint32_t position = t->count;
    if (position == UINT32_MAX) return lean_fail(k, LEAN_RESOURCE, "export index");
    if (!lean_reserve(k, (void **)&t->values, &t->capacity, (size_t)position + 1, sizeof *t->values))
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

NDJSON_INLINE bool append(LeanKernel *k, InputTable *t, uint64_t id, LeanRef x) {
    uint32_t position = t->count;
    if (NDJSON_LIKELY(t->contiguous && position < t->capacity &&
                      id == t->base + position && position < UINT32_MAX)) {
        t->values[position] = x;
        t->count = position + 1;
        return true;
    }
    return append_slow(k, t, id, x);
}

static LeanRef indexed_slow(LeanKernel *k, const InputTable *t, uint64_t key) {
    uint32_t at;
    if (t->contiguous) {
        if (key < t->base || key - t->base >= t->count) {
            lean_fail(k, LEAN_REFUSE, "unknown or forward reference");
            return 0;
        }
        at = (uint32_t)(key - t->base);
    } else if (!cetta_record_find(&t->ids, key, &at)) {
        lean_fail(k, LEAN_REFUSE, "unknown or forward reference");
        return 0;
    }
    LeanRef out = t->values[at];
    if (!out) lean_fail(k, LEAN_FAULT, "released expression");
    return out;
}

NDJSON_INLINE LeanRef indexed(LeanKernel *k, const InputTable *t, uint64_t key) {
    if (NDJSON_LIKELY(t->contiguous)) {
        uint64_t off = key - t->base;
        if (NDJSON_LIKELY(key >= t->base && off < t->count)) {
            LeanRef out = t->values[(uint32_t)off];
            if (NDJSON_LIKELY(out != 0)) return out;
        }
    }
    return indexed_slow(k, t, key);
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

/* =========================================================================
 * Portable ISO C11 Compact Syntax Primitives
 * ========================================================================= */

static bool find_bytes(const uint8_t *hay, size_t hay_len,
                       const char *needle, size_t needle_len) {
    if (!needle_len || hay_len < needle_len) return false;
    const uint8_t *end = hay + (hay_len - needle_len) + 1;
    uint8_t first = (uint8_t)needle[0];
    for (const uint8_t *p = hay; p < end; ++p) {
        p = memchr(p, first, (size_t)(end - p));
        if (!p) return false;
        if (memcmp(p, needle, needle_len) == 0) return true;
    }
    return false;
}

NDJSON_INLINE bool scan_lit_fast(const uint8_t **pp, const char *s, size_t n) {
    if (memcmp(*pp, s, n) != 0) return false;
    *pp += n;
    return true;
}

NDJSON_INLINE bool scan_lit(const uint8_t **pp, const uint8_t *end,
                            const char *s, size_t n) {
    if (NDJSON_UNLIKELY((size_t)(end - *pp) < n) || memcmp(*pp, s, n) != 0) return false;
    *pp += n;
    return true;
}

#define LIT(pp, end, text) scan_lit((pp), (end), (text), sizeof(text) - 1)
#define FLIT(pp, text)     scan_lit_fast((pp), (text), sizeof(text) - 1)

/* Scalar 4-digit unrolled strict RFC 8259 uint32 parser for guarded buffers
 * (>= 12 readable bytes with non-digit '\n' sentinel). Rejects leading zeros
 * and values > UINT32_MAX; reads at most 11 bytes. */
NDJSON_INLINE bool scan_u32_fast(const uint8_t **pp, uint32_t *out) {
    const uint8_t *p = *pp;
    uint32_t d0 = (uint32_t)(p[0] - '0');
    if (NDJSON_LIKELY(d0 - 1u < 9u)) {
        uint32_t d1 = (uint32_t)(p[1] - '0');
        uint32_t d2 = (uint32_t)(p[2] - '0');
        uint32_t d3 = (uint32_t)(p[3] - '0');
        if (NDJSON_LIKELY(d1 <= 9u && d2 <= 9u && d3 <= 9u)) {
            uint32_t v = d0 * 1000u + d1 * 100u + d2 * 10u + d3;
            p += 4;
            uint32_t e0 = (uint32_t)(p[0] - '0');
            uint32_t e1 = (uint32_t)(p[1] - '0');
            uint32_t e2 = (uint32_t)(p[2] - '0');
            uint32_t e3 = (uint32_t)(p[3] - '0');
            if (NDJSON_LIKELY(e0 > 9u || e1 > 9u || e2 > 9u || e3 > 9u)) {
                if (e0 <= 9u) {
                    v = v * 10u + e0; ++p;
                    if (e1 <= 9u) {
                        v = v * 10u + e1; ++p;
                        if (e2 <= 9u) { v = v * 10u + e2; ++p; }
                    }
                }
                *pp = p;
                *out = v;
                return true;
            }
            v = v * 10000u + e0 * 1000u + e1 * 100u + e2 * 10u + e3;
            p += 4;
            uint32_t d = (uint32_t)(p[0] - '0');
            if (d <= 9u) {
                v = v * 10u + d; ++p;
                d = (uint32_t)(p[0] - '0');
                if (d <= 9u) {
                    if (v > 429496729u || (v == 429496729u && d > 5u)) return false;
                    v = v * 10u + d; ++p;
                    if ((uint32_t)(p[0] - '0') <= 9u) return false;
                }
            }
            *pp = p;
            *out = v;
            return true;
        }
        uint32_t v = d0; ++p;
        if (d1 <= 9u) {
            v = v * 10u + d1; ++p;
            if (d2 <= 9u) { v = v * 10u + d2; ++p; }
        }
        *pp = p;
        *out = v;
        return true;
    }
    if (NDJSON_LIKELY(d0 == 0u && (uint32_t)(p[1] - '0') > 9u)) {
        *pp = p + 1;
        *out = 0u;
        return true;
    }
    return false;
}

NDJSON_INLINE bool scan_u32(const uint8_t **pp, const uint8_t *end, uint32_t *out) {
    const uint8_t *p = *pp;
    if (NDJSON_LIKELY((size_t)(end - p) >= 12u)) return scan_u32_fast(pp, out);
    if (NDJSON_UNLIKELY(p >= end)) return false;
    unsigned d0 = (unsigned)(*p - '0');
    if (NDJSON_UNLIKELY(d0 > 9u)) return false;
    ++p;
    if (NDJSON_LIKELY(d0 != 0u)) {
        uint64_t v = d0;
        while (p < end) {
            unsigned d = (unsigned)(*p - '0');
            if (d > 9u) break;
            v = v * 10u + d;
            if (NDJSON_UNLIKELY(v > UINT32_MAX)) return false;
            ++p;
        }
        *pp = p;
        *out = (uint32_t)v;
        return true;
    }
    if (NDJSON_UNLIKELY(p < end && (unsigned)(*p - '0') <= 9u)) return false;
    *pp = p;
    *out = 0u;
    return true;
}

NDJSON_INLINE bool scan_u63(const uint8_t **pp, const uint8_t *end, uint64_t *out) {
    const uint8_t *p = *pp;
    if (NDJSON_UNLIKELY(p >= end)) return false;
    unsigned d0 = (unsigned)(*p - '0');
    if (NDJSON_UNLIKELY(d0 > 9u)) return false;
    ++p;
    if (d0 == 0u) {
        if (NDJSON_UNLIKELY(p < end && (unsigned)(*p - '0') <= 9u)) return false;
        *pp = p;
        *out = 0u;
        return true;
    }
    uint64_t v = d0;
    while (p < end) {
        unsigned d = (unsigned)(*p - '0');
        if (d > 9u) break;
        if (NDJSON_UNLIKELY(v > ((uint64_t)INT64_MAX - d) / 10u)) return false;
        v = v * 10u + d;
        ++p;
    }
    *pp = p;
    *out = v;
    return true;
}

NDJSON_INLINE bool scan_digits_raw(const uint8_t **pp, const uint8_t *end,
                                   const uint8_t **start, size_t *len) {
    const uint8_t *p = *pp;
    if (p >= end || (unsigned)(*p - '0') > 9u) return false;
    const uint8_t *s = p;
    if (*p++ == '0') {
        if (p < end && (unsigned)(*p - '0') <= 9u) return false;
    } else {
        while (p < end && (unsigned)(*p - '0') <= 9u) ++p;
    }
    *start = s;
    *len = (size_t)(p - s);
    *pp = p;
    return true;
}

NDJSON_INLINE bool scan_height_mod32(const uint8_t **pp, const uint8_t *end,
                                     uint64_t *out) {
    const uint8_t *p = *pp;
    if (p >= end || (unsigned)(*p - '0') > 9u) return false;
    uint32_t low = (uint32_t)(*p++ - '0');
    if (low == 0u) {
        if (p < end && (unsigned)(*p - '0') <= 9u) return false;
    } else {
        while (p < end && (unsigned)(*p - '0') <= 9u)
            low = 10u * low + (uint32_t)(*p++ - '0');
    }
    *pp = p;
    *out = low;
    return true;
}

/* Scan a plain printable-ASCII JSON string (no escapes, no control bytes < 0x20,
 * no non-ASCII bytes >= 0x80). Any other byte falls back to cetta_json_direct_v1_parse. */
NDJSON_INLINE bool scan_plain_ascii(const uint8_t **pp, const uint8_t *end,
                                    const uint8_t **start, size_t *len) {
    const uint8_t *p = *pp;
    if (NDJSON_UNLIKELY(p >= end || *p != '"')) return false;
    ++p;
    const uint8_t *s = p;
    while (p < end) {
        uint8_t ch = *p;
        if (ch == '"') {
            *start = s;
            *len = (size_t)(p - s);
            *pp = p + 1;
            return true;
        }
        if (NDJSON_UNLIKELY(ch < 0x20u || ch == '\\' || ch >= 0x80u)) return false;
        ++p;
    }
    return false;
}

NDJSON_INLINE bool scan_binder_fast(const uint8_t **pp, uint8_t *out) {
    const uint8_t *p = *pp;
    if (*p == 'd' && FLIT(pp, "default")) { *out = 0; return true; }
    if (*p == 'i') {
        if (FLIT(pp, "implicit")) { *out = 1; return true; }
        if (FLIT(pp, "instImplicit")) { *out = 3; return true; }
        return false;
    }
    if (*p == 's' && FLIT(pp, "strictImplicit")) { *out = 2; return true; }
    return false;
}

NDJSON_INLINE bool scan_binder(const uint8_t **pp, const uint8_t *end, uint8_t *out) {
    const uint8_t *p = *pp;
    if (NDJSON_UNLIKELY(p >= end)) return false;
    if (*p == 'd' && LIT(pp, end, "default")) { *out = 0; return true; }
    if (*p == 'i') {
        if (LIT(pp, end, "implicit")) { *out = 1; return true; }
        if (LIT(pp, end, "instImplicit")) { *out = 3; return true; }
        return false;
    }
    if (*p == 's' && LIT(pp, end, "strictImplicit")) { *out = 2; return true; }
    return false;
}

NDJSON_INLINE bool scan_safety(const uint8_t **pp, const uint8_t *end, LeanSafety *out) {
    if (LIT(pp, end, "\"safe\""))    { *out = LEAN_SAFE;    return true; }
    if (LIT(pp, end, "\"unsafe\""))  { *out = LEAN_UNSAFE;  return true; }
    if (LIT(pp, end, "\"partial\"")) { *out = LEAN_PARTIAL; return true; }
    return false;
}

NDJSON_INLINE bool scan_eol_fast(const uint8_t **pp) {
    const uint8_t *p = *pp;
    if (NDJSON_LIKELY(*p == '\n')) { *pp = p + 1; return true; }
    if (p[0] == '\r' && p[1] == '\n') { *pp = p + 2; return true; }
    return false;
}

NDJSON_INLINE bool scan_eol(const uint8_t **pp, const uint8_t *end) {
    const uint8_t *p = *pp;
    if (NDJSON_LIKELY(p < end && *p == '\n')) { *pp = p + 1; return true; }
    if (p + 1 < end && p[0] == '\r' && p[1] == '\n') { *pp = p + 2; return true; }
    return false;
}

/* =========================================================================
 * Pass 1: Advisory Seekable Look-Ahead (Sparse 64-bit IDs + mdata + Digest)
 * ========================================================================= */

typedef struct {
    Document *doc;
    CettaRecordIndex ie_ids; /* sparse/64-bit expression ID -> dense position */
    uint32_t block;          /* count of ie defined before the current block */
} LookAhead;

static bool mark_grow(Document *d, size_t at) {
    size_t word = at / 64, n = d->words ? d->words : 64;
    while (n <= word) {
        if (n > SIZE_MAX / (2 * sizeof(*d->later))) return false;
        n *= 2;
    }
    uint64_t *p = realloc(d->later, n * sizeof(*d->later));
    if (!p) return false;
    memset(p + d->words, 0, (n - d->words) * sizeof(*d->later));
    d->later = p;
    d->words = n;
    d->later[word] |= UINT64_C(1) << (at % 64);
    return true;
}

NDJSON_INLINE bool mark_fast(Document *d, size_t at) {
    size_t word = at / 64;
    if (NDJSON_LIKELY(word < d->words)) {
        d->later[word] |= UINT64_C(1) << (at % 64);
        return true;
    }
    return mark_grow(d, at);
}

NDJSON_INLINE bool la_define_ie(LookAhead *la, uint64_t id) {
    if (NDJSON_LIKELY(la->ie_ids.count == la->ie_ids.consecutive)) {
        if (NDJSON_LIKELY(la->ie_ids.count > 0u &&
                          id == la->ie_ids.first + la->ie_ids.count &&
                          la->ie_ids.count < UINT32_MAX)) {
            ++la->ie_ids.count;
            ++la->ie_ids.consecutive;
            return true;
        }
        if (la->ie_ids.count == 0u) {
            la->ie_ids.first = id;
            la->ie_ids.count = 1u;
            la->ie_ids.consecutive = 1u;
            return true;
        }
    }
    return cetta_record_append(&la->ie_ids, id) == CETTA_GSLT_U32_INDEX_INSERTED_V1;
}

NDJSON_INLINE bool la_mark_ref(LookAhead *la, uint64_t id) {
    uint32_t pos;
    if (NDJSON_LIKELY(la->ie_ids.count == la->ie_ids.consecutive)) {
        uint64_t off = id - la->ie_ids.first;
        if (NDJSON_LIKELY(id < la->ie_ids.first || off >= la->block)) return true;
        return mark_fast(la->doc, (size_t)off);
    }
    if (!cetta_record_find(&la->ie_ids, id, &pos) || pos >= la->block) return true;
    return mark_fast(la->doc, (size_t)pos);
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

/* Skip an arbitrary JSON value inside mdata.data without inspecting inner keys. */
static bool la_skip_json_value(const uint8_t **pp, const uint8_t *end) {
    const uint8_t *p = *pp;
    size_t depth = 0;
    for (;;) {
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
        if (p >= end) return false;
        uint8_t c = *p;
        if (c == '{' || c == '[') { ++depth; ++p; continue; }
        if (c == '"') {
            ++p;
            while (p < end && *p != '"') {
                if (*p == '\\') { ++p; if (p >= end) return false; }
                ++p;
            }
            if (p >= end) return false;
            ++p;
        } else if (c == '}' || c == ']') {
            if (!depth) return false;
            --depth; ++p;
            if (!depth) { *pp = p; return true; }
            continue;
        } else {
            while (p < end && *p != ',' && *p != '}' && *p != ']' &&
                   *p != ' ' && *p != '\t' && *p != '\r') ++p;
        }
        if (!depth) { *pp = p; return true; }
        while (depth && p < end) {
            uint8_t k = *p;
            if (k == '"') {
                ++p;
                while (p < end && *p != '"') {
                    if (*p == '\\') { ++p; if (p >= end) return false; }
                    ++p;
                }
                if (p >= end) return false;
                ++p;
            } else if (k == '{' || k == '[') { ++depth; ++p; }
            else if (k == '}' || k == ']') { --depth; ++p; }
            else ++p;
        }
        if (depth) return false;
        *pp = p;
        return true;
    }
}

/* Scan "mdata":{"data":{...},"expr":<ie>} in either key order. */
static bool la_scan_mdata(LookAhead *la, const uint8_t **pp, const uint8_t *end) {
    const uint8_t *p = *pp;
    while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
    if (p >= end || *p != '{') return false;
    ++p;
    bool seen_data = false, seen_expr = false;
    for (;;) {
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
        if (p >= end) return false;
        if (*p == '}') { ++p; break; }
        if (seen_data || seen_expr) {
            if (*p != ',') return false;
            ++p;
            while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
        }
        const uint8_t *kstart; size_t klen;
        if (!scan_plain_ascii(&p, end, &kstart, &klen)) return false;
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
        if (p >= end || *p != ':') return false;
        ++p;
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
        if (klen == 4 && memcmp(kstart, "data", 4) == 0) {
            if (seen_data || p >= end || *p != '{' || !la_skip_json_value(&p, end)) return false;
            seen_data = true;
        } else if (klen == 4 && memcmp(kstart, "expr", 4) == 0) {
            uint64_t eid;
            if (seen_expr || !scan_u63(&p, end, &eid) || !la_mark_ref(la, eid)) return false;
            seen_expr = true;
        } else return false;
    }
    if (!seen_data || !seen_expr) return false;
    *pp = p;
    return true;
}

static bool look_ahead_line_general(LookAhead *la, const uint8_t *p, const uint8_t *end) {
    Document *d = la->doc;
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
        if (p < end) ++p;
        while (p < end && (*p == ' ' || *p == '\t' || *p == '\r')) ++p;
        if (p >= end || *p != ':') continue;
        ++p;
        if (escaped) return false;
        if (n == 5 && !memcmp(key, "mdata", 5)) {
            if (!la_scan_mdata(la, &p, end)) return false;
            continue;
        }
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
        bool index = expression || n > 1;
        if (*p < '0' || *p > '9') return false;
        while (p < end && *p >= '0' && *p <= '9') {
            unsigned dg = (unsigned)(*p++ - '0');
            if (index && id > ((uint64_t)INT64_MAX - dg) / 10u) return false;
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
        if (own) {
            if (!la_define_ie(la, id)) return false;
        } else if (!la_mark_ref(la, id)) {
            return false;
        }
    }
    if (!published) la->block = la->ie_ids.count;
    register_use(&d->uses, &row);
    return true;
}

static bool look_ahead(Document *d, FILE *f) {
    enum { LA_BUF = 262144, LA_GUARD = 128 };
    size_t cap = LA_BUF + LA_GUARD;
    uint8_t *buf = malloc(cap);
    if (!buf) return false;
    size_t have = 0;
    LookAhead la = {.doc = d};
    stream_hash_init(&d->hash);
    bool first_line = true, ok = true;
    for (;;) {
        if (have + LA_BUF + LA_GUARD > cap) {
            size_t ncap = cap * 2;
            while (ncap < have + LA_BUF + LA_GUARD) {
                if (ncap > SIZE_MAX / 2) { ok = false; goto done; }
                ncap *= 2;
            }
            uint8_t *nb = realloc(buf, ncap);
            if (!nb) { ok = false; goto done; }
            buf = nb;
            cap = ncap;
        }
        size_t got = fread(buf + have, 1, LA_BUF, f);
        if (!got) break;
        stream_hash_update(&d->hash, buf + have, got);
        have += got;
        memset(buf + have, '\n', LA_GUARD);
        const uint8_t *p = buf, *end = buf + have;
        if (first_line) {
            const uint8_t *nl = memchr(p, '\n', (size_t)(end - p));
            if (!nl) continue;
            first_line = false;
            size_t line_len = (size_t)(nl - p);
            while (line_len && p[line_len - 1] == '\r') --line_len;
            if (find_bytes(p, line_len, "\"format\":{\"version\":\"3.2.0\"}", 28))
                d->uses.unknown = true;
            p = nl + 1;
        }
        const uint8_t *safe_end = have >= LA_GUARD ? end - LA_GUARD : buf;
        while (p < end) {
            const uint8_t *line_start = p;
            /* Tight hot path for the 3 dominant forms (93.2% of lines: app, lam, forallE).
             * All three have bounded canonical max length <= 115 bytes < LA_GUARD (128). */
            if (NDJSON_LIKELY(p <= safe_end)) {
                if (NDJSON_LIKELY(FLIT(&p, "{\"app\":{\"arg\":"))) {
                    uint32_t a, fn, ie;
                    if (NDJSON_LIKELY(scan_u32_fast(&p, &a) && FLIT(&p, ",\"fn\":") &&
                                      scan_u32_fast(&p, &fn) && FLIT(&p, "},\"ie\":") &&
                                      scan_u32_fast(&p, &ie) && FLIT(&p, "}") &&
                                      scan_eol_fast(&p))) {
                        if (NDJSON_UNLIKELY(!la_mark_ref(&la, a) || !la_mark_ref(&la, fn) ||
                                            !la_define_ie(&la, ie))) {
                            ok = false; goto done;
                        }
                        continue;
                    }
                    p = line_start;
                } else if (FLIT(&p, "{\"ie\":")) {
                    uint32_t ie, bd, nm, ty;
                    uint8_t bi;
                    if (scan_u32_fast(&p, &ie) && FLIT(&p, ",\"lam\":{\"binderInfo\":\"") &&
                        scan_binder_fast(&p, &bi) && FLIT(&p, "\",\"body\":") &&
                        scan_u32_fast(&p, &bd) && FLIT(&p, ",\"name\":") &&
                        scan_u32_fast(&p, &nm) && FLIT(&p, ",\"type\":") &&
                        scan_u32_fast(&p, &ty) && FLIT(&p, "}}") && scan_eol_fast(&p)) {
                        if (!la_define_ie(&la, ie) || !la_mark_ref(&la, bd) || !la_mark_ref(&la, ty)) {
                            ok = false; goto done;
                        }
                        continue;
                    }
                    p = line_start;
                } else if (FLIT(&p, "{\"forallE\":{\"binderInfo\":\"")) {
                    uint8_t bi;
                    uint32_t bd, nm, ty, ie;
                    if (scan_binder_fast(&p, &bi) && FLIT(&p, "\",\"body\":") &&
                        scan_u32_fast(&p, &bd) && FLIT(&p, ",\"name\":") &&
                        scan_u32_fast(&p, &nm) && FLIT(&p, ",\"type\":") &&
                        scan_u32_fast(&p, &ty) && FLIT(&p, "},\"ie\":") &&
                        scan_u32_fast(&p, &ie) && FLIT(&p, "}") && scan_eol_fast(&p)) {
                        if (!la_mark_ref(&la, bd) || !la_mark_ref(&la, ty) || !la_define_ie(&la, ie)) {
                            ok = false; goto done;
                        }
                        continue;
                    }
                    p = line_start;
                }
            }
            const uint8_t *nl = memchr(line_start, '\n', (size_t)(end - line_start));
            if (!nl) {
                p = line_start;
                break;
            }
            const uint8_t *line_end = nl;
            while (line_end > line_start && line_end[-1] == '\r') --line_end;
            if (line_end == line_start) {
                la.block = la.ie_ids.count;
            } else if (!look_ahead_line_general(&la, line_start, line_end)) {
                ok = false;
                goto done;
            }
            p = nl + 1;
        }
        size_t consumed = (size_t)(p - buf);
        have -= consumed;
        if (consumed && have) memmove(buf, p, have);
    }
    if (ok && have && !first_line) {
        const uint8_t *line_end = buf + have;
        while (line_end > buf && line_end[-1] == '\r') --line_end;
        if (line_end == buf) la.block = la.ie_ids.count;
        else ok = look_ahead_line_general(&la, buf, line_end);
    }
    if (ok && !ferror(f)) stream_hash_finish(&d->hash);
done:
    cetta_record_index_free(&la.ie_ids);
    free(buf);
    return ok && !ferror(f);
}

static bool open_document(Lines *l, FILE *input) {
    Document *d = &l->document;
    off_t start = ftello(input);
    if (start < 0 || fseeko(input, start, SEEK_SET)) return true;
    d->known = look_ahead(d, input);
    clearerr(input);
    if (fseeko(input, start, SEEK_SET)) {
        d->known = false;
        return lean_fail(l->source.kernel, LEAN_FAULT, "rewind export");
    }
    return true;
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

/* =========================================================================
 * Pass 2: Compact Canonical Fast Path (9 dominant lean4export shapes:
 *   app, lam, forallE, in:str, in:num, const, letE, thm, def = 99.88% of Init).
 *   Every other record, non-canonical key order/whitespace, >32-bit ID,
 *   escape/non-ASCII text, or syntax/schema error falls through to the one
 *   authoritative cetta_json_direct_v1_parse + read_record path.
 * ========================================================================= */

static bool scratch_push_u32(Lines *l, size_t *used, uint32_t id) {
    if (*used == l->scratch_cap) {
        size_t ncap = l->scratch_cap ? l->scratch_cap * 2 : 64;
        if (ncap > UINT32_MAX || ncap > SIZE_MAX / sizeof(*l->scratch_ids)) return false;
        uint32_t *p = realloc(l->scratch_ids, ncap * sizeof(*l->scratch_ids));
        if (!p) return false;
        l->scratch_ids = p;
        l->scratch_cap = ncap;
    }
    l->scratch_ids[(*used)++] = id;
    return true;
}

static bool scan_u32_array(Lines *l, const uint8_t **pp, const uint8_t *end,
                           size_t *used, uint32_t *off, uint32_t *cnt) {
    const uint8_t *p = *pp;
    if (!LIT(&p, end, "[")) return false;
    *off = (uint32_t)*used;
    *cnt = 0;
    if (LIT(&p, end, "]")) { *pp = p; return true; }
    for (;;) {
        uint32_t v;
        if (!scan_u32(&p, end, &v) || !scratch_push_u32(l, used, v)) return false;
        ++(*cnt);
        if (LIT(&p, end, ",")) continue;
        if (LIT(&p, end, "]")) { *pp = p; return true; }
        return false;
    }
}

static bool resolve_span(Lines *l, const InputTable *t, uint32_t off, uint32_t cnt, LeanSpan *out) {
    LeanKernel *k = l->source.kernel;
    *out = (LeanSpan){(uint32_t)l->source.used, cnt};
    for (uint32_t i = 0; i < cnt; ++i) {
        LeanRef x = indexed(k, t, l->scratch_ids[off + i]);
        if (!x || !lean_add_ref(&l->source, x)) return false;
    }
    return true;
}

/* Emit a canonical thm or def in the exact resolution & attempt order of declaration(). */
static bool emit_simple_decl(Lines *l, LeanDeclKind kind, uint32_t name_id,
                             uint32_t type_id, uint32_t value_id,
                             LeanSafety safety, uint64_t height, bool regular,
                             uint32_t all_off, uint32_t all_cnt,
                             uint32_t lp_off, uint32_t lp_cnt) {
    LeanKernel *k = l->source.kernel;
    LeanDeclForm *d = lean_add_form(&l->source, kind);
    if (!d) return false;
    if (!(d->name = indexed(k, &l->names, name_id)) ||
        !resolve_span(l, &l->names, lp_off, lp_cnt, &d->params) ||
        !(d->type = indexed(k, &l->exprs, type_id)))
        return false;
    lean_attempt(&l->source, d->name);
    d->safety = safety;
    d->height = height;
    d->regular = regular;
    if (!resolve_span(l, &l->names, all_off, all_cnt, &d->members) ||
        !(d->value = indexed(k, &l->exprs, value_id)))
        return false;
    d->mentioned = !l->document.known || may_demand(&l->document.uses, name_id);
    return publish(l, 0, 0, 0);
}

NDJSON_NOINLINE bool usual_canonical(Lines *l, const uint8_t **pp, const uint8_t *end,
                                     bool require_eol, bool *handled) {
    if (NDJSON_UNLIKELY(!l->meta || l->unsupported_header)) return true;
    const uint8_t *p = *pp;
    if (NDJSON_UNLIKELY(end - p < 12 || p[0] != '{' || p[1] != '"')) return true;
    LeanSource *s = &l->source;
    LeanKernel *k = s->kernel;
    uint8_t c2 = p[2];

    if (c2 == 'a') {
        if (LIT(&p, end, "{\"app\":{\"arg\":")) {
            uint32_t right, left, id;
            if (scan_u32(&p, end, &right) && LIT(&p, end, ",\"fn\":") &&
                scan_u32(&p, end, &left) && LIT(&p, end, "},\"ie\":") &&
                scan_u32(&p, end, &id) && LIT(&p, end, "}") &&
                (require_eol ? scan_eol(&p, end) : p == end)) {
                *pp = p; *handled = true;
                if (require_eol && !lean_next_record(s, k->line + 1)) return false;
                LeanEntry e = {.tag = L_APP};
                if (!(e.left = indexed(k, &l->exprs, left)) ||
                    !(e.right = indexed(k, &l->exprs, right))) return false;
                LeanRef x = s->receiver.entry(s->receiver.to, &e);
                return x && append(k, &l->exprs, id, x);
            }
        }
        return true;
    }

    if (c2 == 'i') {
        uint8_t c3 = p[3];
        if (c3 == 'e' && LIT(&p, end, "{\"ie\":")) {
            uint32_t id;
            if (!scan_u32(&p, end, &id) || p + 2 >= end || p[0] != ',' || p[1] != '"') return true;
            if (p[2] == 'l') {
                if (LIT(&p, end, ",\"lam\":{\"binderInfo\":\"")) {
                    uint32_t right, name, left;
                    LeanEntry e = {.tag = L_LAM};
                    if (scan_binder(&p, end, &e.binder) && LIT(&p, end, "\",\"body\":") &&
                        scan_u32(&p, end, &right) && LIT(&p, end, ",\"name\":") &&
                        scan_u32(&p, end, &name) && LIT(&p, end, ",\"type\":") &&
                        scan_u32(&p, end, &left) && LIT(&p, end, "}}") &&
                        (require_eol ? scan_eol(&p, end) : p == end)) {
                        *pp = p; *handled = true;
                        if (require_eol && !lean_next_record(s, k->line + 1)) return false;
                        if (!(e.name = indexed(k, &l->names, name)) ||
                            !(e.left = indexed(k, &l->exprs, left)) ||
                            !(e.right = indexed(k, &l->exprs, right))) return false;
                        LeanRef x = s->receiver.entry(s->receiver.to, &e);
                        return x && append(k, &l->exprs, id, x);
                    }
                    return true;
                }
                if (LIT(&p, end, ",\"letE\":{\"body\":")) {
                    uint32_t right, name, left, val;
                    LeanEntry e = {.tag = L_LET};
                    if (scan_u32(&p, end, &right) && LIT(&p, end, ",\"name\":") &&
                        scan_u32(&p, end, &name) && LIT(&p, end, ",\"nondep\":")) {
                        e.nondep = LIT(&p, end, "true");
                        if ((e.nondep || LIT(&p, end, "false")) && LIT(&p, end, ",\"type\":") &&
                            scan_u32(&p, end, &left) && LIT(&p, end, ",\"value\":") &&
                            scan_u32(&p, end, &val) && LIT(&p, end, "}}") &&
                            (require_eol ? scan_eol(&p, end) : p == end)) {
                            *pp = p; *handled = true;
                            if (require_eol && !lean_next_record(s, k->line + 1)) return false;
                            if (!(e.name = indexed(k, &l->names, name)) ||
                                !(e.left = indexed(k, &l->exprs, left)) ||
                                !(e.value = indexed(k, &l->exprs, val)) ||
                                !(e.right = indexed(k, &l->exprs, right))) return false;
                            LeanRef x = s->receiver.entry(s->receiver.to, &e);
                            return x && append(k, &l->exprs, id, x);
                        }
                    }
                }
            }
            return true;
        }
        if (c3 == 'n' && LIT(&p, end, "{\"in\":")) {
            uint32_t id, pre;
            if (!scan_u32(&p, end, &id)) return true;
            if (LIT(&p, end, ",\"str\":{\"pre\":")) {
                const uint8_t *str_p; size_t slen;
                if (scan_u32(&p, end, &pre) && LIT(&p, end, ",\"str\":") &&
                    scan_plain_ascii(&p, end, &str_p, &slen) && LIT(&p, end, "}}") &&
                    (require_eol ? scan_eol(&p, end) : p == end)) {
                    *pp = p; *handled = true;
                    if (require_eol && !lean_next_record(s, k->line + 1)) return false;
                    LeanEntry e = {.tag = L_NAME, .text = (const char *)str_p, .length = slen};
                    if (!(e.left = indexed(k, &l->names, pre))) return false;
                    LeanRef x = s->receiver.entry(s->receiver.to, &e);
                    return x && append(k, &l->names, id, x);
                }
                return true;
            }
            if (LIT(&p, end, ",\"num\":{\"i\":")) {
                const uint8_t *ds; size_t dlen;
                if (scan_digits_raw(&p, end, &ds, &dlen) && LIT(&p, end, ",\"pre\":") &&
                    scan_u32(&p, end, &pre) && LIT(&p, end, "}}") &&
                    (require_eol ? scan_eol(&p, end) : p == end)) {
                    *pp = p; *handled = true;
                    if (require_eol && !lean_next_record(s, k->line + 1)) return false;
                    LeanEntry e = {.tag = L_NUMBER, .text = (const char *)ds, .length = dlen};
                    if (!(e.left = indexed(k, &l->names, pre))) return false;
                    LeanRef x = s->receiver.entry(s->receiver.to, &e);
                    return x && append(k, &l->names, id, x);
                }
            }
        }
        return true;
    }

    if (c2 == 'f' && LIT(&p, end, "{\"forallE\":{\"binderInfo\":\"")) {
        uint32_t right, name, left, id;
        LeanEntry e = {.tag = L_PI};
        if (scan_binder(&p, end, &e.binder) && LIT(&p, end, "\",\"body\":") &&
            scan_u32(&p, end, &right) && LIT(&p, end, ",\"name\":") &&
            scan_u32(&p, end, &name) && LIT(&p, end, ",\"type\":") &&
            scan_u32(&p, end, &left) && LIT(&p, end, "},\"ie\":") &&
            scan_u32(&p, end, &id) && LIT(&p, end, "}") &&
            (require_eol ? scan_eol(&p, end) : p == end)) {
            *pp = p; *handled = true;
            if (require_eol && !lean_next_record(s, k->line + 1)) return false;
            if (!(e.name = indexed(k, &l->names, name)) ||
                !(e.left = indexed(k, &l->exprs, left)) ||
                !(e.right = indexed(k, &l->exprs, right))) return false;
            LeanRef x = s->receiver.entry(s->receiver.to, &e);
            return x && append(k, &l->exprs, id, x);
        }
        return true;
    }

    if (c2 == 'c' && LIT(&p, end, "{\"const\":{\"name\":")) {
        uint32_t name, id, us_off = 0, us_cnt = 0;
        size_t su = 0;
        if (scan_u32(&p, end, &name) && LIT(&p, end, ",\"us\":") &&
            scan_u32_array(l, &p, end, &su, &us_off, &us_cnt) &&
            LIT(&p, end, "},\"ie\":") && scan_u32(&p, end, &id) &&
            LIT(&p, end, "}") && (require_eol ? scan_eol(&p, end) : p == end)) {
            *pp = p; *handled = true;
            if (require_eol && !lean_next_record(s, k->line + 1)) return false;
            LeanEntry e = {.tag = L_CONST};
            LeanSpan us;
            if (!(e.name = indexed(k, &l->names, name)) ||
                !resolve_span(l, &l->levels, us_off, us_cnt, &us)) return false;
            e.levels = s->refs + us.at;
            e.count = us.count;
            LeanRef x = s->receiver.entry(s->receiver.to, &e);
            return x && append(k, &l->exprs, id, x);
        }
        return true;
    }

    if (c2 == 't' && LIT(&p, end, "{\"thm\":{\"all\":")) {
        size_t su = 0;
        uint32_t all_off, all_cnt, lp_off, lp_cnt, nm, ty, val;
        if (scan_u32_array(l, &p, end, &su, &all_off, &all_cnt) &&
            LIT(&p, end, ",\"levelParams\":") &&
            scan_u32_array(l, &p, end, &su, &lp_off, &lp_cnt) &&
            LIT(&p, end, ",\"name\":") && scan_u32(&p, end, &nm) &&
            LIT(&p, end, ",\"type\":") && scan_u32(&p, end, &ty) &&
            LIT(&p, end, ",\"value\":") && scan_u32(&p, end, &val) &&
            LIT(&p, end, "}}") && (require_eol ? scan_eol(&p, end) : p == end)) {
            *pp = p; *handled = true;
            if (require_eol && !lean_next_record(s, k->line + 1)) return false;
            return emit_simple_decl(l, LD_THM, nm, ty, val, LEAN_SAFE, 0, false,
                                    all_off, all_cnt, lp_off, lp_cnt);
        }
        return true;
    }

    if (c2 == 'd' && LIT(&p, end, "{\"def\":{\"all\":")) {
        size_t su = 0;
        uint32_t all_off, all_cnt, lp_off, lp_cnt, nm, ty, val;
        uint64_t h = 0;
        bool regular = false;
        LeanSafety safety = LEAN_SAFE;
        if (!scan_u32_array(l, &p, end, &su, &all_off, &all_cnt) || !LIT(&p, end, ",\"hints\":"))
            return true;
        if (LIT(&p, end, "\"abbrev\"")) h = LEAN_ABBREVIATION;
        else if (!LIT(&p, end, "\"opaque\"")) {
            if (!LIT(&p, end, "{\"regular\":") || !scan_height_mod32(&p, end, &h) ||
                !LIT(&p, end, "}")) return true;
            regular = true;
        }
        if (LIT(&p, end, ",\"levelParams\":") &&
            scan_u32_array(l, &p, end, &su, &lp_off, &lp_cnt) &&
            LIT(&p, end, ",\"name\":") && scan_u32(&p, end, &nm) &&
            LIT(&p, end, ",\"safety\":") && scan_safety(&p, end, &safety) &&
            LIT(&p, end, ",\"type\":") && scan_u32(&p, end, &ty) &&
            LIT(&p, end, ",\"value\":") && scan_u32(&p, end, &val) &&
            LIT(&p, end, "}}") && (require_eol ? scan_eol(&p, end) : p == end)) {
            *pp = p; *handled = true;
            if (require_eol && !lean_next_record(s, k->line + 1)) return false;
            return emit_simple_decl(l, LD_DEF, nm, ty, val, safety, h, regular,
                                    all_off, all_cnt, lp_off, lp_cnt);
        }
        return true;
    }

    return true;
}

#undef LIT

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
static bool read_line(Lines *l, const uint8_t *bytes, size_t n, bool digest_done) {
    LeanSource *s = &l->source;
    LeanKernel *k = s->kernel;
    if (s->digest && !digest_done) cetta_native_sha256_update(s->digest, bytes, n);
    while (n && (bytes[n - 1] == '\n' || bytes[n - 1] == '\r')) --n;
    if (!lean_next_record(s, k->line + 1)) return false;
    bool handled = false;
    const uint8_t *p = bytes;
    if (!usual_canonical(l, &p, bytes + n, false, &handled)) return bad(l);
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

enum { READ_SIZE = 262144, READ_GUARD = 128 };

/* What has been read is checked at once, as far as it has complete lines.
 * A pipe gives one line at a time, since another program can wait for the
 * verdict on it. */
static bool read_lines(LeanSource *s) {
    Lines *l = (Lines *)s;
    LeanKernel *k = s->kernel;
    uint8_t *bytes = NULL;
    size_t have = 0, room = 0;
    bool ok = true;
    StreamHash p2_hash;
    stream_hash_init(&p2_hash);
    if (ftello(s->input) < 0) {
        ssize_t n;
        while (ok && (n = getline((char **)&bytes, &room, s->input)) >= 0)
            ok = read_line(l, bytes, (size_t)n, false);
    } else while (ok) {
        if ((ok = lean_reserve(k, (void **)&bytes, &room, have + READ_SIZE + READ_GUARD, 1))) {
            size_t got = fread(bytes + have, 1, READ_SIZE, s->input);
            if (!got) break;
            if (l->document.known) stream_hash_update(&p2_hash, bytes + have, got);
            if (s->digest) cetta_native_sha256_update(s->digest, bytes + have, got);
            have += got;
            memset(bytes + have, '\n', READ_GUARD);
            const uint8_t *p = bytes, *end = bytes + have;
            const uint8_t *safe_end = have >= READ_GUARD ? end - READ_GUARD : bytes;
            while (ok && p < end) {
                if (NDJSON_LIKELY(l->meta && !l->unsupported_header)) {
                    const uint8_t *line_start = p;
                    /* Tight hot path for app / lam / forallE (93.2% of lines, <= 115 B < 128 B). */
                    if (NDJSON_LIKELY(p <= safe_end)) {
                        if (NDJSON_LIKELY(FLIT(&p, "{\"app\":{\"arg\":"))) {
                            uint32_t right, left, id;
                            if (NDJSON_LIKELY(scan_u32_fast(&p, &right) && FLIT(&p, ",\"fn\":") &&
                                              scan_u32_fast(&p, &left) && FLIT(&p, "},\"ie\":") &&
                                              scan_u32_fast(&p, &id) && FLIT(&p, "}") &&
                                              scan_eol_fast(&p))) {
                                if (NDJSON_UNLIKELY(!lean_next_record(s, k->line + 1))) {
                                    ok = false; break;
                                }
                                LeanEntry e = {.tag = L_APP};
                                if (NDJSON_UNLIKELY(!(e.left = indexed(k, &l->exprs, left)) ||
                                                    !(e.right = indexed(k, &l->exprs, right)))) {
                                    ok = bad(l); break;
                                }
                                LeanRef x = s->receiver.entry(s->receiver.to, &e);
                                if (NDJSON_UNLIKELY(!x || !append(k, &l->exprs, id, x))) {
                                    ok = bad(l); break;
                                }
                                continue;
                            }
                            p = line_start;
                        } else if (FLIT(&p, "{\"ie\":")) {
                            uint32_t id, right, name, left;
                            LeanEntry e = {.tag = L_LAM};
                            if (scan_u32_fast(&p, &id) && FLIT(&p, ",\"lam\":{\"binderInfo\":\"") &&
                                scan_binder_fast(&p, &e.binder) && FLIT(&p, "\",\"body\":") &&
                                scan_u32_fast(&p, &right) && FLIT(&p, ",\"name\":") &&
                                scan_u32_fast(&p, &name) && FLIT(&p, ",\"type\":") &&
                                scan_u32_fast(&p, &left) && FLIT(&p, "}}") && scan_eol_fast(&p)) {
                                if (NDJSON_UNLIKELY(!lean_next_record(s, k->line + 1))) {
                                    ok = false; break;
                                }
                                if (NDJSON_UNLIKELY(!(e.name = indexed(k, &l->names, name)) ||
                                                    !(e.left = indexed(k, &l->exprs, left)) ||
                                                    !(e.right = indexed(k, &l->exprs, right)))) {
                                    ok = bad(l); break;
                                }
                                LeanRef x = s->receiver.entry(s->receiver.to, &e);
                                if (NDJSON_UNLIKELY(!x || !append(k, &l->exprs, id, x))) {
                                    ok = bad(l); break;
                                }
                                continue;
                            }
                            p = line_start;
                        } else if (FLIT(&p, "{\"forallE\":{\"binderInfo\":\"")) {
                            uint32_t right, name, left, id;
                            LeanEntry e = {.tag = L_PI};
                            if (scan_binder_fast(&p, &e.binder) && FLIT(&p, "\",\"body\":") &&
                                scan_u32_fast(&p, &right) && FLIT(&p, ",\"name\":") &&
                                scan_u32_fast(&p, &name) && FLIT(&p, ",\"type\":") &&
                                scan_u32_fast(&p, &left) && FLIT(&p, "},\"ie\":") &&
                                scan_u32_fast(&p, &id) && FLIT(&p, "}") && scan_eol_fast(&p)) {
                                if (NDJSON_UNLIKELY(!lean_next_record(s, k->line + 1))) {
                                    ok = false; break;
                                }
                                if (NDJSON_UNLIKELY(!(e.name = indexed(k, &l->names, name)) ||
                                                    !(e.left = indexed(k, &l->exprs, left)) ||
                                                    !(e.right = indexed(k, &l->exprs, right)))) {
                                    ok = bad(l); break;
                                }
                                LeanRef x = s->receiver.entry(s->receiver.to, &e);
                                if (NDJSON_UNLIKELY(!x || !append(k, &l->exprs, id, x))) {
                                    ok = bad(l); break;
                                }
                                continue;
                            }
                            p = line_start;
                        }
                    }
                    bool handled = false;
                    ok = usual_canonical(l, &p, end, true, &handled);
                    if (!ok) { bad(l); break; }
                    if (NDJSON_LIKELY(handled)) continue;
                    p = line_start;
                }
                const uint8_t *nl = memchr(p, '\n', (size_t)(end - p));
                if (!nl) break;
                ok = read_line(l, p, (size_t)(nl - p) + 1, true);
                p = nl + 1;
            }
            size_t consumed = (size_t)(p - bytes);
            have -= consumed;
            if (consumed && have) memmove(bytes, p, have);
        }
    }
    if (ok && have) ok = read_line(l, bytes, have, true);
    if (ok && !feof(s->input)) {
        lean_record_fails(s);
        ok = ferror(s->input) ? lean_fail(k, LEAN_FAULT, "read input") : lean_fail(k, LEAN_RESOURCE, "reading JSON");
    }
    if (ok && l->unsupported_header) ok = lean_fail(k, LEAN_DECLINE, "export version");
    if (ok && l->document.known) {
        stream_hash_finish(&p2_hash);
        if (p2_hash.bytes != l->document.hash.bytes ||
            p2_hash.h0 != l->document.hash.h0 ||
            p2_hash.h1 != l->document.hash.h1)
            ok = lean_fail(k, LEAN_FAULT, "export changed while reading");
    }
    free(bytes);
    return ok;
}
#undef FLIT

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
    free(l->scratch_ids);
    free(l->bytes);
}

LeanSource *lean_ndjson_open(LeanKernel *k, FILE *input, const LeanReceiver *receiver, bool forget) {
    Lines *l = calloc(1, sizeof *l);
    if (!l) return NULL;
    l->source = (LeanSource){.kernel=k, .input=input, .receiver=*receiver, .read=read_lines,
        .retain=retain_lines, .kept=lines_kept, .close=close_lines};
    if (append(k, &l->names, 0, receiver->anonymous) && append(k, &l->levels, 0, receiver->zero) && forget)
        (void)open_document(l, input);
    return &l->source;
}
