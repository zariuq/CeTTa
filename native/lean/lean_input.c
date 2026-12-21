/* A lean4export stream is an ordered graph, not a collection of claims.
 * Each record can refer only to previously published indices. A binder
 * names an earlier record, which plays no part in checking. */
#define _POSIX_C_SOURCE 200809L
#include "lean_history.h"
#include "lean_mm0.h"
#include "lean_json.h"
#include "record_index.h"
#include "eval.h"
#include "native_sha256.h"
#include "native/json_direct_v1.h"
#include "symbol.h"

#include <inttypes.h>
#include <pthread.h>
#include <string.h>
#include <time.h>

typedef struct {
    CettaRecordIndex ids;
    LeanTerm *terms;
    size_t capacity;
} InputTable;

typedef struct {
    InputTable names, levels, exprs;
    LeanKernel *kernel;
    LeanTerm attempted;
    uint64_t theorem_name;
    uint8_t pending_quot;
    bool meta, outside;
} Reader;

static bool bad(Reader *r) {
    return lean_fail(r->kernel, LEAN_REFUSE, "malformed export");
}

/* Lean has names with a zero character, names with numbers beyond 63
 * bits, and the empty name for a declaration. They are no mistake in the
 * document, but nothing here represents them. */
static bool unusual_name(Reader *r) {
    return lean_fail(r->kernel, LEAN_DECLINE, "unusual name");
}

/* An unsafe or partial declaration is no part of the logic. Lean checks an
 * export without them, and nothing here checks them either. So the document
 * goes on without this one: a declaration that uses it is wrong, and
 * otherwise the document stays unsettled. */
static bool unchecked(Reader *r, LeanTerm name) {
    LeanKernel *k = r->kernel;
    if (name == k->nat) k->skipped_literals |= 1u << L_NAT;
    if (name == k->string) k->skipped_literals |= 1u << L_STRING;
    if (name == k->byte_array) k->skipped_literals |= 1u << L_BYTES;
    if (!r->kernel->doubt) r->kernel->doubt = "unsafe or partial declaration";
    r->outside = true;
    return false;
}

static bool skipped(Reader *r) {
    bool skip = r->outside;
    r->outside = false;
    return skip && !r->kernel->status;
}

static bool fields(Reader *r, Atom *a, const char *allowed) {
    int valid = lean_json_fields(a, allowed);
    return valid > 0 || (valid < 0 ? bad(r) :
        lean_fail(r->kernel, LEAN_DECLINE, "unknown field"));
}

static bool append(Reader *r, InputTable *t, uint64_t id, LeanTerm x) {
    uint32_t position = t->ids.count;
    if (!lean_reserve(r->kernel, (void **)&t->terms, &t->capacity, (size_t)position+1,
                      sizeof(*t->terms))) return false;
    CettaGsltU32IndexInsertResultV1 status = cetta_record_append(&t->ids, id);
    if (status == CETTA_GSLT_U32_INDEX_DUPLICATE_V1) return bad(r);
    if (status != CETTA_GSLT_U32_INDEX_INSERTED_V1)
        return lean_fail(r->kernel, LEAN_RESOURCE, "export index");
    t->terms[position] = x;
    return true;
}

static LeanTerm prior(Reader *r, const InputTable *index, Atom *id) {
    uint64_t key;
    uint32_t at;
    if (!natural(id, &key) || !cetta_record_find(&index->ids, key, &at)) {
        lean_fail(r->kernel, LEAN_REFUSE, "unknown or forward reference");
        return 0;
    }
    if (!index->terms[at]) lean_fail(r->kernel, LEAN_FAULT, "released expression");
    return index->terms[at];
}

static LeanTerm name_at(Reader *r, Atom *v) { return prior(r, &r->names, v); }
static LeanTerm expr_at(Reader *r, Atom *v) { return prior(r, &r->exprs, v); }
static LeanTerm level_at(Reader *r, Atom *v) { return prior(r, &r->levels, v); }

static bool small_nat(Reader *r, Atom *a, uint32_t *out) {
    uint64_t n;
    if (!natural(a, &n) || n >= UINT32_MAX) return bad(r);
    *out = (uint32_t)n;
    return true;
}

static LeanTerm vector(Reader *r, Atom *v, const InputTable *index) {
    Atom *list = array(v);
    if (!list || list->expr.len > UINT32_MAX) { bad(r); return 0; }
    uint32_t n = (uint32_t)list->expr.len;
    if (!n) return r->kernel->nil;
    LeanTerm local[8], *items = n <= 8 ? local : malloc(n * sizeof(*items));
    if (!items) { lean_fail(r->kernel, LEAN_RESOURCE, "vector"); return 0; }
    for (uint32_t i = 0; i < n; ++i) items[i] = prior(r, index, list->expr.elems[i]);
    LeanTerm vec = lean_vector(r->kernel, items, n);
    if (items != local) free(items);
    return vec;
}

static LeanTerm read_name(Reader *r, Atom *a) {
    LeanKernel *k = r->kernel;
    Atom *s = field(a, "str");
    Atom *v = s ? s : field(a, "num");
    if (!fields(r, v, s ? "pre str" : "pre i")) return 0;
    LeanTerm pre = name_at(r, field(v, "pre"));
    if (!pre) return 0;
    Atom *component = field(v, s ? "str" : "i");
    bool large = false;
    if (s) {
        const char *label = string(component);
        if (label) return lean_suffix(k, pre, label);
        large = component && component->kind == ATOM_GROUNDED && component->ground.gkind == GV_STRING;
    } else {
        uint64_t i;
        if (natural(component, &i))
            return LEAN_NODE(k, L_NUMBER, pre, tc_integer(k->terms, (int64_t)i));
        large = component && component->kind == ATOM_GROUNDED && component->ground.gkind == GV_BIGINT &&
            atom_bigint_cstr(component)[0] != '-';
    }
    if (large) unusual_name(r);
    else bad(r);
    return 0;
}

static LeanTerm read_level(Reader *r, Atom *a) {
    LeanKernel *k = r->kernel;
    Atom *v = field(a, "param");
    if (v) {
        LeanTerm name = name_at(r, v);
        if (name == k->anonymous) { unusual_name(r); return 0; }
        return LEAN_NODE(k, L_PARAM, name);
    }
    if ((v = field(a, "succ"))) return succ(k, level_at(r, v));
    bool ordinary = field(a, "max") != NULL;
    v = array(field(a, ordinary ? "max" : "imax"));
    if (!v || v->expr.len != 2u) { bad(r); return 0; }
    return LEAN_NODE(k, ordinary ? L_MAX : L_IMAX,
        level_at(r, v->expr.elems[0]), level_at(r, v->expr.elems[1]));
}

/* The bytes of an array, each written as two lowercase hexadecimal digits. */
static LeanTerm read_bytes(Reader *r, Atom *v) {
    LeanKernel *k = r->kernel;
    if (v->kind != ATOM_GROUNDED || v->ground.gkind != GV_STRING || atom_string_len(v) % 2) { bad(r); return 0; }
    static const char digits[] = "0123456789abcdef";
    const char *s = v->ground.sval;
    size_t n = atom_string_len(v) / 2;
    char *bytes = malloc(n + 1);
    if (!bytes) { lean_fail(k, LEAN_RESOURCE, "byte array"); return 0; }
    LeanTerm out = 0;
    for (size_t i = 0; i < n; ++i) {
        const char *high = memchr(digits, s[2*i], 16), *low = memchr(digits, s[2*i+1], 16);
        if (!high || !low) { bad(r); goto done; }
        bytes[i] = (char)((high-digits) << 4 | (low-digits));
    }
    out = LEAN_NODE(k, L_BYTES, tc_string(k->terms, bytes, n));
done:
    free(bytes);
    return out;
}

static LeanTerm read_expr(Reader *r, Atom *a) {
    LeanKernel *k = r->kernel;
    Atom *v;
    uint32_t idx = 0;
    if ((v = field(a, "bvar"))) return small_nat(r, v, &idx) ? var(k, idx) : 0;
    if ((v = field(a, "sort"))) return sort(k, level_at(r, v));
    if ((v = field(a, "const"))) {
        if (!fields(r, v, "name us")) return 0;
        LeanTerm name = name_at(r, field(v, "name"));
        return constant(k, name, vector(r, field(v, "us"), &r->levels));
    }
    if ((v = field(a, "app"))) {
        if (!fields(r, v, "fn arg")) return 0;
        return app(k, expr_at(r, field(v, "fn")), expr_at(r, field(v, "arg")));
    }
    if ((v = field(a, "proj"))) {
        if (!fields(r, v, "typeName idx struct") || !small_nat(r, field(v, "idx"), &idx)) return 0;
        return projection(k, name_at(r, field(v, "typeName")), idx, expr_at(r, field(v, "struct")));
    }
    if ((v = field(a, "natVal"))) {
        const char *s = string(v);
        if (!s || !*s || s[strspn(s, "0123456789")]) { bad(r); return 0; }
        return LEAN_NODE(k, L_NAT, tc_number(k->terms, s, strlen(s)));
    }
    if ((v = field(a, "strVal"))) {
        if (v->kind != ATOM_GROUNDED || v->ground.gkind != GV_STRING) { bad(r); return 0; }
        return LEAN_NODE(k, L_STRING, tc_string(k->terms, v->ground.sval, atom_string_len(v)));
    }
    if ((v = field(a, "byteArrayVal"))) return read_bytes(r, v);
    bool let = field(a, "letE") != NULL;
    bool lambda = field(a, "lam") != NULL;
    v = field(a, let ? "letE" : lambda ? "lam" : "forallE");
    if (!fields(r, v, let ? "name type value body nondep" : "name type body binderInfo")) return 0;
    Atom *info = field(v, "binderInfo");
    bool nondep;
    if (let ? !boolean(field(v, "nondep"), &nondep) :
        (!is(info, "default") && !is(info, "implicit") && !is(info, "strictImplicit") &&
         !is(info, "instImplicit"))) { bad(r); return 0; }
    if (!name_at(r, field(v, "name"))) return 0;
    LeanTerm type = expr_at(r, field(v, "type")), b = expr_at(r, field(v, "body"));
    LeanTerm x = let ? expr_at(r, field(v, "value")) : 0;
    if (k->status) return 0;
    LeanTerm abstraction = bind_term(k, b);
    return let ? LEAN_NODE(k, L_LET, type, x, abstraction)
               : LEAN_NODE(k, lambda ? L_LAM : L_PI, type, abstraction);
}

static const struct { const char *key; unsigned feature; } declared[] = {
    {"isImpredicative", LEAN_IMPREDICATIVE}, {"isK", LEAN_K}, {"hasProjections", LEAN_PROJECTIONS},
    {"hasEta", LEAN_ETA}, {"hasLargeElim", LEAN_LARGE}
};

static bool declaration(Reader *r, LeanDecl *decl, LeanDeclKind kind, Atom *obj) {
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
    LeanKernel *k = r->kernel;
    /* A transitional export can use the old header with the new family
     * shape. Recognize it only before the very first declaration and
     * require the complete shape. A prefix cannot change its logic. */
    if (kind == LD_FAMILY) {
        size_t count = 0, required = sizeof declared / sizeof *declared;
        for (size_t i = 0; i < required; ++i) count += field(obj, declared[i].key) != NULL;
        if (count && (count != required || field(obj, "isReflexive"))) return bad(r);
        if (count && !k->version->declares_features) {
            if (k->count) return lean_fail(k, LEAN_REFUSE, "mixed inductive features");
            if (k->retain_equations) return lean_fail(k, LEAN_DECLINE, "receipt theory version");
            k->version = lean_version("3.2.0");
        } else if (!count && k->version->declares_features) {
            return lean_fail(k, LEAN_REFUSE, "missing inductive features");
        }
    }
    bool features = kind == LD_FAMILY && k->version->declares_features;
    if (!fields(r, obj, features ? "name levelParams type isUnsafe numParams numIndices numNested all ctors isRec "
                                   "isImpredicative isK hasProjections hasEta hasLargeElim" : keys[kind])) return false;
    *decl = (LeanDecl){.kind=kind, .name=name_at(r, field(obj, "name")),
        .params=vector(r, field(obj, "levelParams"), &r->names),
        .type=expr_at(r, field(obj, "type"))};
    if (k->status) return false;
    if (decl->name == k->anonymous) return unusual_name(r);
    if (!r->attempted) r->attempted = decl->name;
    for (uint32_t i = 0; i < width(k, decl->params); ++i) {
        LeanTerm u = part(k, decl->params, i);
        if (u == k->anonymous) return unusual_name(r);
        for (uint32_t j = 0; j < i; ++j)
            if (part(k, decl->params, j) == u) return bad(r);
    }
    if (kind == LD_QUOT) {
        const char *names[] = {"type", "ctor", "lift", "ind"};
        for (uint32_t i = 0; i < 4; ++i) {
            if (is(field(obj, "kind"), names[i])) { decl->ordinal = i; return true; }
        }
        return bad(r);
    }
    if (kind == LD_DEF) {
        Atom *safety = field(obj, "safety");
        if (is(safety, "unsafe") || is(safety, "partial")) return unchecked(r, decl->name);
        if (!is(safety, "safe")) return lean_fail(k, LEAN_DECLINE, "unknown definition safety");
        Atom *hints = field(obj, "hints");
        if (is(hints, "abbrev")) decl->height = LEAN_ABBREVIATION;
        else if (!is(hints, "opaque") &&
                 (!fields(r, hints, "regular") || !small_nat(r, field(hints, "regular"), &decl->height)))
            return bad(r);
    } else if (kind != LD_THM) {
        /* Some exporters leave the flag out of an opaque constant. */
        Atom *flag = field(obj, "isUnsafe");
        bool unsafe = false;
        if ((flag || kind != LD_OPAQUE) && !boolean(flag, &unsafe)) return bad(r);
        if (unsafe) return unchecked(r, decl->name);
    }
    if (kind == LD_AXIOM) return true;
    if (kind != LD_CTOR) decl->members = vector(r, field(obj, "all"), &r->names);
    if (kind <= LD_OPAQUE) {
        Atom *v = field(obj, "value");
        decl->value = expr_at(r, v);
        return !k->status;
    }
    if (!small_nat(r, field(obj, "numParams"), &decl->num_params)) return false;
    if (kind == LD_CTOR) {
        decl->family = name_at(r, field(obj, "induct"));
        return !k->status && small_nat(r, field(obj, "cidx"), &decl->ordinal) &&
               small_nat(r, field(obj, "numFields"), &decl->fields);
    }
    if (!small_nat(r, field(obj, "numIndices"), &decl->indices)) return false;
    if (kind == LD_FAMILY) {
        decl->ctors = vector(r, field(obj, "ctors"), &r->names);
        if (k->status || !small_nat(r, field(obj, "numNested"), &decl->nested) ||
            !boolean(field(obj, "isRec"), &decl->recursive)) return false;
        if (!features) return boolean(field(obj, "isReflexive"), &decl->reflexive);
        for (size_t i = 0; i < sizeof declared / sizeof *declared; ++i) {
            bool holds;
            if (!boolean(field(obj, declared[i].key), &holds)) return false;
            if (holds) decl->features |= declared[i].feature;
        }
        return true;
    }
    Atom *rules = array(field(obj, "rules"));
    if (!rules || rules->expr.len > UINT32_MAX || !boolean(field(obj, "k"), &decl->singleton) ||
        !small_nat(r, field(obj, "numMotives"), &decl->motives) ||
        !small_nat(r, field(obj, "numMinors"), &decl->minors))
        return bad(r);
    decl->rule_count = (uint32_t)rules->expr.len;
    if (decl->rule_count) {
        decl->rules = calloc(decl->rule_count, sizeof(*decl->rules));
        if (!decl->rules) return lean_fail(k, LEAN_RESOURCE, "recursor equations");
    }
    for (uint32_t i = 0; i < decl->rule_count; ++i) {
        Atom *row = rules->expr.elems[i];
        LeanEquation *eq = &decl->rules[i];
        if (!fields(r, row, "ctor nfields rhs") || !small_nat(r, field(row, "nfields"), &eq->fields))
            return false;
        eq->constructor = name_at(r, field(row, "ctor"));
        eq->value = expr_at(r, field(row, "rhs"));
    }
    return !k->status;
}

static bool read_block(Reader *r, const char *kind, Atom *value) {
    LeanDeclKind decl_kind;
    if (!strcmp(kind, "def")) decl_kind = LD_DEF;
    else if (!strcmp(kind, "thm")) decl_kind = LD_THM;
    else if (!strcmp(kind, "opaque")) decl_kind = LD_OPAQUE;
    else if (!strcmp(kind, "axiom")) decl_kind = LD_AXIOM;
    else if (!strcmp(kind, "quot")) decl_kind = LD_QUOT;
    else if (!strcmp(kind, "inductive")) decl_kind = LD_FAMILY;
    else return lean_fail(r->kernel, LEAN_DECLINE, "declaration kind");
    if (decl_kind != LD_FAMILY) {
        LeanDecl decl;
        LeanBlock block = {.decls=&decl, .size=1};
        if (!declaration(r, &decl, decl_kind, value)) return skipped(r);
        if (decl_kind == LD_THM && !natural(field(value, "name"), &r->theorem_name))
            return bad(r);
        /* Only the type record installs the quotient package. An earlier
         * descriptor can be checked now, but grants no new constants. */
        LeanKernel *k = r->kernel;
        if (decl_kind == LD_QUOT && decl.ordinal) {
            uint8_t bit = (uint8_t)(1u << decl.ordinal);
            if (r->pending_quot & bit) return lean_fail(k, LEAN_REFUSE, "duplicate quotient record");
            if (!lean_quotient_record(k, &decl)) return false;
            if (k->quot_seen) k->quot_seen |= bit;
            else r->pending_quot |= bit;
            return true;
        }
        if (!lean_admit(k, &block)) return false;
        if (decl_kind == LD_QUOT) {
            k->quot_seen |= r->pending_quot;
            r->pending_quot = 0;
        }
        return true;
    }
    if (!fields(r, value, "types ctors recs")) return false;
    Atom *parts[] = {array(field(value, "types")), array(field(value, "ctors")), array(field(value, "recs"))};
    size_t n = 0;
    for (size_t i = 0; i < 3; ++i) {
        if (!parts[i] || parts[i]->expr.len > UINT32_MAX - n) return bad(r);
        n += parts[i]->expr.len;
    }
    if (!parts[0]->expr.len || !parts[2]->expr.len) return bad(r);
    LeanBlock b = {.families=(uint32_t)parts[0]->expr.len, .constructors=(uint32_t)parts[1]->expr.len,
                   .recursors=(uint32_t)parts[2]->expr.len, .size=(uint32_t)n};
    b.decls = calloc(n, sizeof(*b.decls));
    if (!b.decls) return lean_fail(r->kernel, LEAN_RESOURCE, "block");
    uint32_t pos = 0;
    bool ok = true;
    for (uint32_t i = 0; ok && i < 3; ++i)
        for (uint32_t j = 0; ok && j < parts[i]->expr.len; ++j)
            ok = declaration(r, &b.decls[pos++], (LeanDeclKind)(LD_FAMILY+i), parts[i]->expr.elems[j]);
    ok = ok ? lean_admit(r->kernel, &b) : skipped(r);
    for (uint32_t i = 0; i < b.size; ++i) free(b.decls[i].rules);
    free(b.decls);
    return ok;
}

typedef struct { LeanTag tag; uint32_t id, left, right, name; } Compact;

/* Common export records have a fixed spelling apart from natural
 * indices. Match the entire line before touching either table. Other
 * member orders, escaped keys, whitespace and wide indices go through
 * the general JSON reader with all its original diagnostics. */
typedef struct { const uint8_t *at, *end; } CompactCursor;

static inline bool compact_literal(CompactCursor *c, const char *s, size_t n) {
    if ((size_t)(c->end - c->at) < n || memcmp(c->at, s, n)) return false;
    c->at += n;
    return true;
}

static inline bool compact_index(CompactCursor *c, uint32_t *id) {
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

static LeanTerm indexed(Reader *r, const InputTable *t, uint64_t key) {
    uint32_t at;
    if (!cetta_record_find(&t->ids, key, &at)) {
        lean_fail(r->kernel, LEAN_REFUSE, "unknown or forward reference");
        return 0;
    }
    if (!t->terms[at]) lean_fail(r->kernel, LEAN_FAULT, "released expression");
    return t->terms[at];
}

static bool compact_record(Reader *r, const Compact *item, size_t line) {
    LeanKernel *k = r->kernel;
    r->attempted = 0;
    k->line = line;
    if (!lean_tick(k)) return false;
    if (item->tag != L_APP && !indexed(r, &r->names, item->name)) return false;
    LeanTerm left = indexed(r, &r->exprs, item->left);
    LeanTerm right = indexed(r, &r->exprs, item->right);
    if (!left || !right) return false;
    LeanTerm result = item->tag == L_APP ? app(k, left, right) :
                      item->tag == L_LAM ? lam(k, left, right) : pi(k, left, right);
    return result && append(r, &r->exprs, item->id, result);
}

/* Leave auxiliary metadata opaque. Two compiler labels may not select
 * different interpretations of the same stream. A missing label uses
 * the original rules of its format. */
static const LeanVersion *header_version(Atom *meta) {
    const char *format = string(field(field(meta, "format"), "version"));
    const LeanVersion *selected = NULL;
    Atom *fields = body(meta, "JsonObject");
    if (!format || !fields) return NULL;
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
            selected = current;
        }
    }
    return selected ? selected : lean_version(format);
}

static bool consume(Reader *r, Atom *a, size_t line, const Compact *item) {
    if (!a) return compact_record(r, item, line);
    LeanKernel *k = r->kernel;
    r->attempted = 0;
    k->line = line;
    Atom *obj = body(a, "JsonObject");
    if (!obj || !obj->expr.len || obj->expr.len > 2 || !lean_tick(k)) return bad(r);
    if (!r->meta) {
        if (obj->expr.len != 1 || !field(a, "meta")) return bad(r);
        /* One history follows one version of the logic. */
        const LeanVersion *version = header_version(field(a, "meta"));
        if (!version || (k->count && version != k->version))
            return lean_fail(k, LEAN_DECLINE, "export version");
        if (k->retain_equations && version->declares_features)
            return lean_fail(k, LEAN_DECLINE, "receipt theory version");
        k->version = version;
        r->meta = true;
        return true;
    }
    if (obj->expr.len == 1) {
        Atom **kv = obj->expr.elems[0]->expr.elems;
        const char *kind = string(kv[1]);
        if (!kind || !strcmp(kind, "meta")) return bad(r);
        size_t before = k->count;
        if (!read_block(r, kind, kv[2]) || k->status) return bad(r);
        if (k->count > before) ++k->checked;
        return true;
    }
    uint64_t id;
    InputTable *table;
    LeanTerm result;
    if (natural(field(a, "in"), &id)) {
        table = &r->names;
        result = fields(r, a, "in str num") ? read_name(r, a) : 0;
    } else if (natural(field(a, "il"), &id)) {
        table = &r->levels;
        result = fields(r, a, "il param succ max imax") ? read_level(r, a) : 0;
    } else if (natural(field(a, "ie"), &id)) {
        table = &r->exprs;
        result = fields(r, a, k->version->has_byte_arrays
            ? "ie bvar sort const app lam forallE letE natVal strVal proj byteArrayVal"
            : "ie bvar sort const app lam forallE letE natVal strVal proj") ? read_expr(r, a) : 0;
    } else return bad(r);
    if (!result || k->status) return bad(r);
    return append(r, table, id, result);
}

/* A historical proof can be demanded by a later elimination. Mark
 * names mentioned by constant expressions, including occurrences in
 * other proofs. Name indices may alias. Propagate a fingerprint along
 * the prefix chain so a second spelling shares the same mark. A
 * collision retains extra bodies. If we cannot read the names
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
        if (!r->argument || !r->reference || r->reference > uses->size ||
            cetta_record_append(&uses->mentioned, uses->keys[r->reference-1]) ==
                CETTA_GSLT_U32_INDEX_RESOURCE_V1) uses->unknown = true;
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

static bool mentions_expression(const char *key, size_t n) {
    static const char *const keys[] = {"fn", "arg", "type", "body", "value", "struct", "rhs"};
    for (size_t i = 0; i < sizeof keys / sizeof *keys; ++i)
        if (strlen(keys[i]) == n && !memcmp(keys[i], key, n)) return true;
    return false;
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

static int after_space(FILE *f) {
    int c;
    do c = getc_unlocked(f); while (c == ' ' || c == '\t' || c == '\r');
    return c;
}

static bool look_ahead(Document *d, FILE *f) {
    /* The mandatory first record carries metadata only. Its auxiliary
     * fields can contain any JSON, including keys naming table entries.
     * Only the subsequent records allocate positions in those tables. */
    int c;
    do c = getc_unlocked(f); while (c != EOF && c != '\n');
    uint64_t first = 0, count = 0, block = 0;
    char key[8];
    size_t n = 0;
    NameRow row = {0};
    bool published = false;
    for (c = getc_unlocked(f); c != EOF;) {
        if (c == '"') {
            bool escaped = false;
            n = 0;
            while ((c = getc_unlocked(f)) != EOF && c != '"') {
                if (n < sizeof key) key[n++] = (char)c;
                if (c == '\\') { escaped = true; getc_unlocked(f); }
            }
            c = after_space(f);
            if (c != ':') continue;
            if (escaped) return false;
            published |= n == 2 && key[0] == 'i' && strchr("nle", key[1]);
            c = after_space(f);
            bool own = n == 2 && !memcmp(key, "ie", 2);
            bool expression = own || mentions_expression(key, n);
            if (!d->uses.unknown && !expression) {
                if (n == 5 && !memcmp(key, "const", 5)) row.constant = true;
                if (n == 3 && !memcmp(key, "str", 3) && c == '"') {
                    if (row.component) d->uses.unknown = true;
                    row.component = true;
                    row.part = UINT64_C(14695981039346656037);
                    while ((c = getc_unlocked(f)) != EOF && c != '"') {
                        if (c == '\\') {
                            c = getc_unlocked(f);
                            if (c == 'u') {
                                char digits[5] = {0};
                                for (unsigned j = 0; j < 4; ++j) digits[j] = (char)getc_unlocked(f);
                                char *end;
                                c = (int)strtoul(digits, &end, 16);
                                if (end != digits+4) return false;
                            } else if (c != '/' && c != '"' && c != '\\') continue;
                        }
                        /* Fingerprint only the printable ASCII subsequence.
                         * The same name can use raw UTF-8 or Unicode
                         * escapes. Neither spelling can lose a use. */
                        if (c >= 32 && c < 127)
                            row.part = (row.part ^ (unsigned)c) * UINT64_C(1099511628211);
                    }
                    c = getc_unlocked(f);
                    continue;
                }
                if (c < '0' || c > '9') continue;
                if (!((n == 2 && !memcmp(key, "in", 2)) ||
                      (n == 3 && !memcmp(key, "pre", 3)) ||
                      (n == 1 && key[0]=='i') || (n == 4 && !memcmp(key, "name", 4))))
                    continue;
            } else if (!expression) continue;
            uint64_t id = 0;
            if (c < '0' || c > '9') return false;
            for (; c >= '0' && c <= '9'; c = getc_unlocked(f)) {
                if (id > (UINT64_MAX - (unsigned)(c-'0')) / 10) return false;
                id = 10*id + (unsigned)(c-'0');
            }
            if (c != ',' && c != '}' && c != ' ' && c != '\t' && c != '\r') return false;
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
                if (!count) first = id;
                if (id != first + count++) return false;
            } else if (id >= first && id - first < block && !mark(d, (size_t)(id - first))) return false;
        } else {
            if (c == '\n') {
                if (!published) block = count;
                register_use(&d->uses, &row);
                row = (NameRow){0};
                published = false;
            }
            c = getc_unlocked(f);
        }
    }
    register_use(&d->uses, &row);
    return !ferror(f);
}

static void open_document(Document *d, FILE *input) {
    *d = (Document){0};
    off_t start = ftello(input);
    if (start < 0 || fseeko(input, start, SEEK_SET)) return;
    d->known = look_ahead(d, input);
    clearerr(input);
    if (fseeko(input, start, SEEK_SET)) d->known = false;
}

static bool needed(const Document *d, size_t at) {
    return !d->known || (at / 64 < d->words && (d->later[at / 64] >> (at % 64) & 1));
}

/* Forget the expressions of a checked declaration that nothing mentions
 * again. A term survives as long as another one or the history holds it. */
static void release(InputTable *exprs, const Document *d, uint32_t from) {
    for (uint32_t i = from; i < exprs->ids.count; ++i)
        if (!needed(d, i)) exprs->terms[i] = 0;
}

typedef struct {
    Reader reader[2];
    Compact compact;
    LeanHistory *history;
    LeanReceipts *receipts;
    LeanReadStats *stats;
    Document document;
    size_t published[3], declared;
    CettaNativeSha256 digest;
    /* What is settled, once a declaration is in doubt. */
    struct { const char *reason; LeanTerm attempted; size_t line, count, checked, roots; uint8_t quot; } doubt;
} Stream;

enum { LEAN_HEADROOM = 1 << 24 };

/* Collection runs only after a complete declaration. The tables hold
 * every term that the input can still refer to. Declaration records and any
 * saved arithmetic derivations can also own terms created by checking. */
static bool retain(TcRetainer *r, LeanTerm x) {
    return !x || tc_retain_term(r, x);
}

static bool retain_law(TcRetainer *r, const LeanGraph *g) {
    for (size_t i = 0; i < g->size; ++i) {
        const LeanStep *s = &g->nodes[i];
        if (!retain(r, s->context) || !retain(r, s->a) || !retain(r, s->b)) return false;
    }
    /* Both halves of a key are terms. A blocked comparison also
     * records a term as its value, where the others name proofs. */
    const TcTermMemo *tables[] = {&g->inferred, &g->weak, &g->compared, &g->head, &g->blocked};
    for (size_t i = 0; i < sizeof tables / sizeof *tables; ++i) {
        const TcTermMemo *t = tables[i];
        for (size_t j = 0; j < t->capacity; ++j) {
            TcTermEntry e = t->slots[j];
            if (e.value && (!retain(r, (LeanTerm)(e.key >> 32)) || !retain(r, (LeanTerm)e.key)))
                return false;
            if (t == &g->blocked && !retain(r, e.value)) return false;
        }
    }
    return true;
}

static bool retain_stream(TcRetainer *r, const void *context) {
    const Stream *s = context;
    const LeanKernel *k = s->history->kernels;
    /* Paired readers share term identifiers. Spellings have a separate
     * occurrence store and do not belong in the semantic root set. */
    const Reader *reader = s->reader;
    const InputTable *tables[] = {&reader->names, &reader->levels, &reader->exprs};
    for (size_t i = 0; i < sizeof tables / sizeof *tables; ++i) {
        const InputTable *t = tables[i];
        if (s->published[i] > t->ids.count) return false;
        for (size_t j = s->published[i]; j < t->ids.count; ++j)
            if (!retain(r, t->terms[j])) return false;
    }
    bool store = k->retain_history && !s->receipts && !k->trace &&
                 k->version->reveals_theorems && !k->doubt;
    if (s->declared > k->count) return false;
    for (size_t i = s->declared; i < k->count; ++i) {
        const LeanDecl *d = k->decls + i;
        LeanTerm value = store && d->kind == LD_THM ? 0 : d->value;
        const LeanTerm fields[] = {d->name, d->params, d->type, value, d->family, d->members,
            d->ctors, d->field_levels, d->field_uses, d->level, d->radix, d->lookup.constructor};
        for (size_t j = 0; j < sizeof fields / sizeof *fields; ++j)
            if (!retain(r, fields[j])) return false;
        for (uint32_t j = 0; j < d->rule_count; ++j)
            if (!retain(r, d->rules[j].constructor) || !retain(r, d->rules[j].value) ||
                !retain(r, d->rules[j].lhs) || !retain(r, d->rules[j].type)) return false;
    }
    /* The reader, definitions, recursors and all other ordinary
     * owners have retained their complete graphs. Only a theorem's
     * remaining, private expressions are eligible for storage. */
    if (store) {
        for (size_t i = s->declared; i < k->count; ++i) {
            LeanDecl *d = k->decls + i;
            if (d->kind == LD_THM && d->value && !tc_retain_stored(r, d->value, &d->stored))
                return false;
        }
    }
    if (s->receipts) {
        for (size_t i = 0; i < NAT_OPS; ++i)
            if (!retain_law(r, &s->receipts->laws[i].graph)) return false;
    }
    return true;
}

static bool collect_stream(Stream *s) {
    LeanHistory *h = s->history;
    LeanKernel *k = h->kernels;
    size_t live = tc_terms_live(k->terms);
    if (live < h->collect_at) return true;
    if (s->stats && live > s->stats->peak_terms) s->stats->peak_terms = live;
    for (size_t i = 0; i < h->engines; ++i) {
        lean_release_scratch(k+i);
        tc_binder_forget_recycled(k[i].binder);
    }
    if (s->receipts) {
        free(s->receipts->expanded.slots);
        s->receipts->expanded = (TcTermMemo){0};
    }
    /* Each release only visits the current declaration. After that
     * boundary the document's earlier roots cannot change. Rollback
     * happens after the last collection of the checking stream. */
    bool ok;
    if (h->prefix || (k->retain_history && !s->receipts)) {
        ok = tc_terms_collect_append(k->terms, h->pinned, retain_stream, s, &h->prefix);
        if (ok) {
            for (size_t i = s->declared; i < k->count; ++i)
                if (k->decls[i].stored) k->decls[i].value = 0;
            s->published[0] = s->reader[0].names.ids.count;
            s->published[1] = s->reader[0].levels.ids.count;
            s->published[2] = s->reader[0].exprs.ids.count;
            s->declared = k->count;
        }
    } else ok = tc_terms_collect_from(k->terms, h->pinned, retain_stream, s);
    if (ok && s->stats) ++s->stats->collections;
    /* Allow twice the live terms again while they are few. Bounding the
     * allowance keeps the peak near the size of a large library. */
    live = tc_terms_live(k->terms);
    size_t stored = tc_stored_count(h->prefix);
    size_t total = stored < LEAN_HEADROOM ? live + stored : LEAN_HEADROOM;
    h->collect_at = live + (total < LEAN_HEADROOM / 2 ? 2 * total : LEAN_HEADROOM) + 262144;
    return ok || lean_fail(k, LEAN_RESOURCE, "collecting term store");
}

/* Two engines have separate histories, memo tables, budgets and proof
 * graphs. The immutable term store is shared, so the comparison below
 * is exact even when the two graphs have different numbers of nodes. */
static bool same_declaration(const LeanDecl *a, const LeanDecl *b) {
    if (a->kind != b->kind || a->name != b->name || a->params != b->params ||
        a->type != b->type || a->value != b->value || a->family != b->family ||
        a->members != b->members || a->ctors != b->ctors || a->field_levels != b->field_levels || a->field_uses != b->field_uses ||
        a->level != b->level || a->features != b->features || a->num_params != b->num_params ||
        a->indices != b->indices || a->fields != b->fields || a->ordinal != b->ordinal ||
        a->nested != b->nested || a->motives != b->motives || a->minors != b->minors ||
        a->recursive != b->recursive || a->reflexive != b->reflexive ||
        a->singleton != b->singleton || a->arithmetic != b->arithmetic || a->radix != b->radix ||
        a->lookup.constructor != b->lookup.constructor || a->lookup.arity != b->lookup.arity ||
        a->height != b->height || a->rule_count != b->rule_count) return false;
    for (uint32_t j = 0; j < a->rule_count; ++j)
        if (a->rules[j].constructor != b->rules[j].constructor ||
            a->rules[j].value != b->rules[j].value || a->rules[j].fields != b->rules[j].fields ||
            a->rules[j].lhs != b->rules[j].lhs || a->rules[j].type != b->rules[j].type)
            return false;
    return true;
}

static bool check_line(Stream *s, Atom *value, size_t line) {
    LeanKernel *a = s->reader[0].kernel;
    size_t before = a->count, checked = a->checked;
    bool ok = consume(&s->reader[0], value, line, &s->compact);
    if (s->history->engines == 1) return ok;
    LeanKernel *b = s->reader[1].kernel;
    bool other = consume(&s->reader[1], value, line, &s->compact);
    if (a->status == LEAN_RESOURCE || b->status == LEAN_RESOURCE) {
        cetta_check_uncovered(CETTA_CHECK_KERNEL_LEAN, CETTA_CHECK_POINT_KERNEL_LEAN_DECL,
                              CETTA_CHECK_CAUSE_RESOURCE);
        a->status = LEAN_RESOURCE;
        if (b->status == LEAN_RESOURCE) a->reason = b->reason;
        return false;
    }
    bool same = ok == other && a->status == b->status && a->count == b->count &&
        a->checked == b->checked && a->quot_seen == b->quot_seen && a->version == b->version &&
        s->reader[0].pending_quot == s->reader[1].pending_quot;
    for (size_t i = before; same && i < a->count; ++i)
        same = same_declaration(a->decls+i, b->decls+i);
    if (!same) {
        cetta_check_disagree(CETTA_CHECK_KERNEL_LEAN, CETTA_CHECK_POINT_KERNEL_LEAN_DECL);
        a->status = LEAN_FAULT;
        a->reason = "declaration disagreement";
        return false;
    }
    if (!ok || a->checked != checked)
        cetta_check_agree(CETTA_CHECK_KERNEL_LEAN, CETTA_CHECK_POINT_KERNEL_LEAN_DECL);
    return ok;
}

/* A declaration becomes visible only after all requested consumers
 * agree. Retain the earlier prefix if processing this block fails. */
static bool read_line(void *context, Atom *value, size_t line) {
    Stream *s = context;
    LeanHistory *h = s->history;
    LeanKernel *k = h->kernels;
    size_t before = k->count, checked = k->checked;
    uint8_t quot = k->quot_seen;
    uint64_t work = k->work, proofs = k->proofs;
    if (check_line(s, value, line)) {
        const char *doubt = k->doubt || h->engines == 1 ? k->doubt : k[1].doubt;
        if (doubt && !s->doubt.reason) {
            s->doubt.reason = doubt;
            s->doubt.attempted = s->reader[0].attempted;
            s->doubt.line = line;
            s->doubt.count = before;
            s->doubt.checked = checked;
            s->doubt.roots = h->size;
            s->doubt.quot = quot;
        }
        if (k->checked == checked) return true;
        if (lean_reserve(k, (void **)&h->roots, &h->capacity, h->size+1, sizeof(*h->roots)) &&
            (!s->receipts || lean_receipts_block(s->receipts, k, before))) {
            h->roots[h->size++] = s->reader[0].attempted;
            if (s->stats) {
                if (k->work - work > s->stats->max_work) {
                    s->stats->max_work = k->work - work;
                    s->stats->max_work_line = line;
                    s->stats->max_work_name = s->reader[0].attempted;
                }
                if (k->proofs - proofs > s->stats->max_proofs) {
                    s->stats->max_proofs = k->proofs - proofs;
                    s->stats->max_proofs_line = line;
                }
            }
            for (size_t i = 0; i < h->engines; ++i) {
                if (h->per_declaration) k[i].remaining = h->budget;
                release(&s->reader[i].exprs, &s->document, s->document.first);
                /* A fixed checking stream can forget a proof only if
                 * its body is invisible or it is never referenced. */
                for (size_t j = before; h->checking && j < k[i].count; ++j) {
                    LeanDecl *entry = k[i].decls + j;
                    if (entry->kind == LD_OPAQUE || (entry->kind == LD_THM &&
                        (!k[i].version->reveals_theorems ||
                         (s->document.known && !may_demand(&s->document.uses, s->reader[i].theorem_name)))))
                        entry->value = 0;
                }
            }
            s->document.first = s->reader[0].exprs.ids.count;
            return collect_stream(s);
        }
    }
    h->attempted = s->reader[0].attempted;
    for (size_t i = 0; i < h->engines; ++i) {
        lean_restore(&k[i], before, quot);
        k[i].checked = checked;
    }
    return lean_fail(k, LEAN_FAULT, "incomplete declaration");
}

static bool compact_line(void *context, const uint8_t *bytes, size_t n, size_t line,
                         bool *handled) {
    Stream *s = context;
    if (!s->reader[0].meta || n < 20u) return true;
    CompactCursor c = {bytes, bytes + n};
    Compact row = {0};
#define LITERAL(text) compact_literal(&c, text, sizeof(text) - 1)
    if (LITERAL("{\"app\":{\"arg\":")) {
        row.tag = L_APP;
        if (!compact_index(&c, &row.right) || !LITERAL(",\"fn\":") ||
            !compact_index(&c, &row.left) || !LITERAL("},\"ie\":") ||
            !compact_index(&c, &row.id) || !LITERAL("}")) return true;
    } else {
        if (LITERAL("{\"ie\":")) {
            row.tag = L_LAM;
            if (!compact_index(&c, &row.id) || !LITERAL(",\"lam\":{")) return true;
        } else if (LITERAL("{\"forallE\":{")) row.tag = L_PI;
        else return true;
        if (!LITERAL("\"binderInfo\":\"") ||
            !(LITERAL("default") || LITERAL("implicit") || LITERAL("strictImplicit") ||
              LITERAL("instImplicit")) || !LITERAL("\",\"body\":") ||
            !compact_index(&c, &row.right) || !LITERAL(",\"name\":") ||
            !compact_index(&c, &row.name) || !LITERAL(",\"type\":") ||
            !compact_index(&c, &row.left) || !LITERAL("}")) return true;
        if (row.tag == L_PI && (!LITERAL(",\"ie\":") || !compact_index(&c, &row.id)))
            return true;
        if (!LITERAL("}")) return true;
    }
#undef LITERAL
    if (c.at != c.end) return true;
    *handled = true;
    s->compact = row;
    return read_line(s, NULL, line);
}

/* Nothing from the first doubt on stays. A refutation found after it
 * stands, and otherwise the doubt is the verdict. */
static void resolve(Stream *s) {
    LeanHistory *h = s->history;
    if (!s->doubt.reason) return;
    for (size_t i = 0; i < h->engines; ++i) {
        lean_restore(&h->kernels[i], s->doubt.count, s->doubt.quot);
        h->kernels[i].checked = s->doubt.checked;
    }
    h->size = s->doubt.roots;
    if (h->kernels->status) return;
    h->attempted = s->doubt.attempted;
    h->kernels->line = s->doubt.line;
    lean_fail(h->kernels, LEAN_DECLINE, s->doubt.reason);
}

static void hash_line(void *context, const uint8_t *bytes, size_t n) {
    Stream *s = context;
    cetta_native_sha256_update(&s->digest, bytes, n);
}

static void reader_free(Reader *r) {
    InputTable *tables[] = {&r->names, &r->levels, &r->exprs};
    for (size_t i = 0; i < sizeof tables / sizeof *tables; ++i) {
        cetta_record_index_free(&tables[i]->ids);
        free(tables[i]->terms);
    }
}

bool lean_history_open(LeanHistory *h, const CettaLeanCliOpts *opts, CettaProofEngines engines) {
    *h = (LeanHistory){.budget=opts->max_steps, .per_declaration=opts->per_declaration};
    for (size_t i = 0; i < (engines.compare ? 2u : 1u); ++i) {
        LeanKernel *k = &h->kernels[h->engines++];
        if (!lean_init_shared(k, opts, i ? engines.compare : engines.primary,
                              i ? h->kernels[0].terms : NULL)) {
            if (i) lean_fail(h->kernels, k->status, k->reason);
            return false;
        }
    }
    h->pinned = tc_terms_extent(h->kernels[0].terms);
    h->collect_at = 262144;
    return true;
}

void lean_history_close(LeanHistory *h) {
    tc_root_prefix_free(h->prefix);
    while (h->engines) lean_destroy(&h->kernels[--h->engines]);
    free(h->roots);
    *h = (LeanHistory){0};
}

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

LeanVerdict lean_history_read(LeanHistory *h, FILE *input, const CettaLeanCliOpts *opts) {
    struct timespec begin = {0}, end = {0};
    clock_gettime(CLOCK_MONOTONIC, &begin);
    h->stats = (LeanReadStats){0};
    Stream s = {.history=h, .stats=opts->statistics ? &h->stats : NULL};
    LeanKernel *k = h->kernels;
    h->start = h->size;
    h->digest[0] = 0;
    h->attempted = 0;
    CettaEvalCStackBoundary stack;
    eval_c_stack_boundary_capture(&stack);
    for (size_t i = 0; i < h->engines; ++i) {
        LeanKernel *current = k+i;
        current->stack_anchor = stack.anchor;
        current->stack_budget = h->stack ? h->stack - (h->stack >> 4) : stack.budget_bytes;
        current->remaining = h->budget;
        current->retain_equations = opts->emit_mmb || opts->check_mmb;
        /* An explicit work allowance observes the original step boundaries. */
        current->group_products = h->per_declaration && !current->program.terms;
        current->retain_history = current->group_products && h->checking && h->engines == 1 &&
            !opts->explain && !current->retain_equations;
        current->work = current->proofs = 0;
        current->line = current->checked = 0;
        current->status = LEAN_ACCEPT;
        current->reason = NULL;
        current->conflict = 0;
        current->limit = LEAN_NO_LIMIT;
        current->document = true;
        current->doubt = NULL;
        current->skipped_literals = 0;
        Reader *r = &s.reader[i];
        r->kernel = current;
        if (!append(r, &r->names, 0, current->anonymous) ||
            !append(r, &r->levels, 0, current->zero)) {
            if (i) lean_fail(k, current->status, current->reason);
            break;
        }
    }
    if (!k->status) open_document(&s.document, input);
    LeanReceipts receipts = {0};
    if (!k->status && (opts->emit_mmb || opts->check_mmb)) {
        if (h->size) lean_fail(k, LEAN_DECLINE, "receipt needs the full export");
        else {
            s.receipts = &receipts;
            lean_receipts_open(&receipts, k, opts->check_mmb != NULL);
        }
    }
    if (!k->status) {
        size_t failed = 0;
        CettaJsonRuntimeV1Status status;
        if (opts->explain) cetta_native_sha256_init(&s.digest);
        if (!cetta_json_direct_v1_scan_typed_lines(input, true, false, 0, false, compact_line, read_line,
                                             opts->explain ? hash_line : NULL, &s,
                                             &failed, &status, NULL, 0)) {
            k->line = failed;
            if (!k->status) input_error(k, status);
        } else if (opts->explain) cetta_native_sha256_finish_hex(&s.digest, h->digest);
    }
    if (!k->status && s.reader[0].pending_quot) {
        h->attempted = k->quot[0];
        lean_fail(k, LEAN_REFUSE, "missing Quot declaration");
    }
    resolve(&s);
    if (!k->checked) lean_fail(k, LEAN_DECLINE, "empty export");
    if (!k->status && opts->root_name && *opts->root_name && !lean_history_root(h, opts->root_name))
        lean_fail(k, LEAN_FAULT, "requested root absent");
    if (s.receipts) {
        if (!k->status) lean_receipts_finish(&receipts, k, opts);
        lean_receipts_close(&receipts);
    }
    for (size_t i = 0; i < h->engines; ++i) reader_free(&s.reader[i]);
    free(s.document.later);
    free(s.document.uses.keys);
    cetta_record_index_free(&s.document.uses.mentioned);
    /* The live term count grows monotonically between collections. */
    if (s.stats && tc_terms_live(k->terms) > s.stats->peak_terms)
        s.stats->peak_terms = tc_terms_live(k->terms);
    clock_gettime(CLOCK_MONOTONIC, &end);
    h->elapsed_ms = 1000.0*(end.tv_sec-begin.tv_sec) + 1e-6*(end.tv_nsec-begin.tv_nsec);
    h->total_work += k->work;
    return k->status;
}

static int check_export(const char *path, const CettaLeanCliOpts *opts, CettaProofEngines engines, size_t stack) {
    SymbolTable symbols;
    SymbolTable *prior_symbols = g_symbols;
    if (!prior_symbols) {
        symbol_table_init(&symbols);
        symbol_table_init_builtins(&symbols, &g_builtin_syms);
        g_symbols = &symbols;
    }
    LeanHistory h;
    LeanKernel *k = h.kernels;
    if (lean_history_open(&h, opts, engines)) {
        k->receipt_log = stderr;
        h.stack = stack;
        h.checking = !opts->explain && !opts->emit_mmb && !opts->check_mmb;
        FILE *input = !strcmp(path, "-") ? stdin : fopen(path, "rb");
        if (!input) lean_fail(k, LEAN_FAULT, "cannot open export");
        else if (input == stdin && opts->check_mmb && !strcmp(opts->check_mmb, "-"))
            lean_fail(k, LEAN_FAULT, "export and proof require separate inputs");
        else {
            lean_history_read(&h, input, opts);
            if (input != stdin) fclose(input);
        }
    }
    const char *verdict[] = {"accepted", "refused", "declined", "error", "resource"};
    const char *engine = cetta_proof_engine_name(k->engine);
    LeanVerdict status = k->status;
    if (opts->explain) {
        char *json = lean_history_explain(&h, opts->root_name, true, &status);
        if (json) { puts(json); free(json); }
    } else if (k->status)
        fprintf(stderr, "(lean:%s \"line %zu: %s\")\n", verdict[k->status], k->line, k->reason);
    else if (!opts->no_results) {
        if (opts->count_only) printf("%zu\n", k->checked);
        else printf("(lean:accepted %zu %" PRIu64 " \"%s\")\n", k->checked, k->proofs, engine);
    }
    if (opts->statistics) lean_history_print_stats(stderr, &h);
    lean_history_close(&h);
    if (!prior_symbols) {
        g_symbols = NULL;
        symbol_table_free(&symbols);
    }
    return fflush(stdout) || ferror(stdout) ? LEAN_FAULT : status;
}

/* Comparison and evaluation recurse as deeply as the terms nest. Give a
 * whole document a thread whose stack leaves room for that. Only pages
 * that are touched take up memory. */
typedef struct {
    const char *path;
    const CettaLeanCliOpts *opts;
    CettaProofEngines engines;
    SymbolTable *symbols;
    size_t stack;
    int status;
} Check;

static void *check_thread(void *context) {
    Check *c = context;
    g_symbols = c->symbols;
    c->status = check_export(c->path, c->opts, c->engines, c->stack);
    return NULL;
}

int cetta_lean_check_export(const char *path, const CettaLeanCliOpts *opts, CettaProofEngines engines) {
    Check check = {.path=path, .opts=opts, .engines=engines, .symbols=g_symbols};
    for (size_t size = (size_t)1 << 30; size >= (size_t)1 << 26; size >>= 2) {
        pthread_attr_t attr;
        pthread_t thread;
        if (pthread_attr_init(&attr)) break;
        check.stack = size;
        bool started = !pthread_attr_setstacksize(&attr, size) &&
                       !pthread_create(&thread, &attr, check_thread, &check);
        pthread_attr_destroy(&attr);
        if (started) {
            pthread_join(thread, NULL);
            return check.status;
        }
    }
    return check_export(path, opts, engines, 0);
}
