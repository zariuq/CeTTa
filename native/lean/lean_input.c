/* A lean4export stream is an ordered graph, not a collection of claims.
 * Each record can refer only to previously published indices. Source
 * spellings stay with occurrences and never determine alpha equality. */
#define _POSIX_C_SOURCE 200809L
#include "lean_history.h"
#include "lean_mm0.h"
#include "lean_json.h"
#include "record_index.h"
#include "eval.h"
#include "native_sha256.h"
#include "native/json_direct_v1.h"
#include "native/tcalc/reference/tcalc_binder_name.h"
#include "symbol.h"

#include <inttypes.h>
#include <string.h>
#include <time.h>

typedef struct { LeanTerm term; TcSpelling spelling; } Entry;
typedef struct {
    CettaRecordIndex ids;
    Entry *entries;
    size_t capacity;
} InputTable;

typedef struct {
    InputTable names, levels, exprs;
    LeanKernel *kernel;
    LeanTerm attempted;
    uint8_t pending_quot;
    bool meta;
} Reader;

static bool bad(Reader *r) {
    return lean_fail(r->kernel, LEAN_REFUSE, "malformed export");
}

static bool fields(Reader *r, Atom *a, const char *allowed) {
    int valid = lean_json_fields(a, allowed);
    return valid > 0 || (valid < 0 ? bad(r) :
        lean_fail(r->kernel, LEAN_DECLINE, "unknown field"));
}

static bool append(Reader *r, InputTable *t, uint64_t id, LeanTerm x, TcSpelling label) {
    uint32_t position = t->ids.count;
    if (!lean_reserve(r->kernel, (void **)&t->entries, &t->capacity, (size_t)position+1,
                      sizeof(*t->entries))) return false;
    CettaGsltU32IndexInsertResultV1 status = cetta_record_append(&t->ids, id);
    if (status == CETTA_GSLT_U32_INDEX_DUPLICATE_V1) return bad(r);
    if (status != CETTA_GSLT_U32_INDEX_INSERTED_V1)
        return lean_fail(r->kernel, LEAN_RESOURCE, "export index");
    t->entries[position] = (Entry){x, label};
    return true;
}

static LeanTerm prior(Reader *r, const InputTable *index, Atom *id) {
    uint64_t key;
    uint32_t at;
    LeanTerm value = natural(id, &key) && cetta_record_find(&index->ids, key, &at)
                     ? index->entries[at].term : 0;
    if (!value) lean_fail(r->kernel, LEAN_REFUSE, "unknown or forward reference");
    return value;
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
    if (s) {
        const char *label = string(field(v, "str"));
        if (label) return lean_suffix(k, pre, label);
    } else {
        uint64_t i;
        if (natural(field(v, "i"), &i))
            return LEAN_NODE(k, L_NUMBER, pre, tc_integer(k->terms, (int64_t)i));
    }
    bad(r);
    return 0;
}

static LeanTerm read_level(Reader *r, Atom *a) {
    LeanKernel *k = r->kernel;
    Atom *v = field(a, "param");
    if (v) {
        LeanTerm name = name_at(r, v);
        if (name == k->anonymous) { bad(r); return 0; }
        return LEAN_NODE(k, L_PARAM, name);
    }
    if ((v = field(a, "succ"))) return succ(k, level_at(r, v));
    bool ordinary = field(a, "max") != NULL;
    v = array(field(a, ordinary ? "max" : "imax"));
    if (!v || v->expr.len != 2u) { bad(r); return 0; }
    return LEAN_NODE(k, ordinary ? L_MAX : L_IMAX,
        level_at(r, v->expr.elems[0]), level_at(r, v->expr.elems[1]));
}

static TcSpelling spelling(Reader *r, Atom *a) {
    uint64_t key;
    uint32_t at;
    return natural(a, &key) && cetta_record_find(&r->exprs.ids, key, &at)
           ? r->exprs.entries[at].spelling : 0;
}

static TcSpelling binding_spelling(Reader *r, LeanTerm abstraction, LeanTerm name, Atom *body_id) {
    LeanKernel *k = r->kernel;
    TcSpelling kids[] = {0, spelling(r, body_id)};
    if (tag(k, name) != L_NAME)
        return tc_spell(k->terms, abstraction, "v.", 2, kids, 2);
    size_t n;
    const char *s = tc_bytes(k->terms, second(k, name), &n);
    char *label = malloc(n+1);
    if (!label) { lean_fail(k, LEAN_RESOURCE, "binder name"); return 0; }
    memcpy(label, s, n);
    label[n] = '.';
    bool valid = tr_binder_head(label, n+1);
    TcSpelling out = tc_spell(k->terms, abstraction, valid ? label : "v.", valid ? n+1 : 2, kids, 2);
    free(label);
    return out;
}

static LeanTerm read_expr(Reader *r, Atom *a, TcSpelling *display) {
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
        Atom *f = field(v, "fn"), *x = field(v, "arg");
        LeanTerm t = app(k, expr_at(r, f), expr_at(r, x));
        TcSpelling kids[] = {0, spelling(r, f), spelling(r, x)};
        if (t && (kids[1] || kids[2])) *display = tc_spell(k->terms, t, NULL, 0, kids, 3);
        return t;
    }
    if ((v = field(a, "proj"))) {
        if (!fields(r, v, "typeName idx struct") || !small_nat(r, field(v, "idx"), &idx)) return 0;
        Atom *obj = field(v, "struct");
        LeanTerm t = projection(k, name_at(r, field(v, "typeName")), idx, expr_at(r, obj));
        TcSpelling kids[] = {0, 0, 0, spelling(r, obj)};
        if (t && kids[3]) *display = tc_spell(k->terms, t, NULL, 0, kids, 4);
        return t;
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
    bool let = field(a, "letE") != NULL;
    bool lambda = field(a, "lam") != NULL;
    v = field(a, let ? "letE" : lambda ? "lam" : "forallE");
    if (!fields(r, v, let ? "name type value body nondep" : "name type body binderInfo")) return 0;
    Atom *info = field(v, "binderInfo");
    bool nondep;
    if (let ? !boolean(field(v, "nondep"), &nondep) :
        (!is(info, "default") && !is(info, "implicit") && !is(info, "strictImplicit") &&
         !is(info, "instImplicit"))) { bad(r); return 0; }
    Atom *ty = field(v, "type"), *bod = field(v, "body"), *val = field(v, "value");
    LeanTerm name = name_at(r, field(v, "name"));
    LeanTerm type = expr_at(r, ty), b = expr_at(r, bod), x = let ? expr_at(r, val) : 0;
    if (k->status) return 0;
    LeanTerm abstraction = bind_term(k, b);
    LeanTerm t = let ? LEAN_NODE(k, L_LET, type, x, abstraction)
                     : LEAN_NODE(k, lambda ? L_LAM : L_PI, type, abstraction);
    TcSpelling bs = binding_spelling(r, abstraction, name, bod);
    TcSpelling kids[] = {0, spelling(r, ty), let ? spelling(r, val) : bs, bs};
    if (t) *display = tc_spell(k->terms, t, NULL, 0, kids, let ? 4 : 3);
    return t;
}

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
    if (!fields(r, obj, keys[kind])) return false;
    *decl = (LeanDecl){.kind=kind, .name=name_at(r, field(obj, "name")),
        .params=vector(r, field(obj, "levelParams"), &r->names),
        .type=expr_at(r, field(obj, "type"))};
    if (k->status) return false;
    if (decl->name == k->anonymous) return bad(r);
    if (!r->attempted) r->attempted = decl->name;
    for (uint32_t i = 0; i < width(k, decl->params); ++i) {
        LeanTerm u = part(k, decl->params, i);
        if (u == k->anonymous) return bad(r);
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
        if (is(safety, "unsafe")) return lean_fail(k, LEAN_REFUSE, "unsafe definition in safe export");
        if (is(safety, "partial")) return lean_fail(k, LEAN_REFUSE, "partial definition in safe export");
        if (!is(safety, "safe")) return lean_fail(k, LEAN_DECLINE, "unknown definition safety");
        Atom *hints = field(obj, "hints");
        if (is(hints, "abbrev")) decl->height = UINT32_MAX;
        else if (!is(hints, "opaque") &&
                 (!fields(r, hints, "regular") || !small_nat(r, field(hints, "regular"), &decl->height)))
            return bad(r);
    } else if (kind != LD_THM) {
        bool unsafe;
        if (!boolean(field(obj, "isUnsafe"), &unsafe)) return bad(r);
        if (unsafe) return lean_fail(k, LEAN_REFUSE, "unsafe declaration in safe export");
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
        return !k->status && small_nat(r, field(obj, "numNested"), &decl->nested) &&
               boolean(field(obj, "isRec"), &decl->recursive) &&
               boolean(field(obj, "isReflexive"), &decl->reflexive);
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
        if (!declaration(r, &decl, decl_kind, value)) return false;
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
    ok = ok && lean_admit(r->kernel, &b);
    for (uint32_t i = 0; i < b.size; ++i) free(b.decls[i].rules);
    free(b.decls);
    return ok;
}

static bool consume(Reader *r, Atom *a, size_t line) {
    LeanKernel *k = r->kernel;
    r->attempted = 0;
    k->line = line;
    Atom *obj = body(a, "JsonObject");
    if (!obj || !obj->expr.len || obj->expr.len > 2 || !lean_tick(k)) return bad(r);
    if (!r->meta) {
        if (obj->expr.len != 1 || !field(a, "meta")) return bad(r);
        if (!is(field(field(field(a, "meta"), "format"), "version"), "3.1.0"))
            return lean_fail(k, LEAN_DECLINE, "export version");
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
    TcSpelling display = 0;
    if (natural(field(a, "in"), &id)) {
        table = &r->names;
        result = fields(r, a, "in str num") ? read_name(r, a) : 0;
    } else if (natural(field(a, "il"), &id)) {
        table = &r->levels;
        result = fields(r, a, "il param succ max imax") ? read_level(r, a) : 0;
    } else if (natural(field(a, "ie"), &id)) {
        table = &r->exprs;
        result = fields(r, a, "ie bvar sort const app lam forallE letE natVal strVal proj")
            ? read_expr(r, a, &display) : 0;
    } else return bad(r);
    if (!result || k->status) return bad(r);
    return append(r, table, id, result, display);
}

typedef struct {
    Reader reader[2];
    LeanHistory *history;
    LeanReceipts *receipts;
    LeanReadStats *stats;
    CettaNativeSha256 digest;
} Stream;

/* Collection runs only after a complete declaration. The input may
 * still refer to any earlier export index. Declaration records and any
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
        for (size_t j = 0; j < t->ids.count; ++j)
            if (!retain(r, t->entries[j].term)) return false;
    }
    for (size_t i = 0; i < k->count; ++i) {
        const LeanDecl *d = k->decls + i;
        const LeanTerm fields[] = {d->name, d->params, d->type, d->value, d->family, d->members,
            d->ctors, d->field_levels, d->radix, d->lookup.constructor};
        for (size_t j = 0; j < sizeof fields / sizeof *fields; ++j)
            if (!retain(r, fields[j])) return false;
        for (uint32_t j = 0; j < d->rule_count; ++j)
            if (!retain(r, d->rules[j].constructor) || !retain(r, d->rules[j].value) ||
                !retain(r, d->rules[j].lhs) || !retain(r, d->rules[j].type)) return false;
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
    bool ok = tc_terms_collect_from(k->terms, h->pinned, retain_stream, s);
    if (ok && s->stats) ++s->stats->collections;
    h->collect_at = 3 * tc_terms_live(k->terms) + 262144;
    return ok || lean_fail(k, LEAN_RESOURCE, "collecting term store");
}

/* Two engines have separate histories, memo tables, budgets and proof
 * graphs. The immutable term store is shared, so the comparison below
 * is exact even when the two graphs have different numbers of nodes. */
static bool same_declaration(const LeanDecl *a, const LeanDecl *b) {
    if (a->kind != b->kind || a->name != b->name || a->params != b->params ||
        a->type != b->type || a->value != b->value || a->family != b->family ||
        a->members != b->members || a->ctors != b->ctors || a->field_levels != b->field_levels ||
        a->num_params != b->num_params ||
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
    bool ok = consume(&s->reader[0], value, line);
    if (s->history->engines == 1) return ok;
    LeanKernel *b = s->reader[1].kernel;
    bool other = consume(&s->reader[1], value, line);
    if (a->status == LEAN_RESOURCE || b->status == LEAN_RESOURCE) {
        cetta_check_uncovered(CETTA_CHECK_KERNEL_LEAN, CETTA_CHECK_POINT_KERNEL_LEAN_DECL,
                              CETTA_CHECK_CAUSE_RESOURCE);
        a->status = LEAN_RESOURCE;
        if (b->status == LEAN_RESOURCE) a->reason = b->reason;
        return false;
    }
    bool same = ok == other && a->status == b->status && a->count == b->count &&
        a->checked == b->checked && a->quot_seen == b->quot_seen &&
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
            if (h->per_declaration)
                for (size_t i = 0; i < h->engines; ++i) k[i].remaining = h->budget;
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

static void hash_line(void *context, const uint8_t *bytes, size_t n) {
    Stream *s = context;
    cetta_native_sha256_update(&s->digest, bytes, n);
}

static void reader_free(Reader *r) {
    InputTable *tables[] = {&r->names, &r->levels, &r->exprs};
    for (size_t i = 0; i < sizeof tables / sizeof *tables; ++i) {
        cetta_record_index_free(&tables[i]->ids);
        free(tables[i]->entries);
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
        current->stack_budget = stack.budget_bytes;
        current->remaining = h->budget;
        current->retain_equations = opts->emit_mmb || opts->check_mmb;
        current->work = current->proofs = 0;
        current->line = current->checked = 0;
        current->status = LEAN_ACCEPT;
        current->reason = NULL;
        current->conflict = 0;
        Reader *r = &s.reader[i];
        r->kernel = current;
        if (!append(r, &r->names, 0, current->anonymous, 0) ||
            !append(r, &r->levels, 0, current->zero, 0)) {
            if (i) lean_fail(k, current->status, current->reason);
            break;
        }
    }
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
        if (!cetta_json_direct_v1_scan_lines(input, true, false, 0, false, read_line,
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
    if (!k->checked) lean_fail(k, LEAN_DECLINE, "empty export");
    if (!k->status && opts->root_name && *opts->root_name && !lean_history_root(h, opts->root_name))
        lean_fail(k, LEAN_FAULT, "requested root absent");
    if (s.receipts) {
        if (!k->status) lean_receipts_finish(&receipts, k, opts);
        lean_receipts_close(&receipts);
    }
    for (size_t i = 0; i < h->engines; ++i) reader_free(&s.reader[i]);
    /* The live term count grows monotonically between collections. */
    if (s.stats && tc_terms_live(k->terms) > s.stats->peak_terms)
        s.stats->peak_terms = tc_terms_live(k->terms);
    clock_gettime(CLOCK_MONOTONIC, &end);
    h->elapsed_ms = 1000.0*(end.tv_sec-begin.tv_sec) + 1e-6*(end.tv_nsec-begin.tv_nsec);
    h->total_work += k->work;
    return k->status;
}

int cetta_lean_check_export(const char *path, const CettaLeanCliOpts *opts, CettaProofEngines engines) {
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
