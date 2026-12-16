/* A lean4export stream is an ordered graph, not a collection of claims.
 * Each record can refer only to previously published indices. Source
 * spellings stay with occurrences and never determine alpha equality. */
#include "lean_kernel.h"
#include "lean_mm0.h"
#include "lean_json.h"
#include "native/json_direct_v1.h"
#include "native/tcalc/reference/tcalc_binder_name.h"
#include "symbol.h"

#include <inttypes.h>
#include <string.h>

typedef struct {
    TcTermMemo names, levels, exprs, spellings;
    LeanKernel *kernel;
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

static LeanTerm prior(Reader *r, const TcTermMemo *index, Atom *id) {
    uint64_t key;
    LeanTerm value = natural(id, &key) ? tc_memo_get(index, key) : 0;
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

static LeanTerm vector(Reader *r, Atom *v, const TcTermMemo *index) {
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
    return natural(a, &key) ? tc_memo_get(&r->spellings, key) : 0;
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
        if (!is(field(obj, "safety"), "safe"))
            return lean_fail(k, LEAN_DECLINE, "unsafe or partial definition");
        Atom *hints = field(obj, "hints");
        if (is(hints, "abbrev")) decl->height = UINT32_MAX;
        else if (!is(hints, "opaque") &&
                 (!fields(r, hints, "regular") || !small_nat(r, field(hints, "regular"), &decl->height)))
            return bad(r);
    } else if (kind != LD_THM) {
        bool unsafe;
        if (!boolean(field(obj, "isUnsafe"), &unsafe)) return bad(r);
        if (unsafe) return lean_fail(k, LEAN_DECLINE, "unsafe declaration");
    }
    if (kind == LD_AXIOM) return true;
    if (kind != LD_CTOR) {
        Atom *all = field(obj, "all");
        decl->members = !all && kind <= LD_OPAQUE ? LEAN_TUPLE(k, decl->name) :
            vector(r, all, &r->names);
    }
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
        return declaration(r, &decl, decl_kind, value) && lean_admit(r->kernel, &block);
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
    k->line = line;
    Atom *obj = body(a, "JsonObject");
    if (!obj || !obj->expr.len || obj->expr.len > 2 || !lean_tick(k)) return bad(r);
    if (line == 1) {
        if (obj->expr.len != 1 || !field(a, "meta")) return bad(r);
        if (!is(field(field(field(a, "meta"), "format"), "version"), "3.1.0"))
            return lean_fail(k, LEAN_DECLINE, "export version");
        r->meta = true;
        return true;
    }
    if (!r->meta) return bad(r);
    if (obj->expr.len == 1) {
        Atom **kv = obj->expr.elems[0]->expr.elems;
        const char *kind = string(kv[1]);
        if (!kind || !strcmp(kind, "meta")) return bad(r);
        if (!read_block(r, kind, kv[2]) || k->status) return bad(r);
        ++k->checked;
        return true;
    }
    uint64_t id;
    TcTermMemo *table;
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
    if (!result || k->status || tc_memo_get(table, id))
        return bad(r);
    if (display && !lean_put(k, &r->spellings, id, display)) return false;
    return lean_put(k, table, id, result);
}

typedef struct {
    Reader reader[2];
    size_t count;
    LeanReceipts *receipts;
} Stream;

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
        a->singleton != b->singleton || a->arithmetic != b->arithmetic ||
        a->height != b->height || a->rule_count != b->rule_count) return false;
    for (uint32_t j = 0; j < a->rule_count; ++j)
        if (a->rules[j].constructor != b->rules[j].constructor ||
            a->rules[j].value != b->rules[j].value || a->rules[j].fields != b->rules[j].fields)
            return false;
    return true;
}

static bool read_line(void *context, Atom *value, size_t line) {
    Stream *s = context;
    LeanKernel *a = s->reader[0].kernel;
    size_t before = a->count, checked = a->checked;
    bool ok = consume(&s->reader[0], value, line);
    if (s->count == 1)
        return ok && (!s->receipts || a->checked == checked || lean_receipts_block(s->receipts, a, before));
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
        a->checked == b->checked && a->quot_seen == b->quot_seen;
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
    return ok && (!s->receipts || a->checked == checked || lean_receipts_block(s->receipts, a, before));
}

static void reader_free(Reader *r) {
    free(r->names.slots);
    free(r->levels.slots);
    free(r->exprs.slots);
    free(r->spellings.slots);
    lean_destroy(r->kernel);
}

int cetta_lean_check_export(const char *path, const CettaLeanCliOpts *opts, CettaProofEngines engines) {
    FILE *input = !strcmp(path, "-") ? stdin : fopen(path, "rb");
    if (!input) { perror(path); return LEAN_FAULT; }
    SymbolTable symbols;
    SymbolTable *prior_symbols = g_symbols;
    if (!prior_symbols) {
        symbol_table_init(&symbols);
        symbol_table_init_builtins(&symbols, &g_builtin_syms);
        g_symbols = &symbols;
    }
    LeanKernel kernels[2] = {0};
    Stream s = {0};
    for (size_t i = 0; i < (engines.compare ? 2u : 1u); ++i) {
        LeanKernel *k = &kernels[i];
        Reader *r = &s.reader[s.count++];
        r->kernel = k;
        if (!lean_init_shared(k, opts, i ? engines.compare : engines.primary, i ? kernels[0].terms : NULL) ||
            !lean_put(k, &r->names, 0, k->anonymous) || !lean_put(k, &r->levels, 0, k->zero)) {
            if (i) lean_fail(kernels, k->status, k->reason);
            break;
        }
    }
    LeanKernel *k = kernels;
    LeanReceipts receipts = {0};
    if (!k->status && (opts->emit_mmb || opts->check_mmb)) {
        s.receipts = &receipts;
        lean_receipts_open(&receipts, k, opts->check_mmb != NULL);
    }
    size_t failed = 0;
    char diagnostic[160] = {0};
    if (!k->status && !cetta_json_direct_v1_lines(input, true, false, 0, read_line, &s,
                                                  &failed, diagnostic, sizeof diagnostic)) {
        if (!k->status) {
            k->line = failed;
            if (ferror(input)) lean_fail(k, LEAN_FAULT, "read input");
            else lean_fail(k, LEAN_REFUSE, "JSON");
        }
    }
    if (!k->checked) lean_fail(k, LEAN_DECLINE, "empty export");
    if (!k->status && opts->root_name && !lean_find(k, lean_name(k, opts->root_name)))
        lean_fail(k, LEAN_FAULT, "requested root absent");
    if (input != stdin) fclose(input);
    if (s.receipts) {
        if (!k->status) lean_receipts_finish(&receipts, k, opts);
        lean_receipts_close(&receipts);
    }
    const char *verdict[] = {"accepted", "refused", "declined", "error", "resource"};
    const char *engine = cetta_proof_engine_name(k->engine);
    if (opts->explain)
        printf("{\"verdict\":\"%s\",\"line\":%zu,\"checked\":%zu,\"proofs\":%" PRIu64
               ",\"reason\":\"%s\",\"checker_backend\":\"%s\"}\n",
               verdict[k->status], k->line, k->checked, k->proofs, k->reason ? k->reason : "checked", engine);
    else if (k->status)
        fprintf(stderr, "(lean:%s \"line %zu: %s\")\n", verdict[k->status], k->line, k->reason);
    else if (!opts->no_results) {
        if (opts->count_only) printf("%zu\n", k->count);
        else printf("(lean:accepted %zu %" PRIu64 " \"%s\")\n", k->count, k->proofs, engine);
    }
    if (opts->statistics)
        fprintf(stderr, "(LeanStats declarations=%zu proofs=%" PRIu64 " work=%" PRIu64 " terms=%zu)\n",
                k->checked, k->proofs, k->work, k->terms ? tc_terms_live(k->terms) : 0);
    int status = (int)k->status;
    while (s.count) reader_free(&s.reader[--s.count]);
    if (!prior_symbols) {
        g_symbols = NULL;
        symbol_table_free(&symbols);
    }
    return fflush(stdout) || ferror(stdout) ? LEAN_FAULT : status;
}
