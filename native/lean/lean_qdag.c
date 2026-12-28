/* The compact form of an export (see lean_qdag.h for the format). The reader
 * checks a record completely before it hands it on, like the reader of lines.
 * The writer receives the records of such a reader, so it writes only what
 * was read as well formed. */
#define _GNU_SOURCE
#include "lean_qdag.h"
#include "native/mam/cetta_qdag_bank.h"
#include "native/open_memstream_v1.h"
#include "native/prepared_artifact_v1.h"
#include "record_index.h"
#include "scalar_trie.h"

#include <inttypes.h>
#include <string.h>

#define PROFILE "LEANB001"
enum { NAMES, LEVELS, EXPRS, SORTS };
enum {
    R_END = 0x00, R_NAME, R_NUMBER, R_PARAM, R_SUCC, R_MAX, R_IMAX, R_VAR, R_SORT, R_CONST, R_LET,
    R_NAT, R_STRING, R_BYTES, R_LARGE_NUMBER, R_LATER_ENTRY,
    R_APP = 0x20, R_LAM = 0x28, R_PI = 0x30, R_PROJ = 0x38, R_SMALL_VAR = 0x3C,
    R_META = 0x40, R_DEF, R_THM, R_OPAQUE, R_AXIOM, R_QUOT, R_INDUCTIVE, R_LATER_BLOCK,
    R_NONE = 0x50, R_SAVE = 0x80
};
_Static_assert(LEAN_SAFE == 0 && LEAN_UNSAFE == 1 && LEAN_PARTIAL == 2, "the flags of a definition");
_Static_assert(LEAN_IMPREDICATIVE == 1 && LEAN_K == 2 && LEAN_PROJECTIONS == 4 && LEAN_ETA == 8 &&
               LEAN_LARGE == 16, "what a family declares");

/* A value in a bank or on the stack, which hold pointers. */
static inline void *held(LeanRef x) { return (void *)(uintptr_t)x; }
static inline LeanRef ref_of(const void *v) { return (LeanRef)(uintptr_t)v; }

typedef struct {
    LeanSource source;
    CettaQdagFrameReader frames;
    CettaQdagSort sorts[SORTS];
    char *text;
    size_t room;
    bool meta;
} Compact;

static bool bad(Compact *c) { return lean_malformed(c->source.kernel); }

static bool open_sorts(Compact *c) {
    const CettaQdagHeader *h = &c->frames.hdr;
    LeanKernel *k = c->source.kernel;
    static const uint8_t profile[sizeof h->profile_id] = PROFILE;
    if (memcmp(h->profile_id, profile, sizeof profile))
        return memcmp(h->profile_id, PROFILE, 5) ? bad(c) : lean_fail(k, LEAN_DECLINE, "export version");
    if (h->policy || h->flags) return lean_fail(k, LEAN_DECLINE, "export version");
    if (h->nsorts != SORTS) return bad(c);
    cetta_qdag_sorts_init(c->sorts, h);
    return (cetta_qdag_bank_save(&c->sorts[NAMES], held(c->source.receiver.anonymous), NULL) &&
            cetta_qdag_bank_save(&c->sorts[LEVELS], held(c->source.receiver.zero), NULL)) ||
        lean_fail(k, LEAN_RESOURCE, "export record");
}

/* Read what the next step needs and no more, since a pipe may have no more
 * to give before the verdict on this is known. */
static bool fetch(Compact *c) {
    LeanSource *s = &c->source;
    CettaQdagFrameReader *f = &c->frames;
    uint8_t bytes[16384];
    size_t want = cetta_qdag_fr_wanted(f);
    if (want > sizeof bytes) want = sizeof bytes;
    size_t got = fread(bytes, 1, want, s->input);
    if (got < want && ferror(s->input)) return lean_fail(s->kernel, LEAN_FAULT, "read input");
    if (s->digest) cetta_native_sha256_update(s->digest, bytes, got);
    bool opened = f->header_done;
    CettaQdagFrameStatus status = cetta_qdag_fr_feed(f, bytes, got, got < want);
    if (status == CETTA_QDAG_FR_OK) status = cetta_qdag_fr_pump(f);
    switch (status) {
    case CETTA_QDAG_FR_OK: case CETTA_QDAG_FR_NEED_INPUT: case CETTA_QDAG_FR_DONE:
        return opened || !f->header_done || open_sorts(c);
    case CETTA_QDAG_FR_ERR_VERSION: case CETTA_QDAG_FR_ERR_OPTIONS:
        return lean_fail(s->kernel, LEAN_DECLINE, "export version");
    case CETTA_QDAG_FR_ERR_NOMEM: return lean_fail(s->kernel, LEAN_RESOURCE, "export record");
    default: return bad(c);
    }
}

static bool more(Compact *c) {
    const CettaQdagFrameReader *f = &c->frames;
    while (f->pay_pos == f->pay_len)
        if (f->trailer_done || !fetch(c)) return bad(c);
    return true;
}

static inline bool byte(Compact *c, uint8_t *out) {
    CettaQdagFrameReader *f = &c->frames;
    if (__builtin_expect(f->pay_pos == f->pay_len, 0) && !more(c)) return false;
    *out = f->pay_buf[f->pay_pos++];
    return true;
}

/* A number below 2^63, in at most nine bytes. The end of a frame can fall
 * between them. */
static bool wide_number(Compact *c, uint64_t *out) {
    CettaQdagFrameReader *f = &c->frames;
    uint8_t bytes[9];
    const uint8_t *p = bytes, *end = bytes;
    if (__builtin_expect(f->pay_len - f->pay_pos >= sizeof bytes, 1)) {
        p = f->pay_buf + f->pay_pos;
        end = p + sizeof bytes;
    } else {
        size_t n = 0;
        do if (!byte(c, &bytes[n])) return false;
        while (bytes[n++] & 0x80 && n < sizeof bytes);
        end = bytes + n;
    }
    const uint8_t *start = p;
    if (cetta_qdag_get_uleb63(&p, end, true, out)) return bad(c);
    if (start != bytes) f->pay_pos += (size_t)(p - start);
    return true;
}

static inline bool number(Compact *c, uint64_t *out) {
    CettaQdagFrameReader *f = &c->frames;
    if (__builtin_expect(f->pay_pos < f->pay_len && f->pay_buf[f->pay_pos] < 0x80, 1)) {
        *out = f->pay_buf[f->pay_pos++];
        return true;
    }
    return wide_number(c, out);
}

static bool small_number(Compact *c, uint32_t *out) {
    uint64_t n;
    if (!number(c, &n)) return false;
    if (n >= UINT32_MAX) return bad(c);
    *out = (uint32_t)n;
    return true;
}

static inline LeanRef reference(Compact *c, unsigned sort) {
    CettaQdagSort *s = &c->sorts[sort];
    uint64_t code;
    uint32_t slot;
    bool last;
    void *x;
    if (!number(c, &code)) return 0;
    if (!cetta_qdag_ref_of(s, code, &slot, &last) || !cetta_qdag_bank_peek(s, slot, &x)) {
        lean_fail(c->source.kernel, LEAN_REFUSE, "unknown or forward reference");
        return 0;
    }
    if (last && !slot && sort != EXPRS) {
        bad(c);
        return 0;
    }
    cetta_qdag_bank_commit_access(s, slot, last);
    return ref_of(x);
}

static LeanRef operand(Compact *c, bool bank) {
    void *x;
    if (bank) return reference(c, EXPRS);
    if (cetta_qdag_pop(&c->sorts[EXPRS], &x)) return ref_of(x);
    bad(c);
    return 0;
}

/* A function and its argument, or a type and a body. */
static bool operands(Compact *c, uint8_t from, LeanEntry *e) {
    if (from & 3) return (e->left = operand(c, from & 2)) && (e->right = operand(c, from & 1));
    return (e->right = operand(c, false)) && (e->left = operand(c, false));
}

/* The buffer grows with the bytes that are there, not with the length that
 * the record claims. */
static bool text(Compact *c, const char **out, size_t *length) {
    CettaQdagFrameReader *f = &c->frames;
    uint64_t n;
    size_t have = 0;
    if (!number(c, &n)) return false;
    while (have < n) {
        if (f->pay_pos == f->pay_len && !more(c)) return false;
        size_t part = f->pay_len - f->pay_pos;
        if (part > n - have) part = (size_t)(n - have);
        if (!lean_reserve(c->source.kernel, (void **)&c->text, &c->room, have + part, 1)) return false;
        memcpy(c->text + have, f->pay_buf + f->pay_pos, part);
        f->pay_pos += part;
        have += part;
    }
    *out = c->text;
    *length = have;
    return true;
}

static bool unicode(Compact *c, const LeanEntry *e) {
    return !e->length || cetta_scalar_trie_valid_utf8((const uint8_t *)e->text, e->length) || bad(c);
}

static bool digits(Compact *c, const LeanEntry *e) {
    bool ok = e->length;
    for (size_t i = 0; ok && i < e->length; ++i) ok = (unsigned)(e->text[i] - '0') <= 9u;
    return ok || bad(c);
}

static bool references(Compact *c, unsigned sort, LeanSpan *out) {
    uint64_t n;
    if (!number(c, &n)) return false;
    if (n > UINT32_MAX) return bad(c);
    *out = (LeanSpan){(uint32_t)c->source.used, (uint32_t)n};
    for (uint32_t i = 0; i < out->count; ++i) {
        LeanRef x = reference(c, sort);
        if (!x || !lean_add_ref(&c->source, x)) return false;
    }
    return true;
}

/* A number has only one form, so a large one is too large for the other. */
static bool large(Compact *c, const LeanEntry *e) {
    int64_t small;
    return digits(c, e) && ((*e->text != '0' && tc_number_kind(e->text, e->length, &small) == TC_BIG_INTEGER) || bad(c));
}

static bool name_entry(Compact *c, uint8_t op, LeanEntry *e) {
    if (!(e->left = reference(c, NAMES))) return false;
    e->tag = op == R_NAME ? L_NAME : L_NUMBER;
    if (op != R_NUMBER)
        return text(c, &e->text, &e->length) && (op == R_NAME ? unicode(c, e) : large(c, e));
    enum { DIGITS = 24 };
    uint64_t n;
    if (!number(c, &n) || !lean_reserve(c->source.kernel, (void **)&c->text, &c->room, DIGITS, 1)) return false;
    e->text = c->text;
    e->length = (size_t)snprintf(c->text, DIGITS, "%" PRIu64, n);
    return true;
}

static bool level_entry(Compact *c, uint8_t op, LeanEntry *e) {
    if (op == R_PARAM) {
        e->tag = L_PARAM;
        return (e->name = reference(c, NAMES)) != 0;
    }
    e->tag = op == R_SUCC ? L_SUCC : op == R_MAX ? L_MAX : L_IMAX;
    return (e->left = reference(c, LEVELS)) && (op == R_SUCC || (e->right = reference(c, LEVELS)));
}

static bool expr_entry(Compact *c, uint8_t op, LeanEntry *e) {
    switch (op) {
    case R_VAR:
        e->tag = L_VAR;
        return small_number(c, &e->index);
    case R_SORT:
        e->tag = L_SORT;
        return (e->left = reference(c, LEVELS)) != 0;
    case R_CONST: {
        LeanSpan levels;
        e->tag = L_CONST;
        if (!(e->name = reference(c, NAMES)) || !references(c, LEVELS, &levels)) return false;
        e->levels = c->source.refs + levels.at;
        e->count = levels.count;
        return true;
    }
    case R_LET: {
        uint8_t from;
        e->tag = L_LET;
        if (!byte(c, &from) || (from > 15 && !bad(c)) || !(e->name = reference(c, NAMES))) return false;
        e->nondep = from & 1;
        return ((from & 8) || (e->right = operand(c, false))) && ((from & 4) || (e->value = operand(c, false))) &&
            (e->left = operand(c, from & 2)) && (!(from & 4) || (e->value = operand(c, true))) &&
            (!(from & 8) || (e->right = operand(c, true)));
    }
    case R_NAT:
        e->tag = L_NAT;
        return text(c, &e->text, &e->length) && digits(c, e);
    case R_STRING:
        e->tag = L_STRING;
        return text(c, &e->text, &e->length) && unicode(c, e);
    case R_BYTES:
        e->tag = L_BYTES;
        return text(c, &e->text, &e->length);
    default: return bad(c);
    }
}

/* The operations that say in themselves where the operands are. */
static bool short_entry(Compact *c, uint8_t op, LeanEntry *e) {
    if (op < R_LAM) {
        e->tag = L_APP;
        return operands(c, op, e);
    }
    if (op < R_PROJ) {
        e->tag = op < R_PI ? L_LAM : L_PI;
        return byte(c, &e->binder) && (e->binder < 4 || bad(c)) && (e->name = reference(c, NAMES)) &&
            operands(c, op, e);
    }
    if (op < R_SMALL_VAR) {
        e->tag = L_PROJ;
        return (e->name = reference(c, NAMES)) && small_number(c, &e->index) && (e->left = operand(c, op & 1));
    }
    e->tag = L_VAR;
    e->index = op & 1;
    return true;
}

static bool read_entry(Compact *c, uint8_t op) {
    LeanSource *s = &c->source;
    LeanEntry e = {0};
    unsigned sort = EXPRS;
    bool save, ok;
    if (op >= R_APP && op < R_META) {
        save = op & (op < R_PROJ ? 4 : 2);
        ok = short_entry(c, op, &e);
    } else {
        save = op & R_SAVE;
        op &= (uint8_t)~R_SAVE;
        if (op == R_END) return bad(c);
        if (op >= R_LATER_ENTRY && op < R_APP) return lean_fail(s->kernel, LEAN_DECLINE, "export version");
        if (op < R_PARAM || op == R_LARGE_NUMBER) {
            sort = NAMES;
            ok = save && name_entry(c, op, &e);
        } else if (op < R_VAR) {
            sort = LEVELS;
            ok = save && level_entry(c, op, &e);
        } else ok = expr_entry(c, op, &e);
    }
    LeanRef x = ok ? s->receiver.entry(s->receiver.to, &e) : 0;
    if (!x) return bad(c);
    CettaQdagSort *to = &c->sorts[sort];
    if (save ? cetta_qdag_bank_save(to, held(x), NULL) : cetta_qdag_push(to, held(x))) return true;
    /* The header says how many there are at most. */
    bool over = save ? to->max_slots && to->next_fresh >= to->max_slots : to->max_stk && to->sp >= to->max_stk;
    return over ? bad(c) : lean_fail(s->kernel, LEAN_RESOURCE, "export record");
}

static bool declaration(Compact *c, LeanDeclKind kind) {
    static const uint8_t flags[] = {[LD_DEF]=15, [LD_THM]=1, [LD_OPAQUE]=1, [LD_AXIOM]=1,
        [LD_FAMILY]=15, [LD_CTOR]=1, [LD_REC]=3, [LD_QUOT]=3};
    LeanSource *s = &c->source;
    LeanDeclForm *d = lean_add_form(s, kind);
    uint8_t flag;
    if (!d || !byte(c, &flag)) return false;
    if (flag > flags[kind]) return bad(c);
    if (kind == LD_THM) d->mentioned = flag;
    else if (kind == LD_QUOT) d->ordinal = flag;
    else if (kind != LD_DEF) d->safety = flag & 1 ? LEAN_UNSAFE : LEAN_SAFE;
    else {
        if ((flag & 3) == 3) return lean_fail(s->kernel, LEAN_DECLINE, "unknown definition safety");
        d->safety = (LeanSafety)(flag & 3);
        d->regular = flag >> 2 == 2;
        if (flag >> 2 == 1) d->height = LEAN_ABBREVIATION;
        else if (flag >> 2 == 3 || (d->regular && !number(c, &d->height)) || d->height > UINT32_MAX) return bad(c);
    }
    if (kind == LD_FAMILY) {
        d->recursive = flag & 2;
        d->declares = flag & 4;
        d->reflexive = flag & 8;
        uint8_t features = 0;
        if (d->declares && (d->reflexive || !byte(c, &features) || features > 31)) return bad(c);
        d->features = features;
        if (!small_number(c, &d->num_params) || !small_number(c, &d->indices) ||
            !small_number(c, &d->nested)) return false;
    } else if (kind == LD_CTOR) {
        if (!small_number(c, &d->num_params) || !small_number(c, &d->ordinal) ||
            !small_number(c, &d->fields)) return false;
    } else if (kind == LD_REC) {
        d->singleton = flag & 2;
        if (!small_number(c, &d->num_params) || !small_number(c, &d->indices) ||
            !small_number(c, &d->motives) || !small_number(c, &d->minors)) return false;
    }
    if (!(d->name = reference(c, NAMES)) || !references(c, NAMES, &d->params) ||
        !(d->type = reference(c, EXPRS))) return false;
    lean_attempt(s, d->name);
    if (kind == LD_AXIOM || kind == LD_QUOT) return true;
    if (kind == LD_CTOR) return (d->family = reference(c, NAMES)) != 0;
    if (kind <= LD_OPAQUE && !(d->value = reference(c, EXPRS))) return false;
    if (!references(c, NAMES, &d->members)) return false;
    if (kind == LD_FAMILY) return references(c, NAMES, &d->ctors);
    if (kind != LD_REC) return true;
    uint64_t rules;
    if (!number(c, &rules)) return false;
    if (rules > UINT32_MAX) return bad(c);
    d->rules = (LeanSpan){(uint32_t)s->used, (uint32_t)rules};
    for (uint32_t i = 0; i < d->rules.count; ++i) {
        LeanRef constructor, value;
        uint32_t fields = 0;
        if (!(constructor = reference(c, NAMES)) || !small_number(c, &fields) || !(value = reference(c, EXPRS)) ||
            !lean_add_ref(s, constructor) || !lean_add_ref(s, fields) || !lean_add_ref(s, value)) return false;
    }
    return true;
}

static bool read_block(Compact *c, uint8_t op) {
    static const LeanDeclKind kinds[] = {[R_DEF - R_META]=LD_DEF, [R_THM - R_META]=LD_THM,
        [R_OPAQUE - R_META]=LD_OPAQUE, [R_AXIOM - R_META]=LD_AXIOM, [R_QUOT - R_META]=LD_QUOT};
    LeanSource *s = &c->source;
    uint32_t parts[3] = {0};
    if (op != R_INDUCTIVE) {
        if (!declaration(c, kinds[op - R_META])) return false;
    } else {
        for (int i = 0; i < 3; ++i)
            if (!small_number(c, &parts[i])) return false;
        if (!parts[0] || !parts[2] || (uint64_t)parts[0] + parts[1] + parts[2] > UINT32_MAX) return bad(c);
        for (int i = 0; i < 3; ++i)
            for (uint32_t j = 0; j < parts[i]; ++j)
                if (!declaration(c, (LeanDeclKind)(LD_FAMILY + i))) return false;
    }
    LeanBlockForm block = {s->decls, parts[0], parts[1], parts[2], (uint32_t)s->size, s->refs};
    return s->receiver.block(s->receiver.to, &block);
}

static bool read_header(Compact *c) {
    LeanSource *s = &c->source;
    const char *bytes;
    char *texts[2] = {NULL, NULL}; /* the format and the release */
    bool ok = true, whole = true;
    for (int i = 0; ok && i < 2; ++i) {
        size_t n;
        if (!(ok = text(c, &bytes, &n)) || !n) continue;
        whole = whole && !memchr(bytes, 0, n);
        if (!(texts[i] = strndup(bytes, n))) ok = lean_fail(s->kernel, LEAN_RESOURCE, "export record");
    }
    if (ok) {
        const LeanVersion *version = whole ? lean_export_version(texts[0], texts[1]) : NULL;
        ok = version ? s->receiver.header(s->receiver.to, texts[0], texts[1], version) :
            lean_fail(s->kernel, LEAN_DECLINE, "export version");
    }
    free(texts[0]);
    free(texts[1]);
    return c->meta = ok;
}

/* Nothing is left over: no expression on the stack, no byte in the last
 * frame, no record that the trailer does not count and nothing behind it. */
static bool finish(Compact *c) {
    CettaQdagFrameReader *f = &c->frames;
    LeanSource *s = &c->source;
    while (!f->trailer_done && f->pay_pos == f->pay_len)
        if (!fetch(c)) return false;
    if (f->pay_pos != f->pay_len || c->sorts[EXPRS].sp || f->trailer_records != s->kernel->line) return bad(c);
    if (getc(s->input) != EOF) return bad(c);
    return !ferror(s->input) || lean_fail(s->kernel, LEAN_FAULT, "read input");
}

static bool read_compact(LeanSource *s) {
    Compact *c = (Compact *)s;
    LeanKernel *k = s->kernel;
    for (;;) {
        uint8_t op;
        if (!byte(c, &op)) break;
        if (op == R_END) {
            if (finish(c)) return true;
            break;
        }
        if (!lean_next_record(s, k->line + 1)) return false;
        bool ok = !c->meta ? op == R_META && read_header(c) :
            op > R_META && op < R_LATER_BLOCK ? read_block(c, op) :
            op >= R_LATER_BLOCK && op < R_NONE ? lean_fail(k, LEAN_DECLINE, "declaration kind") :
            op != R_META && read_entry(c, op);
        if (!ok) return bad(c);
    }
    lean_record_fails(s);
    return false;
}

static bool retain_compact(const LeanSource *s, TcRetainer *r) {
    const Compact *c = (const Compact *)s;
    void *x;
    for (int i = 0; i < SORTS; ++i)
        for (uint64_t at = 0; cetta_qdag_sort_next(&c->sorts[i], &at, &x);)
            if (!tc_retain_term(r, ref_of(x))) return false;
    return true;
}

/* The banks change with every record, so each collection asks for all that
 * they hold, which is little. */
static void compact_kept(LeanSource *s) { (void)s; }

static void close_compact(LeanSource *s) {
    Compact *c = (Compact *)s;
    cetta_qdag_fr_free(&c->frames);
    for (int i = 0; i < SORTS; ++i) cetta_qdag_sort_free(&c->sorts[i]);
    free(c->text);
}

LeanSource *lean_qdag_open(LeanKernel *k, FILE *input, const LeanReceiver *receiver) {
    Compact *c = calloc(1, sizeof *c);
    if (!c) return NULL;
    c->source = (LeanSource){.kernel=k, .input=input, .receiver=*receiver, .read=read_compact,
        .retain=retain_compact, .kept=compact_kept, .close=close_compact};
    cetta_qdag_fr_init(&c->frames, 0);
    return &c->source;
}

/* What the writer keeps of the records: for each one a byte with its kind,
 * then its fields as words, and the characters apart. A value is the number
 * of an entry in its sort, from 1. A copy can also be made only to compare it
 * with an earlier one, record by record. */
typedef struct { void *at; size_t size, room; } List;
enum { KINDS, WORDS, CHARACTERS, LISTS };

typedef struct { size_t kind, word, text; } ExprPlace;

typedef struct Copy {
    LeanKernel *kernel;
    const struct Copy *earlier;
    size_t passed[LISTS];
    List lists[LISTS];
    char *format, *release;
    uint32_t count[SORTS];
    List uses[SORTS];
    List stacked;            /* expressions that can go over the stack */
    List expr_places;        /* offset in lists of each expression, for metadata erasure */
    List terms, constants;   /* names as terms, and whether a constant has this name */
} Copy;

typedef struct { const uint8_t *kind; const uint32_t *word; const char *text; } Place;
static LeanEntry next_entry(Place *p);

_Static_assert(L_TAGS <= 32, "a tag and the kind of a binder in one byte");

static void *append(LeanKernel *k, List *l, size_t n, size_t width) {
    if (n > SIZE_MAX - l->size || !lean_reserve(k, &l->at, &l->room, l->size + n, width)) return NULL;
    void *out = (char *)l->at + l->size * width;
    l->size += n;
    return out;
}

static bool word(Copy *c, uint64_t x) {
    if (x > UINT32_MAX) return lean_fail(c->kernel, LEAN_RESOURCE, "export record");
    uint32_t *at = append(c->kernel, &c->lists[WORDS], 1, sizeof *at);
    if (!at) return false;
    *at = (uint32_t)x;
    return true;
}

static bool characters(Copy *c, const char *text, size_t n) {
    char *at = word(c, n) ? append(c->kernel, &c->lists[CHARACTERS], n, 1) : NULL;
    if (at && n) memcpy(at, text, n);
    return at || !c->kernel->status;
}

/* One more mention. ALONE says that an expression mentions it, which can
 * take it from the stack if there is no other mention. */
static bool mention(Copy *c, unsigned sort, LeanRef x, bool alone) {
    if (!word(c, x)) return false;
    if (c->earlier) return true;
    uint32_t *uses = (uint32_t *)c->uses[sort].at + x - 1;
    if (*uses == UINT32_MAX) return lean_fail(c->kernel, LEAN_RESOURCE, "export record");
    ++*uses;
    if (sort == EXPRS) ((uint8_t *)c->stacked.at)[x - 1] = alone && *uses == 1;
    return true;
}

/* A new entry with TERM, if it is a name. */
static LeanRef numbered(Copy *c, unsigned sort, LeanTerm term) {
    LeanKernel *k = c->kernel;
    if (c->count[sort] == UINT32_MAX - 1) {
        lean_fail(k, LEAN_RESOURCE, "export index");
        return 0;
    }
    if (!c->earlier) {
        uint32_t *uses = append(k, &c->uses[sort], 1, sizeof *uses);
        if (!uses) return 0;
        *uses = 0;
        if (sort == EXPRS) {
            uint8_t *stacked = append(k, &c->stacked, 1, 1);
            if (!stacked) return 0;
            *stacked = 0;
        } else if (sort == NAMES) {
            LeanTerm *terms = append(k, &c->terms, 1, sizeof *terms);
            uint8_t *constant = append(k, &c->constants, 1, 1);
            if (!term || !terms || !constant) return 0;
            *terms = term;
            *constant = 0;
        }
    }
    return ++c->count[sort];
}

/* A second copy has to repeat the first one. */
static bool repeated(Copy *c) {
    static const size_t widths[] = {[KINDS]=1, [WORDS]=sizeof(uint32_t), [CHARACTERS]=1};
    for (int i = 0; c->earlier && i < LISTS; ++i) {
        List *mine = &c->lists[i];
        const List *other = &c->earlier->lists[i];
        if (mine->size > other->size - c->passed[i] || (mine->size &&
            memcmp((const char *)other->at + c->passed[i] * widths[i], mine->at, mine->size * widths[i])))
            return lean_fail(c->kernel, LEAN_FAULT, "compact export");
        c->passed[i] += mine->size;
        mine->size = 0;
    }
    return true;
}

static bool kind_of_record(Copy *c, unsigned kind) {
    uint8_t *at = append(c->kernel, &c->lists[KINDS], 1, 1);
    if (at) *at = (uint8_t)kind;
    return at;
}

static bool copy_header(void *to, const char *format, const char *release, const LeanVersion *version) {
    Copy *c = to;
    (void)version;
    if (c->earlier) {
        const char *earlier = c->earlier->release;
        return (!strcmp(format, c->earlier->format) && !release == !earlier &&
                (!release || !strcmp(release, earlier))) || lean_fail(c->kernel, LEAN_FAULT, "compact export");
    }
    c->format = strdup(format);
    c->release = release && *release ? strdup(release) : NULL;
    return (c->format && (c->release || !release || !*release)) ||
        lean_fail(c->kernel, LEAN_RESOURCE, "export record");
}

static LeanRef copy_normalized(Copy *c, const LeanEntry *e, bool from_self, size_t levels_off, size_t text_off) {
    LeanKernel *k = c->kernel;
    unsigned sort = EXPRS;
    LeanTerm term = 0;
    ExprPlace place = {c->lists[KINDS].size, c->lists[WORDS].size, c->lists[CHARACTERS].size};
    bool ok = kind_of_record(c, e->tag | (unsigned)(e->tag == L_LET ? e->nondep : e->binder) << 5);
    switch (e->tag) {
    case L_NAME: case L_NUMBER:
        sort = NAMES;
        ok = ok && mention(c, NAMES, e->left, false) && characters(c, e->text, e->length);
        if (ok && !c->earlier) term = lean_longer_name(k, ((const LeanTerm *)c->terms.at)[e->left - 1], e);
        break;
    case L_PARAM: sort = LEVELS; ok = ok && mention(c, NAMES, e->name, false); break;
    case L_SUCC: sort = LEVELS; ok = ok && mention(c, LEVELS, e->left, false); break;
    case L_MAX: case L_IMAX:
        sort = LEVELS;
        ok = ok && mention(c, LEVELS, e->left, false) && mention(c, LEVELS, e->right, false);
        break;
    case L_VAR: ok = ok && word(c, e->index); break;
    case L_SORT: ok = ok && mention(c, LEVELS, e->left, false); break;
    case L_CONST:
        ok = ok && mention(c, NAMES, e->name, false) && word(c, e->count);
        for (uint32_t i = 0; ok && i < e->count; ++i) {
            LeanRef u = from_self ? ((const uint32_t *)c->lists[WORDS].at)[levels_off + i] : e->levels[i];
            ok = mention(c, LEVELS, u, false);
        }
        if (ok && !c->earlier) ((uint8_t *)c->constants.at)[e->name - 1] = 1;
        break;
    case L_APP: ok = ok && mention(c, EXPRS, e->left, true) && mention(c, EXPRS, e->right, true); break;
    case L_LAM: case L_PI:
        ok = ok && mention(c, NAMES, e->name, false) && mention(c, EXPRS, e->left, true) &&
            mention(c, EXPRS, e->right, true);
        break;
    case L_LET:
        ok = ok && mention(c, NAMES, e->name, false) && mention(c, EXPRS, e->left, true) &&
            mention(c, EXPRS, e->value, true) && mention(c, EXPRS, e->right, true);
        break;
    case L_PROJ:
        ok = ok && mention(c, NAMES, e->name, false) && word(c, e->index) && mention(c, EXPRS, e->left, true);
        break;
    default:
        if (from_self) {
            char *at = word(c, e->length) ? append(k, &c->lists[CHARACTERS], e->length, 1) : NULL;
            if (at && e->length) memcpy(at, (const char *)c->lists[CHARACTERS].at + text_off, e->length);
            ok = ok && (at || !k->status);
        } else ok = ok && characters(c, e->text, e->length);
    }
    if (!ok || !repeated(c)) return 0;
    if (sort == EXPRS && !c->earlier) {
        ExprPlace *slot = append(k, &c->expr_places, 1, sizeof *slot);
        if (!slot) return 0;
        *slot = place;
    }
    return numbered(c, sort, term);
}

static LeanRef copy_entry(void *to, const LeanEntry *e) {
    Copy *c = to;
    if (!e->alias) return copy_normalized(c, e, false, 0, 0);
    if (c->earlier || !e->left || e->left > c->count[EXPRS]) {
        lean_fail(c->kernel, LEAN_FAULT, "compact export");
        return 0;
    }
    ExprPlace ep = ((const ExprPlace *)c->expr_places.at)[e->left - 1];
    Place p = {(const uint8_t *)c->lists[KINDS].at + ep.kind,
               c->lists[WORDS].at ? (const uint32_t *)c->lists[WORDS].at + ep.word : NULL,
               c->lists[CHARACTERS].at ? (const char *)c->lists[CHARACTERS].at + ep.text : NULL};
    LeanEntry target = next_entry(&p);
    return copy_normalized(c, &target, true, ep.word + 2, ep.text);
}

static bool copy_span(Copy *c, unsigned sort, const LeanBlockForm *block, LeanSpan span) {
    bool ok = word(c, span.count);
    for (uint32_t i = 0; ok && i < span.count; ++i) ok = mention(c, sort, block->refs[span.at + i], false);
    return ok;
}

enum { FORM_NUMBERS = 13 };
static bool copy_form(Copy *c, const LeanBlockForm *block, const LeanDeclForm *d) {
    const uint32_t numbers[FORM_NUMBERS] = {d->kind, d->safety, (uint32_t)d->height, (uint32_t)(d->height >> 32),
        d->num_params, d->indices, d->fields, d->ordinal, d->nested, d->motives, d->minors, d->features,
        (uint32_t)(d->declares | d->recursive << 1 | d->reflexive << 2 | d->singleton << 3 | d->regular << 4)};
    bool ok = true;
    for (int i = 0; ok && i < FORM_NUMBERS; ++i) ok = word(c, numbers[i]);
    ok = ok && mention(c, NAMES, d->name, false) && copy_span(c, NAMES, block, d->params) &&
        mention(c, EXPRS, d->type, false) && (d->value ? mention(c, EXPRS, d->value, false) : word(c, 0)) &&
        (d->family ? mention(c, NAMES, d->family, false) : word(c, 0)) &&
        copy_span(c, NAMES, block, d->members) && copy_span(c, NAMES, block, d->ctors) && word(c, d->rules.count);
    const LeanRef *rule = block->refs + d->rules.at;
    for (uint32_t i = 0; ok && i < d->rules.count; ++i, rule += 3)
        ok = mention(c, NAMES, rule[0], false) && word(c, rule[1]) && mention(c, EXPRS, rule[2], false);
    return ok;
}

static bool copy_block(void *to, const LeanBlockForm *block) {
    Copy *c = to;
    bool ok = kind_of_record(c, L_NONE) && word(c, block->families) && word(c, block->constructors) &&
        word(c, block->recursors) && word(c, block->size);
    for (uint32_t i = 0; ok && i < block->size; ++i) ok = copy_form(c, block, &block->decls[i]);
    return ok && repeated(c);
}

static bool open_copy(Copy *c, LeanKernel *k, const Copy *earlier) {
    *c = (Copy){.kernel=k, .earlier=earlier};
    return numbered(c, NAMES, k->anonymous) && numbered(c, LEVELS, 0);
}

static void close_copy(Copy *c) {
    for (int i = 0; i < LISTS; ++i) free(c->lists[i].at);
    for (int i = 0; i < SORTS; ++i) free(c->uses[i].at);
    free(c->stacked.at);
    free(c->expr_places.at);
    free(c->terms.at);
    free(c->constants.at);
    free(c->format);
    free(c->release);
}

/* A place in a copy. */
static Place start_of(const Copy *c) {
    return (Place){c->lists[KINDS].at, c->lists[WORDS].at, c->lists[CHARACTERS].at};
}

static LeanEntry next_entry(Place *p) {
    LeanEntry e = {.tag=(LeanTag)(*p->kind & 31)};
    uint8_t extra = *p->kind++ >> 5;
    const uint32_t *w = p->word;
    switch (e.tag) {
    case L_PARAM: e.name = *w++; break;
    case L_SUCC: case L_SORT: e.left = *w++; break;
    case L_VAR: e.index = *w++; break;
    case L_CONST:
        e.name = *w++;
        e.count = *w++;
        e.levels = w;
        w += e.count;
        break;
    case L_LAM: case L_PI: case L_LET:
        e.name = *w++;
        e.left = *w++;
        if (e.tag == L_LET) {
            e.nondep = extra;
            e.value = *w++;
        } else e.binder = extra;
        e.right = *w++;
        break;
    case L_APP: case L_MAX: case L_IMAX:
        e.left = *w++;
        e.right = *w++;
        break;
    case L_PROJ:
        e.name = *w++;
        e.index = *w++;
        e.left = *w++;
        break;
    default:
        if (e.tag == L_NAME || e.tag == L_NUMBER) e.left = *w++;
        e.length = *w++;
        e.text = p->text;
        p->text += e.length;
    }
    p->word = w;
    return e;
}

/* The spans of the declaration count from BASE. */
static LeanSpan next_span(Place *p, const uint32_t *base, uint32_t width) {
    LeanSpan span = {.count=*p->word++};
    span.at = (uint32_t)(p->word - base);
    p->word += (size_t)span.count * width;
    return span;
}

static LeanDeclForm next_form(Place *p, const uint32_t *base) {
    const uint32_t *w = p->word;
    LeanDeclForm d = {.kind=(LeanDeclKind)w[0], .safety=(LeanSafety)w[1], .height=w[2] | (uint64_t)w[3] << 32,
        .num_params=w[4], .indices=w[5], .fields=w[6], .ordinal=w[7], .nested=w[8], .motives=w[9], .minors=w[10],
        .features=w[11], .declares=w[12] & 1, .recursive=w[12] & 2, .reflexive=w[12] & 4, .singleton=w[12] & 8,
        .regular=w[12] & 16, .name=w[FORM_NUMBERS]};
    p->word += FORM_NUMBERS + 1;
    d.params = next_span(p, base, 1);
    d.type = *p->word++;
    d.value = *p->word++;
    d.family = *p->word++;
    d.members = next_span(p, base, 1);
    d.ctors = next_span(p, base, 1);
    d.rules = next_span(p, base, 3);
    return d;
}

typedef struct {
    Copy *copy;
    CettaQdagSort sorts[SORTS];
    uint32_t *slots[SORTS];
    CettaRecordIndex mentioned; /* the names of the constants */
    List bytes;
} Writer;

/* An expression with a single use can go over the stack if it is on top
 * when this use comes. If something else is, it goes into the bank, and
 * those above it stay as they are. STACK has room for all expressions. */
static void choose_stacked(const Copy *c, uint32_t *stack) {
    uint8_t *stacked = c->stacked.at;
    const uint8_t *end = (const uint8_t *)c->lists[KINDS].at + c->lists[KINDS].size;
    uint32_t size = 0, self = 0;
    for (Place p = start_of(c); p.kind < end;) {
        if (*p.kind == L_NONE) {
            const uint32_t *base = p.word;
            ++p.kind;
            p.word += 4;
            for (uint32_t i = 0; i < base[3]; ++i) next_form(&p, base);
            continue;
        }
        LeanEntry e = next_entry(&p);
        if (e.tag > L_BYTES) continue;
        LeanRef taken[3] = {0};
        if (e.tag == L_APP || e.tag == L_LAM || e.tag == L_PI || e.tag == L_LET) taken[0] = e.right;
        if (e.tag == L_LET) taken[1] = e.value;
        if (e.tag != L_SORT) taken[2] = e.left;
        for (int i = 0; i < 3; ++i) {
            LeanRef x = taken[i];
            if (!x || !stacked[x - 1]) continue;
            while (size && !stacked[stack[size - 1] - 1]) --size;
            if (size && stack[size - 1] == x) --size;
            else stacked[x - 1] = 0;
        }
        if (stacked[self++]) stack[size++] = self;
    }
}

static bool put(Writer *w, const void *bytes, size_t n) {
    void *at = append(w->copy->kernel, &w->bytes, n, 1);
    if (at && n) memcpy(at, bytes, n);
    return at || !w->copy->kernel->status;
}

static bool put_byte(Writer *w, unsigned byte) {
    uint8_t b = (uint8_t)byte;
    return put(w, &b, 1);
}

static bool put_number(Writer *w, uint64_t n) {
    uint8_t bytes[10];
    return put(w, bytes, cetta_qdag_put_uleb(bytes, n));
}

static bool put_text(Writer *w, const char *text, size_t n) {
    return put_number(w, n) && put(w, text, n);
}

static bool put_reference(Writer *w, unsigned sort, LeanRef x) {
    CettaQdagSort *s = &w->sorts[sort];
    uint32_t slot = w->slots[sort][x - 1];
    uint8_t bytes[10];
    bool last = !--((uint32_t *)w->copy->uses[sort].at)[x - 1] && (slot || sort == EXPRS);
    size_t n = cetta_qdag_encode_ref(s, slot, last, bytes);
    cetta_qdag_bank_commit_access(s, slot, last);
    return put(w, bytes, n);
}

static bool stacked(const Writer *w, LeanRef x) { return ((const uint8_t *)w->copy->stacked.at)[x - 1]; }

static bool put_operand(Writer *w, LeanRef x) {
    void *top;
    return stacked(w, x) ? cetta_qdag_pop(&w->sorts[EXPRS], &top) : put_reference(w, EXPRS, x);
}

/* The new entry X, onto the stack or into the bank. */
static bool put_entry(Writer *w, unsigned sort, LeanRef x) {
    CettaQdagSort *s = &w->sorts[sort];
    return (sort == EXPRS && stacked(w, x) ? cetta_qdag_push(s, held(x)) :
            cetta_qdag_bank_save(s, held(x), &w->slots[sort][x - 1])) ||
        lean_fail(w->copy->kernel, LEAN_RESOURCE, "export record");
}

static bool put_expression(Writer *w, const LeanEntry *e, LeanRef x) {
    bool save = !stacked(w, x);
    unsigned general = save ? R_SAVE : 0, from;
    switch (e->tag) {
    case L_VAR:
        if (e->index < 2) return put_byte(w, R_SMALL_VAR | save << 1 | e->index);
        return put_byte(w, R_VAR | general) && put_number(w, e->index);
    case L_SORT: return put_byte(w, R_SORT | general) && put_reference(w, LEVELS, e->left);
    case L_CONST: {
        bool ok = put_byte(w, R_CONST | general) && put_reference(w, NAMES, e->name) && put_number(w, e->count);
        for (uint32_t i = 0; ok && i < e->count; ++i) ok = put_reference(w, LEVELS, e->levels[i]);
        return ok;
    }
    case L_APP: case L_LAM: case L_PI:
        from = !stacked(w, e->left) << 1 | !stacked(w, e->right);
        return put_byte(w, (e->tag == L_APP ? R_APP : e->tag == L_LAM ? R_LAM : R_PI) | save << 2 | from) &&
            (e->tag == L_APP || (put_byte(w, e->binder) && put_reference(w, NAMES, e->name))) &&
            (from ? put_operand(w, e->left) && put_operand(w, e->right) :
                    put_operand(w, e->right) && put_operand(w, e->left));
    case L_LET: {
        const LeanRef parts[] = {e->left, e->value, e->right};
        from = e->nondep;
        for (int i = 0; i < 3; ++i) from |= !stacked(w, parts[i]) << (i + 1);
        bool ok = put_byte(w, R_LET | general) && put_byte(w, from) && put_reference(w, NAMES, e->name);
        for (int i = 3; ok && i--;) ok = from & 2 << i || put_operand(w, parts[i]);
        for (int i = 0; ok && i < 3; ++i) ok = !(from & 2 << i) || put_operand(w, parts[i]);
        return ok;
    }
    case L_PROJ:
        return put_byte(w, R_PROJ | save << 1 | !stacked(w, e->left)) && put_reference(w, NAMES, e->name) &&
            put_number(w, e->index) && put_operand(w, e->left);
    default:
        return put_byte(w, (e->tag == L_NAT ? R_NAT : e->tag == L_STRING ? R_STRING : R_BYTES) | general) &&
            put_text(w, e->text, e->length);
    }
}

static bool put_name_or_level(Writer *w, const LeanEntry *e) {
    switch (e->tag) {
    case L_NAME:
        return put_byte(w, R_NAME | R_SAVE) && put_reference(w, NAMES, e->left) && put_text(w, e->text, e->length);
    case L_NUMBER: {
        int64_t n;
        bool small = tc_number_kind(e->text, e->length, &n) == TC_INTEGER;
        return put_byte(w, (small ? R_NUMBER : R_LARGE_NUMBER) | R_SAVE) && put_reference(w, NAMES, e->left) &&
            (small ? put_number(w, (uint64_t)n) : put_text(w, e->text, e->length));
    }
    case L_PARAM: return put_byte(w, R_PARAM | R_SAVE) && put_reference(w, NAMES, e->name);
    case L_SUCC: return put_byte(w, R_SUCC | R_SAVE) && put_reference(w, LEVELS, e->left);
    default:
        return put_byte(w, (e->tag == L_MAX ? R_MAX : R_IMAX) | R_SAVE) && put_reference(w, LEVELS, e->left) &&
            put_reference(w, LEVELS, e->right);
    }
}

static bool put_references(Writer *w, unsigned sort, const LeanRef *base, LeanSpan span) {
    bool ok = put_number(w, span.count);
    for (uint32_t i = 0; ok && i < span.count; ++i) ok = put_reference(w, sort, base[span.at + i]);
    return ok;
}

static bool put_declaration(Writer *w, const LeanDeclForm *d, const LeanRef *base) {
    unsigned flag = d->safety;
    uint32_t position;
    switch (d->kind) {
    case LD_DEF: flag |= d->regular ? 8 : d->height ? 4 : 0; break;
    case LD_THM:
        flag = cetta_record_find(&w->mentioned, ((const LeanTerm *)w->copy->terms.at)[d->name - 1], &position);
        break;
    case LD_QUOT: flag = d->ordinal; break;
    case LD_FAMILY: flag |= d->recursive << 1 | d->declares << 2 | d->reflexive << 3; break;
    case LD_REC: flag |= d->singleton << 1; break;
    default: break;
    }
    bool ok = put_byte(w, flag);
    if (d->kind == LD_DEF && d->regular) ok = ok && put_number(w, d->height);
    if (d->kind == LD_FAMILY)
        ok = ok && (!d->declares || put_byte(w, d->features)) && put_number(w, d->num_params) &&
            put_number(w, d->indices) && put_number(w, d->nested);
    if (d->kind == LD_CTOR)
        ok = ok && put_number(w, d->num_params) && put_number(w, d->ordinal) && put_number(w, d->fields);
    if (d->kind == LD_REC)
        ok = ok && put_number(w, d->num_params) && put_number(w, d->indices) && put_number(w, d->motives) &&
            put_number(w, d->minors);
    ok = ok && put_reference(w, NAMES, d->name) && put_references(w, NAMES, base, d->params) &&
        put_reference(w, EXPRS, d->type);
    if (d->kind == LD_AXIOM || d->kind == LD_QUOT) return ok;
    if (d->kind == LD_CTOR) return ok && put_reference(w, NAMES, d->family);
    if (d->kind <= LD_OPAQUE) ok = ok && put_reference(w, EXPRS, d->value);
    ok = ok && put_references(w, NAMES, base, d->members);
    if (d->kind == LD_FAMILY) return ok && put_references(w, NAMES, base, d->ctors);
    if (d->kind != LD_REC) return ok;
    ok = ok && put_number(w, d->rules.count);
    const LeanRef *rule = base + d->rules.at;
    for (uint32_t i = 0; ok && i < d->rules.count; ++i, rule += 3)
        ok = put_reference(w, NAMES, rule[0]) && put_number(w, rule[1]) && put_reference(w, EXPRS, rule[2]);
    return ok;
}

static bool put_block(Writer *w, Place *p) {
    static const uint8_t ops[] = {[LD_DEF]=R_DEF, [LD_THM]=R_THM, [LD_OPAQUE]=R_OPAQUE, [LD_AXIOM]=R_AXIOM,
        [LD_FAMILY]=R_INDUCTIVE, [LD_QUOT]=R_QUOT};
    const uint32_t *base = p->word;
    ++p->kind;
    p->word += 4;
    bool ok = put_byte(w, ops[p->word[0]]);
    for (int i = 0; ok && base[0] && i < 3; ++i) ok = put_number(w, base[i]);
    for (uint32_t i = 0; ok && i < base[3]; ++i) {
        LeanDeclForm d = next_form(p, base);
        ok = put_declaration(w, &d, base);
    }
    return ok;
}

/* All records in order. This uses up the counts of the uses, since the last
 * one gives the slot back. */
static bool put_records(Writer *w) {
    Copy *c = w->copy;
    LeanKernel *k = c->kernel;
    const uint8_t *constant = c->constants.at;
    const LeanTerm *terms = c->terms.at;
    uint32_t count[SORTS] = {0};
    for (uint32_t i = 0; i < c->count[NAMES]; ++i)
        if (constant[i] && cetta_record_append(&w->mentioned, terms[i]) == CETTA_GSLT_U32_INDEX_RESOURCE_V1)
            return lean_fail(k, LEAN_RESOURCE, "export index");
    for (int i = 0; i < SORTS; ++i) {
        cetta_qdag_sort_init(&w->sorts[i], 0, 0, false);
        w->slots[i] = calloc((size_t)c->count[i] + 1, sizeof *w->slots[i]);
        if (!w->slots[i]) return lean_fail(k, LEAN_RESOURCE, "export record");
    }
    choose_stacked(c, w->slots[EXPRS]);
    if (!put_entry(w, NAMES, ++count[NAMES]) || !put_entry(w, LEVELS, ++count[LEVELS]) ||
        (c->format && (!put_byte(w, R_META) || !put_text(w, c->format, strlen(c->format)) ||
                       !put_text(w, c->release, c->release ? strlen(c->release) : 0)))) return false;
    const uint8_t *end = (const uint8_t *)c->lists[KINDS].at + c->lists[KINDS].size;
    for (Place p = start_of(c); p.kind < end;) {
        if (*p.kind == L_NONE) {
            if (!put_block(w, &p)) return false;
            continue;
        }
        LeanEntry e = next_entry(&p);
        unsigned sort = e.tag == L_NAME || e.tag == L_NUMBER ? NAMES : e.tag > L_BYTES ? LEVELS : EXPRS;
        LeanRef x = ++count[sort];
        if (!(sort == EXPRS ? put_expression(w, &e, x) : put_name_or_level(w, &e)) || !put_entry(w, sort, x))
            return false;
    }
    return put_byte(w, R_END);
}

/* The frames around what the writer has put together. */
static bool put_frames(Writer *w, char **file, size_t *size) {
    Copy *c = w->copy;
    CettaQdagHeader h = {.profile_id=PROFILE, .version=CETTA_QDAG_VERSION, .nsorts=SORTS};
    for (int i = 0; i < SORTS; ++i) {
        h.max_stack[i] = w->sorts[i].peak_sp;
        h.max_slots[i] = w->sorts[i].peak_slots;
    }
    FILE *out = cetta_open_memstream_v1(file, size, NULL);
    if (!out) return lean_fail(c->kernel, LEAN_RESOURCE, "compact export");
    CettaQdagFrameWriter frames;
    cetta_qdag_fw_open(&frames, out, &h, CETTA_QDAG_DEFAULT_FRAME_BYTES);
    cetta_qdag_fw_put(&frames, w->bytes.at, w->bytes.size);
    bool ok = cetta_qdag_fw_close(&frames, (c->format ? 1 : 0) + c->lists[KINDS].size);
    return (!fclose(out) && ok) || lean_fail(c->kernel, LEAN_RESOURCE, "compact export");
}

/* What was written has to read as the same records. */
static bool read_again(const Copy *earlier, char *file, size_t size) {
    LeanKernel *k = earlier->kernel;
    Copy c;
    size_t records = k->line;
    bool ok = open_copy(&c, k, earlier);
    FILE *in = ok ? fmemopen(file, size, "rb") : NULL;
    LeanReceiver receiver = {.to=&c, .anonymous=1, .zero=1, .header=copy_header, .entry=copy_entry, .block=copy_block};
    LeanSource *s = in ? lean_qdag_open(k, in, &receiver) : NULL;
    k->line = 0;
    ok = s ? s->read(s) && k->line == records : lean_fail(k, LEAN_RESOURCE, "compact export");
    for (int i = 0; ok && i < LISTS; ++i) ok = c.passed[i] == earlier->lists[i].size;
    lean_source_close(s);
    if (in) fclose(in);
    close_copy(&c);
    if (ok || k->status == LEAN_RESOURCE) return ok;
    k->status = LEAN_ACCEPT; /* this is no verdict on the document */
    return lean_fail(k, LEAN_FAULT, "compact export");
}

static bool write_copy(Copy *c, const char *path) {
    LeanKernel *k = c->kernel;
    Writer w = {.copy=c};
    char *file = NULL, error[128];
    size_t size = 0;
    bool ok = put_records(&w) && put_frames(&w, &file, &size);
    for (int i = 0; i < SORTS; ++i) {
        cetta_qdag_sort_free(&w.sorts[i]);
        free(w.slots[i]);
    }
    cetta_record_index_free(&w.mentioned);
    free(w.bytes.at);
    ok = ok && read_again(c, file, size) &&
        (cetta_prepared_artifact_v1_publish(path, (const uint8_t *)file, size, error, sizeof error) ||
         lean_fail(k, LEAN_FAULT, "cannot write compact export"));
    free(file);
    return ok;
}

bool lean_qdag_convert(LeanKernel *k, FILE *input, const char *path) {
    size_t n = strlen(path);
    if (n < 7 || strcmp(path + n - 6, ".leanb")) return lean_fail(k, LEAN_FAULT, "expected FILE.leanb");
    Copy c;
    bool ok = open_copy(&c, k, NULL);
    LeanReceiver receiver = {.to=&c, .anonymous=1, .zero=1, .header=copy_header, .entry=copy_entry, .block=copy_block};
    LeanSource *s = ok ? lean_source_open(k, input, &receiver, false) : NULL;
    ok = s ? s->read(s) : lean_fail(k, LEAN_RESOURCE, "export reader");
    lean_source_close(s);
    ok = ok && write_copy(&c, path);
    close_copy(&c);
    return ok;
}
