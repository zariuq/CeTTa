#include "activation.h"
#include "big_integer.h"

/* SWI external records, version 3, 64-bit words. Offsets count
 * destination words, independent of the layout of CeTTa terms. */
enum {
    RECORD = 0x62, GROUND = 0x10, ONLY_INT = 4, ONLY_ATOM = 8,
    VAR = 1, WIDE_INT = 3, SMALL_INT = 4, STRING = 6, PAIR = 8, NIL = 9,
    LATIN = 11, WIDE = 12, STRUCT = 13, DOUBLE = 14, BACK = 17, BIG = 18, RATIO = 19
};

typedef struct {
    uint8_t *data;
    size_t size, cap;
} Bytes;

static void put(Bytes *b, uint8_t c) {
    PUSH_TEMP(b->data, b->size, b->cap, c);
}
static void natural(Bytes *b, size_t x) {
    unsigned shift = 0;
    for (size_t t = x; t >= 128; t >>= 7)
        shift += 7;
    while (shift) {
        put(b, 128 | (x >> shift));
        shift -= 7;
    }
    put(b, x & 127);
}
static void signed_number(Bytes *b, int64_t x) {
    uint64_t magnitude = x < 0 ? 0 - (uint64_t)x : (uint64_t)x;
    unsigned n = 1;
    while (n < 8 && (magnitude >> (8 * n - 1)))
        ++n;
    put(b, n);
    while (n)
        put(b, (uint64_t)x >> (8 * --n));
}
static void little(Bytes *b, uint64_t x, unsigned width) {
    for (unsigned i = 0; i < width; ++i)
        put(b, x >> (8 * i));
}
static size_t text(Bytes *b, Name s, bool string) {
    size_t count = 0;
    unsigned width = 1;
    for (Name t = s; *t; count++)
        if (pl_code(&t) > 255)
            width = 4;
    if (count > SIZE_MAX / 4 - 1)
        pl_exhausted();
    size_t n = (count + string) * width;
    put(b, string ? STRING : width == 1 ? LATIN : WIDE);
    natural(b, n);
    if (string)
        little(b, width == 1 ? 'B' : 'W', width);
    while (*s)
        little(b, pl_code(&s), width);
    return string ? 3 + n / 8 : 0;
}

/* The number of bytes of X, signed as X is. */
static size_t put_length(Bytes *b, const CettaBigInteger *x) {
    uint64_t bits = 0;
    bool ok = cetta_big_bit_length(x, &bits);
    size_t n = (bits + 7) / 8;
    if (!ok || !n || n > INT32_MAX)
        return 0;
    uint32_t length = cetta_big_sign(x) < 0 ? 0u - (uint32_t)n : (uint32_t)n;
    for (unsigned i = 4; i; --i)
        put(b, length >> (8 * (i - 1)));
    return n;
}
/* These bytes without the sign, the highest one first. */
static bool put_magnitude(Bytes *b, CettaBigInteger *x, size_t n) {
    size_t first = b->size;
    for (size_t i = 0; i < n; ++i)
        put(b, 0);
#if CETTA_BUILD_WITH_GMP
    mpz_export(b->data + first, NULL, 1, 1, 1, 0, x->z);
    return true;
#else
    bool ok = cetta_big_abs(x, x);
    for (size_t i = n; ok && i; --i) {
        b->data[first + i - 1] = cetta_big_mod_u64(x, 256);
        ok = cetta_big_fdiv_2exp(x, x, 8);
    }
    return ok;
#endif
}
static size_t large(Bytes *b, Term *v) {
    CettaBigInteger x;
    cetta_big_init(&x);
    bool ok = pl_tag(v) == INTEGER ? cetta_big_set_i64(&x, pl_i64(v))
                                   : cetta_big_set_atom(&x, pl_leaf_atom(v));
    put(b, BIG);
    size_t n = ok ? put_length(b, &x) : 0;
    ok = n && put_magnitude(b, &x, n);
    cetta_big_free(&x);
    if (!ok)
        pl_exhausted();
    return 3 + (n + 7) / 8;
}
/* Both lengths, and then both numbers. */
static size_t ratio(Pl *p, Bytes *b, Term *v) {
    char *text = pl_raw(&p->scratch, strlen(atom_rational_cstr(pl_leaf_atom(v))) + 1);
    strcpy(text, atom_rational_cstr(pl_leaf_atom(v)));
    char *below = strchr(text, '/');
    *below++ = '\0';
    CettaBigInteger x, y;
    cetta_big_init(&x);
    cetta_big_init(&y);
    bool ok = cetta_big_set_text(&x, text) && cetta_big_set_text(&y, below);
    put(b, RATIO);
    size_t n = ok ? put_length(b, &x) : 0, m = n ? put_length(b, &y) : 0;
    ok = m && put_magnitude(b, &x, n) && put_magnitude(b, &y, m);
    cetta_big_free(&x);
    cetta_big_free(&y);
    if (!ok)
        pl_exhausted();
    return 4 + (n + 7) / 8 + (m + 7) / 8;
}
static bool encode(Pl *p, Term *root, Bytes *header, Bytes *code) {
    if (pl_tag(root) == INTEGER) {
        put(header, RECORD | GROUND | ONLY_INT);
        signed_number(code, pl_i64(root));
        return true;
    }
    if (is_atom(root) || pl_tag(root) == PL_NIL) {
        put(header, RECORD | GROUND | ONLY_ATOM);
        if (is_atom(root))
            text(code, pl_name(root), false);
        else
            put(code, NIL);
        return true;
    }
    Term **todo = NULL;
    size_t pending = 0, cap = 0, vars = 0, words = 0;
    PlMap positions = {0};
    PUSH_TEMP(todo, pending, cap, root);
    while (pending) {
        Term *t = deref(todo[--pending]);
        switch (pl_tag(t)) {
        case VARIABLE: {
            if (t->watched) {
                pl_drop(todo);
                return pl_type(p, "unattributed_variable", t);
            }
            uintptr_t id = (uintptr_t)pl_lookup(&positions, t);
            if (!id)
                pl_remember(p, &positions, t, (void *)(id = ++vars));
            put(code, VAR);
            natural(code, id - 1);
            break;
        }
        case INTEGER:
            if (pl_i64(t) >= -(INT64_C(1) << 55) && pl_i64(t) < (INT64_C(1) << 55)) {
                put(code, SMALL_INT);
                signed_number(code, pl_i64(t));
                break;
            }
            /* fall through */
        case PL_BIGINT:
            words += large(code, t);
            break;
        case PL_FRACTION:
            words += ratio(p, code, t);
            break;
        case REAL: {
            uint64_t bits;
            double f = pl_f64(t);
            memcpy(&bits, &f, sizeof(bits));
            put(code, DOUBLE);
            little(code, bits, 8);
            words += 3;
            break;
        }
        case PL_TEXT_STRING:
            words += text(code, pl_string_spelling(p, t), true);
            break;
        case PL_NIL:
            put(code, NIL);
            break;
        case FUNCTOR:
        case PL_NULLARY: {
            if (is_atom(t)) {
                text(code, pl_name(t), false);
                break;
            }
            uintptr_t at = (uintptr_t)pl_lookup(&positions, t);
            if (at) {
                put(code, BACK);
                natural(code, at - 1);
                break;
            }
            pl_remember(p, &positions, t, (void *)(words + 1));
            if (pl_is_cell(p, t))
                put(code, PAIR);
            else {
                put(code, STRUCT);
                natural(code, pl_arity(t));
                text(code, pl_name(t), false);
            }
            words += pl_arity(t) + 1;
            for (unsigned i = pl_arity(t); i; --i)
                PUSH_TEMP(todo, pending, cap, raw_arg(t, i - 1));
            break;
        }
        case PL_OPAQUE:
            pl_drop(todo);
            return pl_permission(p, "fast_serialize", "blob", t);
        default:
            pl_drop(todo);
            return pl_type(p, "serializable", t);
        }
    }
    pl_drop(todo);
    put(header, RECORD | (vars ? 0 : GROUND));
    natural(header, code->size);
    natural(header, words);
    if (vars)
        natural(header, vars);
    return true;
}

/* Read one record without using a length supplied in the input as
 * an allocation size. Only an already seen compound can be a back
 * reference. Variables are numbered on their first occurrence. */
typedef struct {
    Input *stream;
    Name text;
    size_t left;
    bool bad;
} RecordInput;
static unsigned octet(RecordInput *r) {
    if (r->bad || !r->left) {
        r->bad = true;
        return 0;
    }
    --r->left;
    int c = r->stream ? pl_get(r->stream) : *r->text ? pl_code(&r->text) : EOF;
    if (c < 0 || c > 255) {
        r->bad = true;
        return 0;
    }
    return c;
}
static size_t length_code(RecordInput *r) {
    size_t n = 0;
    unsigned c;
    do {
        c = octet(r);
        if (n > SIZE_MAX / 128 || (c == 128 && !n)) {
            r->bad = true;
            return 0;
        }
        n = n * 128 + (c & 127);
    } while (c & 128);
    return n;
}
static uint64_t get_little(RecordInput *r, unsigned n) {
    uint64_t x = 0;
    for (unsigned i = 0; i < n; ++i)
        x |= (uint64_t)octet(r) << (8 * i);
    return x;
}
static Term *small_number(Pl *p, RecordInput *r) {
    unsigned n = octet(r);
    if (!n || n > 8)
        return NULL;
    uint64_t x = octet(r);
    if (x >= 128)
        x |= UINT64_MAX << 8;
    while (--n)
        x = (x << 8) | octet(r);
    return integer(p, (int64_t)x);
}
static uint32_t get_length(RecordInput *r, bool *negative) {
    uint32_t raw = 0;
    for (unsigned i = 0; i < 4; ++i)
        raw = (raw << 8) | octet(r);
    *negative = raw > INT32_MAX;
    uint32_t n = *negative ? 0u - raw : raw;
    return n > INT32_MAX || n > r->left ? 0 : n;
}
static Atom *get_magnitude(Pl *p, RecordInput *r, uint32_t n, bool negative, Arena *pool) {
    if (!n)
        return NULL;
    Bytes b = {0};
    for (uint32_t i = 0; i < n && !r->bad; ++i)
        put(&b, octet(r));
    if (r->bad || !b.data[0]) {
        pl_drop(b.data);
        return NULL;
    }
    CettaBigInteger x;
    cetta_big_init(&x);
    bool ok = true;
#if CETTA_BUILD_WITH_GMP
    mpz_import(x.z, n, 1, 1, 1, 0, b.data);
#else
    CettaBigInteger digit;
    cetta_big_init(&digit);
    ok = cetta_big_set_i64(&x, 0);
    for (uint32_t i = 0; ok && i < n; ++i)
        ok = cetta_big_set_i64(&digit, b.data[i]) && cetta_big_mul_2exp(&x, &x, 8) &&
             cetta_big_operation(CETTA_EXACT_INTEGER_V1_ADD, &x, &x, &digit);
    cetta_big_free(&digit);
#endif
    pl_drop(b.data);
    if (negative)
        ok = ok && cetta_big_neg(&x, &x);
    Atom *value = ok ? cetta_big_atom(pool, &x) : NULL;
    cetta_big_free(&x);
    if (!value)
        pl_exhausted();
    return value;
}
static Term *big_number(Pl *p, RecordInput *r, size_t *words) {
    bool negative;
    uint32_t n = get_length(r, &negative);
    Atom *value = get_magnitude(p, r, n, negative, p->heap);
    *words += 3 + ((size_t)n + 7) / 8;
    return value ? pl_owned_leaf(p, value) : NULL;
}
static Term *fraction(Pl *p, RecordInput *r, size_t *words) {
    bool negative, wrong;
    uint32_t n = get_length(r, &negative), m = get_length(r, &wrong);
    const Atom *parts[2] = {m ? get_magnitude(p, r, n, negative, &p->scratch) : NULL};
    parts[1] = parts[0] && !wrong ? get_magnitude(p, r, m, false, &p->scratch) : NULL;
    if (!parts[1])
        return NULL;
    PlText text = {0};
    for (unsigned i = 0; i < 2; ++i) {
        char small[24];
        bool fits = parts[i]->ground.gkind == GV_INT;
        if (fits)
            snprintf(small, sizeof(small), "%" PRId64, parts[i]->ground.ival);
        Name digits = fits ? small : atom_bigint_cstr(parts[i]);
        if (i)
            pl_put(&text, "/", 1);
        pl_put(&text, digits, strlen(digits));
    }
    pl_put(&text, "", 1);
    Term *t = pl_fraction(p, text.bytes, false);
    pl_drop(text.bytes);
    *words += 4 + ((size_t)n + 7) / 8 + ((size_t)m + 7) / 8;
    return pl_tag(t) == PL_FRACTION ? t : NULL;
}
static Term *read_text(Pl *p, RecordInput *r, unsigned tag, size_t *words) {
    bool string = tag == STRING;
    if (!string && tag != LATIN && tag != WIDE)
        return NULL;
    size_t n = length_code(r);
    if (r->bad || n > r->left)
        return NULL;
    unsigned width = tag == WIDE ? 4 : 1;
    if (string) {
        *words += 3 + n / 8;
        unsigned c = octet(r);
        if (c == 'W')
            width = 4;
        else if (c != 'B')
            return NULL;
        if (n < width || (width == 4 && get_little(r, 3)))
            return NULL;
        n -= width;
    }
    if (n % width)
        return NULL;
    Bytes b = {0};
    while (n) {
        char part[5];
        uint32_t scalar = get_little(r, width);
        if (r->bad || !pl_utf8(part, scalar)) {
            pl_drop(b.data);
            return NULL;
        }
        for (char *s = part; *s; ++s)
            put(&b, *s);
        n -= width;
    }
    put(&b, 0);
    Term *result = string ? pl_string_text(p, (char *)b.data) : atom(p, (char *)b.data);
    pl_drop(b.data);
    return result;
}
static Term *decode(Pl *p, RecordInput *r) {
    unsigned header = octet(r);
    size_t words = 0;
    if (header == (RECORD | ONLY_ATOM | GROUND)) {
        unsigned tag = octet(r);
        return tag == NIL ? nil(p) : tag == STRING ? NULL : read_text(p, r, tag, &words);
    }
    if (header == (RECORD | ONLY_INT | GROUND))
        return small_number(p, r);
    if (header != RECORD && header != (RECORD | GROUND))
        return NULL;
    size_t length = length_code(r);
    size_t space = length_code(r);
    size_t variables = header == RECORD ? length_code(r) : 0;
    if (r->bad || !length || (header == RECORD && !variables))
        return NULL;
    r->left = length;
    PlMap positions = {0}, names = {0};
    Term *result = NULL, ***todo = NULL;
    size_t pending = 0, cap = 0;
    PUSH_TEMP(todo, pending, cap, &result);
    while (pending) {
        Term **at = todo[--pending], *t = NULL;
        unsigned tag = octet(r);
        switch (tag) {
        case VAR: {
            size_t i = length_code(r);
            if (i >= variables || i > names.len)
                break;
            void *key = (void *)(i + 1);
            if (i == names.len)
                pl_remember(p, &names, key, variable(p));
            t = pl_lookup(&names, key);
            break;
        }
        case STRUCT:
        case PAIR: {
            size_t n = tag == PAIR ? 2 : length_code(r);
            if (n > PL_MAX_ARITY || n > r->left)
                break;
            if (tag == PAIR)
                t = pl_named(p, p->list_cons, 2);
            else {
                unsigned type = octet(r);
                if (type != LATIN && type != WIDE)
                    break;
                Term *name = read_text(p, r, type, &words);
                if (!name)
                    break;
                t = pl_application(p, pl_name(name), n);
            }
            pl_remember(p, &positions, (void *)(words + 1), t);
            words += n + 1;
            while (n)
                PUSH_TEMP(todo, pending, cap, pl_arg_slot(t, --n));
            break;
        }
        case BACK: {
            size_t off = length_code(r);
            if (off < words)
                t = pl_lookup(&positions, (void *)(off + 1));
            break;
        }
        case DOUBLE: {
            uint64_t bits = get_little(r, 8);
            double f;
            memcpy(&f, &bits, sizeof(f));
            t = real(p, f);
            words += 3;
            break;
        }
        case NIL: t = nil(p); break;
        case BIG: t = big_number(p, r, &words); break;
        case RATIO: t = fraction(p, r, &words); break;
        case SMALL_INT:
        case WIDE_INT:
            t = small_number(p, r);
            if (tag == WIDE_INT)
                words += 3;
            break;
        default: t = read_text(p, r, tag, &words);
        }
        if (!t || r->bad || words > space || pending > r->left) {
            pl_drop(todo);
            return NULL;
        }
        *at = t;
    }
    pl_drop(todo);
    return !r->left && space == words && names.len == variables ? result : NULL;
}

bool pl_record(Pl *p, Term *term, Term *data, Stream *stream, bool reading) {
    ArenaMark mark = arena_mark(&p->scratch);
    if (reading) {
        if (!stream && pl_tag(data) != PL_TEXT_STRING)
            return pl_type(p, "string", data);
        RecordInput r = {.stream = stream ? &stream->input : NULL,
                         .text = stream ? NULL : pl_string_spelling(p, data),
                         .left = SIZE_MAX};
        Term *t = decode(p, &r);
        arena_reset(&p->scratch, mark);
        if (!t || r.bad || (r.text && *r.text))
            return stream && pl_error(p, "syntax_error", "external_record", NULL);
        return unify(p, term, t);
    }
    Bytes parts[2] = {0};
    bool ok = encode(p, term, &parts[0], &parts[1]);
    if (ok && stream) {
        for (size_t i = 0; ok && i < 2; ++i)
            ok = pl_put_raw(p, stream, parts[i].data, parts[i].size);
    } else if (ok) {
        Bytes out = {0};
        for (size_t i = 0; i < 2; ++i)
            for (size_t j = 0; j < parts[i].size; ++j) {
                char chars[5];
                pl_utf8(chars, parts[i].data[j]);
                for (char *s = chars; *s; ++s)
                    put(&out, *s);
            }
        put(&out, 0);
        Term *result = pl_string_text(p, (char *)out.data);
        pl_drop(out.data);
        ok = unify(p, data, result);
    }
    pl_drop(parts[0].data);
    pl_drop(parts[1].data);
    arena_reset(&p->scratch, mark);
    return ok;
}

/* A local fast record is a retained snapshot. Its integer spelling is
 * useful as a name only. The arena of the identifier keeps the answer
 * storage alive, and the session that issued it owns the interpretation
 * of references and waiting goals. */
typedef struct {
    CettaAnswerStorage *storage;
    PlStoredTerm value;
} FastRecord;

static void retain_record(void *record) {
    cetta_answer_storage_retain(((FastRecord *)record)->storage);
}

static void release_record(void *record) {
    cetta_answer_storage_release(((FastRecord *)record)->storage);
}

static size_t record_size(void *record) {
    CettaAnswerStorage *storage = ((FastRecord *)record)->storage;
    size_t bytes = arena_accounted_live_bytes(&storage->arena);
    return bytes > SIZE_MAX - sizeof(*storage) ? SIZE_MAX : bytes + sizeof(*storage);
}

bool pl_fast_record(Pl *p, const PlCall *call) {
    if (call->signature->variant) {
        Atom *id = pl_value(p, call->args[0]);
        if (id->kind == ATOM_VAR)
            return pl_instantiation(p);
        FastRecord *r = atom_native_handle_identifier_owner(id, retain_record, release_record);
        if (!r || r->storage->account != p->records)
            return pl_atom_type(p, "address", id);
        return meet(p, call->args[1], pl_restore_term(p, &r->value));
    }
    if (pl_value(p, call->args[1])->kind != ATOM_VAR)
        return false;
    if (p->last_record == INT64_MAX)
        pl_exhausted();
    CettaAnswerStorage *storage = cetta_answer_storage_new(&p->records);
    if (!storage)
        pl_exhausted();
    PlGuard guard;
    pl_enter(p, &guard);
    if (setjmp(guard.jump)) {
        pl_leave(&guard);
        cetta_answer_storage_release(storage);
        pl_exhausted();
    }
    FastRecord *r = pl_raw(&storage->arena, sizeof(*r));
    r->storage = storage;
    r->value = pl_store_term(p, &storage->arena, call->args[0]);
    Atom *id = atom_native_handle_identifier_tracked(&p->run.scan->terms, ++p->last_record,
                                                     r, retain_record, release_record, record_size);
    pl_leave(&guard);
    cetta_answer_storage_release(storage);
    if (!id)
        pl_exhausted();
    return meet(p, call->args[1], id);
}
