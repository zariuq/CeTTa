/* A reader may need the source of a numbered row long after entering
 * its term. Dense, immutable forms need neither a pattern index nor a
 * permanent host atom per field. Only words and bytes survive a call.
 *
 * An optional index suggests last uses. The reader supplies the stream
 * and implicit roots and decides which candidates it may release.
 * This storage has no access to the logical environment. */
#include "../mam/cetta_mam_decimal_uses.h"

enum { INPUT_PAGE = 4096, INPUT_WORDS = 128 };
#define INPUT_TAG (UINT32_C(1) << 30)

typedef struct {
    uint32_t at[INPUT_PAGE + 1];
    uint32_t *words, capacity;
} InputPage;

typedef struct {
    CettaMamDecimalUses uses;
    InputPage **pages;
    size_t capacity;
    uint32_t count, first, through, sent;
    bool opaque_batch;
} InputRows;

static void input_rows_free(InputRows *rows) {
    for (size_t i = 0; i < rows->capacity; ++i) {
        if (rows->pages[i]) free(rows->pages[i]->words);
        free(rows->pages[i]);
    }
    free(rows->pages);
    cetta_mam_uses_free(&rows->uses);
}

static bool input_nat(const Atom *a, uint32_t *n) {
    if (a->kind != ATOM_GROUNDED || a->ground.gkind != GV_INT ||
        a->ground.ival < 0 || a->ground.ival > UINT32_MAX) return false;
    *n = (uint32_t)a->ground.ival;
    return true;
}

/* The tag occupies the upper two bits. A form outside this fragment
 * stays with the reader, including large and open expressions. */
static bool input_pack(const Atom *a, uint32_t *words, uint32_t *len, unsigned depth) {
    if (*len >= INPUT_WORDS || depth > 8 || a->name_key ||
        (a->structural_facts & (ATOM_STRUCTURAL_HAS_NATIVE_HANDLE_ID |
          ATOM_STRUCTURAL_HAS_INTERNAL_TAG | ATOM_STRUCTURAL_HAS_RATIONAL))) return false;
    uint32_t n;
    if (input_nat(a, &n) && n < INPUT_TAG) words[(*len)++] = n;
    else if (a->kind == ATOM_SYMBOL && atom_symbol_current_id(a) < INPUT_TAG)
        words[(*len)++] = INPUT_TAG | atom_symbol_current_id(a);
    else if (a->kind == ATOM_EXPR && a->expr.len < INPUT_WORDS) {
        words[(*len)++] = 2 * INPUT_TAG | (uint32_t)a->expr.len;
        for (CettaExprLen i = 0; i < a->expr.len; ++i)
            if (!input_pack(a->expr.elems[i], words, len, depth + 1)) return false;
    } else if (is_string(a) && a->ground.slen <= 4 * (INPUT_WORDS - *len - 1)) {
        n = (uint32_t)a->ground.slen;
        words[(*len)++] = 3 * INPUT_TAG | n;
        if (n) {
            words[*len + (n - 1) / 4] = 0;
            memcpy(words + *len, a->ground.sval, n);
            *len += (n + 3) / 4;
        }
    } else return false;
    return true;
}

/* Only input_pack writes the page. A form cannot straddle pages. */
static Atom *input_unpack(Arena *a, const uint32_t **p) {
    uint32_t word = *(*p)++, n = word & (INPUT_TAG - 1);
    switch (word >> 30) {
    case 0: return atom_int(a, n);
    case 1: return atom_symbol_id(a, n);
    case 2: {
        Atom **items = n ? arena_alloc(a, n * sizeof(*items)) : NULL;
        for (uint32_t i = 0; i < n; ++i) items[i] = input_unpack(a, p);
        return atom_expr(a, items, n);
    }
    default: {
        Atom *text = atom_string_n(a, (const char *)*p, n);
        *p += (n + 3) / 4;
        return text;
    }
    }
}

static bool input_push(InputRows *r, const uint32_t *words, uint32_t len) {
    uint32_t page = r->count / INPUT_PAGE, i = r->count % INPUT_PAGE;
    if (r->count == UINT32_MAX) return false;
    if (page == r->capacity) {
        size_t cap = r->capacity ? 2 * r->capacity : 16;
        InputPage **p = realloc(r->pages, cap * sizeof(*p));
        if (!p) return false;
        memset(p + r->capacity, 0, (cap - r->capacity) * sizeof(*p));
        r->pages = p;
        r->capacity = cap;
    }
    if (!r->pages[page]) r->pages[page] = calloc(1, sizeof(InputPage));
    InputPage *p = r->pages[page];
    if (!p) return false;
    uint32_t end = p->at[i] + len;
    if (end > p->capacity) {
        uint32_t cap = p->capacity ? 2 * p->capacity : 4 * INPUT_PAGE;
        uint32_t *next = realloc(p->words, cap * sizeof(*next));
        if (!next) return false;
        p->words = next;
        p->capacity = cap;
    }
    if (len) memcpy(p->words + p->at[i], words, len * sizeof(*words));
    p->at[i + 1] = end;
    ++r->count;
    return true;
}

/* Every integer in a retained form may be a reference. Edges point to
 * smaller row numbers, so one backwards walk closes the retained set.
 * An earlier batch has already retained all its later mentions. */
static void input_pin(InputRows *r, uint32_t n) {
    if (n < r->uses.capacity) r->uses.last[n] = UINT32_MAX;
}

/* An external form is kept by the caller, but can mention earlier
 * rows. Keep those edges too. If the form is not a small tree we
 * can always leave this batch in the owner's table. */
static void input_external(InputRows *r, const Atom *a, uint32_t row,
                           unsigned depth, unsigned *left) {
    if (!*left || depth > 8) { r->opaque_batch = true; return; }
    --*left;
    uint32_t n;
    if (input_nat(a, &n) && n < row) input_pin(r, n);
    if (a->kind == ATOM_EXPR)
        for (CettaExprLen i = 0; i < a->expr.len && !r->opaque_batch; ++i)
            input_external(r, a->expr.elems[i], row, depth + 1, left);
}

static void input_cut(InputRows *r, uint32_t line) {
    if (r->opaque_batch) {
        r->first = r->count;
        r->opaque_batch = false;
    }
    for (uint32_t n = r->count; n > r->first;) {
        --n;
        if (!cetta_mam_uses_later(&r->uses, n, line)) continue;
        const InputPage *p = r->pages[n / INPUT_PAGE];
        uint32_t i = n % INPUT_PAGE;
        for (uint32_t j = p->at[i]; j < p->at[i+1];) {
            uint32_t word = p->words[j++];
            if (word < INPUT_TAG && word < n) input_pin(r, word);
            else if ((word >> 30) == 3) j += ((word & (INPUT_TAG - 1)) + 3) / 4;
        }
    }
    r->through = line;
    r->sent = r->first;
    r->first = r->count;
}

static Atom *input_batch(Arena *a, InputRows *r) {
    Atom **items = arena_alloc(a, INPUT_PAGE * sizeof(*items));
    uint32_t len = 0;
    while (r->sent < r->first && len < INPUT_PAGE) {
        uint32_t n = r->sent++;
        if (!cetta_mam_uses_later(&r->uses, n, r->through))
            items[len++] = atom_int(a, n);
    }
    return atom_expr(a, items, len);
}

static Atom *input_operation(Arena *a, InputRows *r, Atom *op, char *error, size_t capacity) {
    if (op->kind != ATOM_EXPR || !op->expr.len) goto bad;
    Atom **v = op->expr.elems;
    uint32_t n;
    if (op->expr.len == 2 && atom_is_symbol(v[0], "scan") && is_string(v[1]) &&
        !r->uses.sealed && !r->count) {
        if (!cetta_mam_uses_feed(&r->uses, v[1]->ground.sval, v[1]->ground.slen)) goto full;
    } else if (op->expr.len == 1 && atom_is_symbol(v[0], "finish") &&
               !r->uses.sealed && !r->count) {
        if (!cetta_mam_uses_seal(&r->uses)) goto full;
    } else if (op->expr.len == 3 && atom_is_symbol(v[0], "put") &&
               input_nat(v[1], &n) && n == r->count) {
        uint32_t words[INPUT_WORDS], len = 0;
        bool packed = input_pack(v[2], words, &len, 0);
        if (!input_push(r, words, packed ? len : 0)) goto full;
        if (!packed) {
            unsigned left = INPUT_WORDS;
            input_external(r, v[2], n, 0, &left);
            return atom_symbol(a, "external");
        }
    } else if (op->expr.len == 2 && atom_is_symbol(v[0], "at") &&
               input_nat(v[1], &n) && n < r->count) {
        const InputPage *p = r->pages[n / INPUT_PAGE];
        uint32_t i = n % INPUT_PAGE;
        if (p->at[i] == p->at[i+1]) return atom_symbol(a, "external");
        const uint32_t *at = p->words + p->at[i];
        return atom_expr2(a, atom_symbol(a, "row"), input_unpack(a, &at));
    } else if (op->expr.len == 2 && atom_is_symbol(v[0], "keep") &&
               input_nat(v[1], &n) && n < r->count) {
        input_pin(r, n);
    } else if (op->expr.len == 2 && atom_is_symbol(v[0], "cut") &&
               input_nat(v[1], &n) && n >= r->through && n < UINT32_MAX &&
               r->uses.sealed && r->sent == r->first) {
        input_cut(r, n);
        return input_batch(a, r);
    } else if (op->expr.len == 1 && atom_is_symbol(v[0], "more"))
        return input_batch(a, r);
    else goto bad;
    return atom_symbol(a, "stored");
bad:
    snprintf(error, capacity, "invalid input row operation or position");
    return NULL;
full:
    snprintf(error, capacity, "input row index exhausted");
    return NULL;
}

#undef INPUT_TAG
