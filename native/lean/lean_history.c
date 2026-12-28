/* Observations of an admitted history. The 64-bit hashes preserve
 * the established Lean export format. They are display values only.
 * Proof checking and comparison use exact terms and declaration data. */
#define _GNU_SOURCE
#include "lean_kernel.h"
#include "string_ops.h"
#include "unicode_category15.h"
#include "utf8.h"
#include "native/open_memstream_v1.h"

#include <inttypes.h>
#include <string.h>

const char *lean_decl_kind(LeanDeclKind kind) {
    static const char *const names[] = {"def","thm","opaque","axiom","inductive","ctor","rec","quot"};
    return (unsigned)kind < sizeof(names)/sizeof(*names) ? names[kind] : "const";
}

const char *lean_digits(const LeanKernel *k, LeanTerm number, char small[24], size_t *length) {
    if (tc_kind(k->terms, number) != TC_INTEGER) return tc_bytes(k->terms, number, length);
    *length = (size_t)snprintf(small, 24, "%" PRId64, tc_value(k->terms, number));
    return small;
}

/* A character that shows as itself: no control or format character, no
 * unassigned one and no space but U+0020. */
static bool printable(uint32_t scalar) {
    size_t low = 0, high = CETTA_UNICODE_CATEGORY15_RUNS;
    if (scalar < 0x7f) return scalar >= ' ';
    while (high - low > 1) {
        size_t middle = low + (high - low) / 2;
        if (cetta_unicode_category15_starts[middle] <= scalar) low = middle;
        else high = middle;
    }
    const char *category = cetta_unicode_category15_names[cetta_unicode_category15_values[low]];
    return category[0] != 'C' && category[0] != 'Z';
}

static const char ANONYMOUS[] = "[anonymous]";

/* Two names are never written alike, and what is written can be read again.
 * A component stands between « and » if it is empty or could be taken for a
 * number, for several components or for the anonymous name, or if one of its
 * characters does not show. There a » is written twice, and so is a
 * backslash, which otherwise begins the code of a character. */
static bool component(const LeanKernel *k, LeanTerm x, CettaByteBuffer *out) {
    char digits[24];
    size_t n;
    if (tag(k, x) == L_NUMBER) {
        const char *s = lean_digits(k, second(k, x), digits, &n);
        return cetta_byte_buffer_append(out, s, n);
    }
    const char *s = tc_bytes(k->terms, second(k, x), &n);
    uint32_t scalar = 0, bytes = 1;
    bool numeric = true, quote = n == sizeof ANONYMOUS - 1 && !memcmp(s, ANONYMOUS, n);
    for (size_t i = 0; i < n; i += bytes) {
        if (!cetta_utf8_decode_one((const uint8_t *)s, n, i, &scalar, &bytes)) return false;
        numeric = numeric && scalar >= '0' && scalar <= '9';
        quote = quote || scalar == '.' || scalar == 0xAB || scalar == 0xBB || !printable(scalar);
    }
    if (!quote && !numeric) return cetta_byte_buffer_append(out, s, n);
    bool ok = cetta_byte_buffer_append(out, "«", 2);
    for (size_t i = 0; ok && i < n; i += bytes) {
        ok = cetta_utf8_decode_one((const uint8_t *)s, n, i, &scalar, &bytes);
        if (ok && !printable(scalar)) {
            int length = snprintf(digits, sizeof digits, "\\u{%" PRIx32 "}", scalar);
            ok = cetta_byte_buffer_append(out, digits, (size_t)length);
        } else ok = ok && ((scalar != 0xBB && scalar != '\\') || cetta_byte_buffer_append(out, s+i, bytes)) &&
                    cetta_byte_buffer_append(out, s+i, bytes);
    }
    return ok && cetta_byte_buffer_append(out, "»", 2);
}

static char *lean_display_name(const LeanKernel *k, LeanTerm x) {
    if (!x) return NULL;
    if (x == k->anonymous) return strdup(ANONYMOUS);
    size_t n = 0;
    for (LeanTerm it = x; it != k->anonymous; it = first(k, it)) {
        if (tag(k, it) != L_NUMBER && tag(k, it) != L_NAME) return NULL;
        ++n;
    }
    LeanTerm *components = malloc(n*sizeof(LeanTerm));
    if (!components) return NULL;
    for (size_t i = n; i; --i) { components[i-1] = x; x = first(k, x); }
    CettaByteBuffer result = {0};
    for (size_t i = 0; i < n; ++i) {
        if ((i && !cetta_byte_buffer_append_byte(&result, '.')) || !component(k, components[i], &result)) {
            cetta_byte_buffer_free(&result);
            break;
        }
    }
    free(components);
    return result.bytes;
}

/* What follows a backslash: another one, or the code of a character. */
static bool escaped(const char **at, CettaByteBuffer *out) {
    const char *s = *at;
    uint8_t bytes[4];
    uint32_t scalar = 0;
    if (*s == '\\') {
        *at = s+1;
        return cetta_byte_buffer_append_byte(out, '\\');
    }
    if (strncmp(s, "u{", 2) || s[2] == '}') return false;
    for (s += 2; *s != '}'; ++s) {
        int digit = *s >= '0' && *s <= '9' ? *s - '0' : *s >= 'a' && *s <= 'f' ? *s - 'a' + 10 : -1;
        if (digit < 0 || scalar > 0x10ffff) return false;
        scalar = 16*scalar + (uint32_t)digit;
    }
    *at = s+1;
    return cetta_utf8_scalar_valid(scalar) &&
        cetta_byte_buffer_append(out, (const char *)bytes, cetta_utf8_encode(scalar, bytes));
}

static LeanTerm dotted(LeanKernel *k, const char *s) {
    LeanTerm name = k->anonymous;
    if (!strcmp(s, ANONYMOUS)) return name;
    while (*s) {
        const char *begin = s;
        bool quote = !strncmp(s, "«", 2);
        if (quote) {
            CettaByteBuffer part = {0};
            bool ok = true, closed = false;
            s += 2;
            while (ok && *s) {
                if (!strncmp(s, "»", 2)) {
                    s += 2;
                    if (strncmp(s, "»", 2)) { closed = true; break; }
                }
                if (*s == '\\') {
                    ++s;
                    ok = escaped(&s, &part);
                } else ok = cetta_byte_buffer_append_byte(&part, (uint8_t)*s++);
            }
            if (!closed) { cetta_byte_buffer_free(&part); return 0; }
            name = LEAN_NODE(k, L_NAME, name, tc_string(k->terms, part.bytes ? part.bytes : "", part.len));
            cetta_byte_buffer_free(&part);
        } else {
            s += strcspn(s, ".");
            if (begin == s) return 0;
            size_t n = (size_t)(s-begin);
            if (strspn(begin, "0123456789") == n) {
                if (n > 1 && *begin == '0') return 0;
                name = LEAN_NODE(k, L_NUMBER, name, tc_number(k->terms, begin, n));
            } else name = LEAN_NODE(k, L_NAME, name, tc_string(k->terms, begin, n));
        }
        if (*s && (*s++ != '.' || !*s)) return 0;
    }
    return name;
}

const LeanDecl *lean_history_root(LeanHistory *h, const char *name) {
    LeanKernel *k = &h->kernel;
    LeanTerm x = name && *name ? dotted(k, name) : h->size ? h->roots[h->size-1] : 0;
    return x ? lean_find(k, x) : NULL;
}

typedef struct {
    TcTermMemo done;
    uint64_t *values;
    size_t size, capacity;
} Hashes;

static uint64_t mix(uint64_t a, uint64_t b) {
    return (a ^ b) * UINT64_C(1099511628211);
}

static uint64_t bytes_hash(const LeanKernel *k, uint64_t start, LeanTerm item) {
    size_t n;
    const uint8_t *s = (const uint8_t *)tc_bytes(k->terms, item, &n);
    for (size_t i = 0; i < n; ++i) start = mix(start, s[i]);
    return start;
}

static uint64_t low_word(const LeanKernel *k, LeanTerm literal) {
    if (tc_kind(k->terms, literal) == TC_INTEGER) return (uint64_t)tc_value(k->terms, literal);
    size_t n;
    const char *s = tc_bytes(k->terms, literal, &n);
    uint64_t v = 0;
    for (size_t i = 0; i < n; ++i) v = 10*v+(unsigned)(s[i]-'0');
    return v;
}

static uint64_t known(const Hashes *h, LeanTerm term) {
    return h->values[tc_memo_get(&h->done, term)-1];
}

static bool remember(Hashes *h, LeanTerm term, uint64_t value) {
    if (h->size >= UINT32_MAX) return false;
    if (h->size == h->capacity) {
        size_t n = h->size ? h->size * 2 : 64;
        if (n > SIZE_MAX / sizeof(*h->values)) return false;
        uint64_t *p = realloc(h->values, n * sizeof(*p));
        if (!p) return false;
        h->values = p;
        h->capacity = n;
    }
    h->values[h->size++] = value;
    tc_memo_put(&h->done, term, (uint32_t)h->size);
    return tc_memo_get(&h->done, term) == h->size;
}

/* Traverse the scoped DAG in postorder. The explicit work list is also
 * used by dependency queries on deeply shared terms. */
static bool push(LeanReferences *r, LeanTerm term) {
    if (!term) return true;
    if (r->size == r->capacity) {
        size_t cap = r->capacity ? 2*r->capacity : 64;
        if (cap > SIZE_MAX / sizeof(*r->todo)) return false;
        LeanTerm *p = realloc(r->todo, cap*sizeof(*p));
        if (!p) return false;
        r->todo = p;
        r->capacity = cap;
    }
    r->todo[r->size++] = term;
    return true;
}

static bool hash_expr(const LeanKernel *k, Hashes *h, LeanTerm term) {
    LeanReferences stack = {0};
    bool ok = push(&stack, term);
    while (ok && stack.size) {
        LeanTerm e = stack.todo[stack.size-1];
        if (tc_memo_get(&h->done, e)) { --stack.size; continue; }
        if (e == k->anonymous) {
            ok = remember(h, e, UINT64_C(14695981039346656037));
            continue;
        }
        LeanTerm x = first(k, e), y = second(k, e);
        LeanTag kind = tag(k, e);
        size_t before = stack.size;
#define REQUIRE(t) do { LeanTerm item = (t); if (item && !tc_memo_get(&h->done, item)) ok &= push(&stack, item); } while (0)
        switch (kind) {
        case L_VAR: case L_ZERO: case L_STRING: case L_BYTES: case L_NAT: break;
        case L_PARAM: case L_SUCC: case L_NUMBER: case L_NAME: case L_SORT: REQUIRE(x); break;
        case L_CONST:
            REQUIRE(x);
            for (uint32_t j = 0; j < width(k, y); ++j) REQUIRE(part(k,y,j));
            break;
        case L_LET: REQUIRE(y); /* fall through */
        case L_LAM: case L_PI: REQUIRE(x); REQUIRE(body_of(k,e)); break;
        case L_PROJ: REQUIRE(x); REQUIRE(third(k,e)); break;
        case L_IMAX: case L_MAX: case L_APP: REQUIRE(x); REQUIRE(y); break;
        default: ok = false; break;
        }
#undef REQUIRE
        if (!ok || before != stack.size) continue;
        uint64_t v;
        switch (kind) {
        case L_NAME: v = bytes_hash(k, mix(known(h,x), 1), y); break;
        case L_NUMBER: v = mix(mix(known(h,x), 2), low_word(k,y)); break;
        case L_ZERO: v = 0x11; break;
        case L_SUCC: v = mix(0x22, known(h,x)); break;
        case L_MAX: case L_IMAX: v = mix(mix(kind == L_MAX ? 0x33 : 0x44, known(h,x)), known(h,y)); break;
        case L_PARAM: v = mix(0x55, known(h,x)); break;
        case L_VAR: v = mix(1, index_of(k,x)); break;
        case L_SORT: v = mix(3, known(h,x)); break;
        case L_CONST:
            v = mix(4, known(h,x));
            for (uint32_t j = 0; j < width(k, y); ++j) v = mix(v, known(h, part(k,y,j)));
            break;
        case L_APP: v = mix(mix(5, known(h,x)), known(h,y)); break;
        case L_LAM: case L_PI: v = mix(mix(kind == L_LAM ? 6 : 7, known(h,x)), known(h,body_of(k,e))); break;
        case L_LET: v = mix(mix(mix(8, known(h,x)), known(h,y)), known(h,body_of(k,e))); break;
        case L_NAT: v = mix(9, low_word(k,x)); break;
        case L_STRING: v = bytes_hash(k, 10, x); break;
        case L_BYTES: v = bytes_hash(k, 12, x); break;
        case L_PROJ: v = mix(mix(mix(11, known(h,x)), index_of(k,y)), known(h,third(k,e))); break;
        default: ok = false; continue;
        }
        ok = remember(h, e, v);
        --stack.size;
    }
    free(stack.todo);
    return ok;
}

static bool lean_decl_hashes(const LeanKernel *k, const LeanDecl *d, uint64_t *type, uint64_t *value) {
    Hashes h = {0};
    bool ok = d && d->type && hash_expr(k, &h, d->type) && (!d->value || hash_expr(k, &h, d->value));
    if (ok) {
        *type = known(&h, d->type);
        *value = d->value ? known(&h, d->value) : 0;
    }
    free(h.done.slots);
    free(h.values);
    return ok;
}

void lean_references_free(LeanReferences *r) {
    free(r->seen.slots);
    free(r->todo);
    *r = (LeanReferences){0};
}

static bool dependencies(const LeanKernel *k, LeanReferences *r, const LeanDecl *d) {
    if (!d || !push(r, d->type) || !push(r, d->value)) return false;
    for (uint32_t j = 0; j < width(k, d->ctors); ++j)
        if (!push(r, part(k, d->ctors, j))) return false;
    for (uint32_t j = 0; j < d->rule_count; ++j)
        if (!push(r, d->rules[j].constructor) || !push(r, d->rules[j].value)) return false;
    return true;
}

/* Source-level dependency reports include the values of theorems and
 * opaque definitions. MM0 instead visits individual expression roots
 * and chooses the preceding world facts by declaration block. */
bool lean_collect(const LeanKernel *k, LeanReferences *r, LeanTerm x, bool transitive) {
    bool ok = push(r, x);
    while (ok && r->size) {
        LeanTerm e = r->todo[--r->size];
        if (tc_memo_get(&r->seen, e)) continue;
        tc_memo_put(&r->seen, e, 1);
        if (!tc_memo_get(&r->seen, e)) return false;
        switch (e == k->anonymous ? L_NAME : tag(k, e)) {
        case L_NAME: case L_NUMBER:
            if (transitive) ok = dependencies(k, r, lean_find(k, e));
            break;
        case L_STRING:
            ok = push(r, k->string) && push(r, k->string_of_list) && push(r, k->character) &&
                 push(r, k->char_of_nat) && push(r, k->list) && push(r, k->cons) && push(r, k->nil_ctor);
            /* fall through */
        case L_BYTES:
            if (tag(k, e) == L_BYTES || k->version->has_byte_arrays)
                ok = ok && push(r, k->byte_array) && push(r, k->array_of_list) && push(r, k->byte) &&
                     push(r, k->byte_of_nat) && push(r, k->list) && push(r, k->cons) && push(r, k->nil_ctor);
            /* fall through */
        case L_NAT: ok = ok && push(r, k->nat) && push(r, k->nat_zero) && push(r, k->nat_succ); break;
        case L_CONST: ok = push(r, first(k,e)); break;
        case L_APP: ok = push(r, first(k,e)) && push(r, second(k,e)); break;
        case L_LET: ok = push(r, second(k,e)); /* fall through */
        case L_PI: case L_LAM: ok = ok && push(r, domain(k,e)) && push(r, body_of(k,e)); break;
        case L_PROJ: ok = push(r, first(k,e)) && push(r, third(k,e)); break;
        default: break;
        }
    }
    return ok;
}

void lean_names_free(char **items, size_t count) {
    for (size_t i = 0; i < count; ++i) free(items[i]);
    free(items);
}

static bool lean_axioms(const LeanKernel *k, const LeanDecl *root, char ***names, size_t *count) {
    LeanReferences r = {0};
    *names = NULL;
    *count = 0;
    bool ok = !root || lean_collect(k, &r, root->name, true);
    for (size_t i = 0; ok && i < k->count; ++i)
        if (k->decls[i].kind == LD_AXIOM && (!root || tc_memo_get(&r.seen, k->decls[i].name))) ++*count;
    char **items = *count ? calloc(*count, sizeof(*items)) : NULL;
    if (*count && !items) ok = false;
    size_t written = 0;
    for (size_t i = 0; ok && i < k->count && written < *count; ++i) {
        const LeanDecl *d = k->decls + i;
        if (d->kind == LD_AXIOM && (!root || tc_memo_get(&r.seen, d->name))) {
            items[written] = lean_display_name(k, d->name);
            ok = items[written++] != NULL;
        }
    }
    lean_references_free(&r);
    if (!ok) { lean_names_free(items, written); *count = 0; return false; }
    *names = items;
    return true;
}

LeanHistory *lean_history_new(const CettaLeanCliOpts *opts, const char **error) {
    LeanHistory *h = malloc(sizeof(*h));
    if (h && lean_history_open(h, opts)) return h;
    *error = h ? h->kernel.reason : "history allocation";
    lean_history_free(h);
    return NULL;
}

void lean_history_free(LeanHistory *h) {
    if (h) lean_history_close(h);
    free(h);
}

void lean_history_budget(LeanHistory *h, uint64_t budget) {
    h->budget = budget;
    h->per_declaration = false;
}

LeanHistoryInfo lean_history_info(const LeanHistory *h) {
    return (LeanHistoryInfo){.size=h->size, .added=h->size-h->start, .work=h->total_work,
        .reason=h->kernel.reason};
}

char *lean_history_name(const LeanHistory *h, size_t index) {
    LeanTerm x = index < h->size ? h->roots[index] : index == h->size ? h->attempted : 0;
    return lean_display_name(&h->kernel, x);
}

bool lean_history_lookup(LeanHistory *h, const char *root, LeanDeclaration *out) {
    const LeanDecl *d = lean_history_root(h, root);
    if (!d || !out) return d != NULL;
    if (!lean_decl_hashes(&h->kernel, d, &out->type, &out->proof)) return false;
    out->has_proof = d->value != 0;
    out->kind = lean_decl_kind(d->kind);
    out->name = lean_display_name(&h->kernel, d->name);
    return out->name != NULL;
}

bool lean_history_axioms(LeanHistory *h, const char *root, char ***names, size_t *count) {
    const LeanDecl *d = lean_history_root(h, root);
    return d && lean_axioms(&h->kernel, d, names, count);
}

void lean_observation_free(LeanObservation *out) {
    free(out->attempted);
    free(out->root.name);
    lean_names_free(out->axioms, out->naxioms);
    *out = (LeanObservation){0};
}

/* A document can be checked over an already admitted prefix. A temporary
 * branch uses the same term store under the owner's lock. Copy the public
 * answer before closing the scope, even on a failed or interrupted load.
 * The work charged to the session includes all attempts. */
LeanVerdict lean_history_check(LeanHistory *h, FILE *input, bool extend, LeanObservation *out) {
    LeanKernel *k = &h->kernel;
    size_t count = k->count, roots = h->size, collect_at = h->collect_at;
    uint8_t quot = k->quot_seen;
    const LeanVersion *version = k->version;
    LeanVerdict verdict = lean_history_read(h, input, &(CettaLeanCliOpts){0});
    *out = (LeanObservation){.added=h->size-roots};
    if (verdict != LEAN_ACCEPT) {
        out->attempted = lean_history_name(h, h->size);
        out->reason = k->reason;
    } else if (h->size && (!lean_history_lookup(h, NULL, &out->root) ||
                           !lean_history_axioms(h, NULL, &out->axioms, &out->naxioms))) {
        verdict = LEAN_RESOURCE;
        out->reason = "declaration observations";
    }
    if (!extend) {
        lean_restore(k, count, quot);
        k->version = version;
        k->status = LEAN_ACCEPT;
        k->reason = NULL;
        k->conflict = 0;
        k->checked = k->line = k->work = k->proofs = 0;
        h->size = h->start = roots;
        h->attempted = 0;
        h->elapsed_ms = 0;
        /* Discarded declarations need not raise the collection threshold
         * of every subsequent sibling. */
        if (h->collect_at > collect_at) h->collect_at = collect_at;
    }
    return verdict;
}

static void json_text(FILE *f, const char *s) {
    if (!s) { fputs("null", f); return; }
    fputc('"', f);
    for (const unsigned char *p = (const unsigned char *)s; *p; ++p) {
        if (*p < 32) fprintf(f, "\\u%04x", (unsigned)*p);
        else {
            if (*p == '"' || *p == '\\') fputc('\\', f);
            fputc(*p, f);
        }
    }
    fputc('"', f);
}

static void json_name(FILE *f, const LeanKernel *k, LeanTerm x) {
    char *name = lean_display_name(k, x);
    json_text(f, name);
    free(name);
}

void lean_history_print_stats(FILE *f, const LeanHistory *h) {
    const LeanKernel *k = &h->kernel;
    const LeanReadStats *s = &h->stats;
    fprintf(f, "(LeanStats declarations=%zu proofs=%" PRIu64 " work=%" PRIu64 " terms=%zu"
            " peak_terms=%zu collections=%zu max_block_proofs=%" PRIu64 " max_proofs_line=%zu"
            " max_block_work=%" PRIu64 " max_work_line=%zu",
            k->checked, k->proofs, k->work, k->terms ? tc_terms_live(k->terms) : 0,
            s->peak_terms, s->collections, s->max_proofs, s->max_proofs_line,
            s->max_work, s->max_work_line);
    if (s->waves_par || s->waves_serial || s->wave_barriers) {
        fprintf(f, " waves_par=%zu items_par=%zu waves_serial=%zu items_serial=%zu"
                   " barriers=%zu wave_wall_ms=%" PRIu64,
                s->waves_par, s->items_par, s->waves_serial, s->items_serial,
                s->wave_barriers, s->wave_wall_us / 1000u);
        fprintf(f, " wave_workers=%zu waves_fallback=%zu", s->wave_workers, s->waves_fallback);
    }
    if (s->region_batches || s->region_resets) {
        fprintf(f, " region_batches=%zu region_items=%zu region_resets=%zu"
                   " region_nodes_dropped=%" PRIu64 " region_peak_nodes=%" PRIu64
                   " region_wall_ms=%" PRIu64,
                s->region_batches, s->region_items, s->region_resets,
                s->region_nodes_dropped, s->region_peak_nodes, s->region_wall_us / 1000u);
    }
    fputs(" max_work_name=", f);
    json_name(f, k, s->max_work_name);
    fputs(")\n", f);
}

/* Show the two heads at the failed comparison without unfolding either
 * term for display. In particular a discarded argument stays unforced. */
static void comparison_head(FILE *f, LeanKernel *k, LeanTerm x) {
    uint32_t n;
    LeanTerm head = lean_spine(k, x, &n), a = first(k, head);
    fputc('{', f);
    switch (tag(k, head)) {
    case L_CONST:
        fputs("\"constant\":", f);
        json_name(f, k, a);
        break;
    case L_VAR: fprintf(f, "\"local\":%u", index_of(k, a)); break;
    case L_SORT: {
        uint32_t level = 0;
        while (tag(k, a) == L_SUCC) { a = first(k, a); ++level; }
        if (a == k->zero) fprintf(f, "\"sort\":%u", level);
        else fputs("\"sort\":\"symbolic\"", f);
        break;
    }
    case L_NAT:
        fputs("\"nat\":\"", f);
        tc_print(k->terms, a, f);
        fputc('"', f);
        break;
    case L_PROJ:
        fputs("\"family\":", f);
        json_name(f, k, a);
        fprintf(f, ",\"field\":%u", index_of(k, second(k, head)));
        break;
    case L_PI: fputs("\"form\":\"forall\"", f); break;
    case L_LAM: fputs("\"form\":\"lambda\"", f); break;
    default: fputs("\"form\":\"term\"", f); break;
    }
    if (n) fprintf(f, ",\"arguments\":%u", n);
    fputc('}', f);
}

char *lean_history_explain(LeanHistory *h, const char *root, bool last_input, LeanVerdict *status) {
    const char *const names[] = {"accepted", "rejected", "declined", "fault", "resource"};
    LeanKernel *k = &h->kernel;
    LeanVerdict verdict = last_input ? k->status : LEAN_ACCEPT;
    const char *reason = last_input ? k->reason : NULL;
    uint64_t type = 0, proof = 0;
    size_t n = 0;
    char **axioms = NULL, *label = NULL;
    const LeanDecl *d = NULL;
    if (verdict == LEAN_ACCEPT) {
        d = lean_history_root(h, root);
        if (!d && root && *root) {
            verdict = LEAN_FAULT;
            reason = "requested root absent";
        } else if (d && (!(label = lean_display_name(k, d->name)) || !lean_decl_hashes(k, d, &type, &proof) ||
                         !lean_axioms(k, d, &axioms, &n))) {
            verdict = LEAN_RESOURCE;
            reason = "declaration observations";
        }
    }
    char *text = NULL;
    size_t length = 0;
    FILE *f = cetta_open_memstream_v1(&text, &length, NULL);
    if (f) {
        fprintf(f, "{\"verdict\":\"%s\",\"line\":%zu,\"checked\":%zu,\"proofs\":%" PRIu64
                ",\"reason\":", names[verdict], k->line, k->checked, k->proofs);
        json_text(f, reason ? reason : "checked");
        if (last_input && verdict && h->attempted) {
            fputs(",\"attempted\":", f);
            json_name(f, k, h->attempted);
        }
        if (last_input && verdict == LEAN_REFUSE && k->conflict) {
            fputs(",\"comparison_heads\":[", f);
            comparison_head(f, k, part(k, k->conflict, 0));
            fputc(',', f);
            comparison_head(f, k, part(k, k->conflict, 1));
            fputc(']', f);
        }
        if (last_input && *h->digest) fprintf(f, ",\"input_sha256\":\"%s\"", h->digest);
        fputs(",\"root\":", f);
        json_text(f, label);
        fputs(",\"root_type_hash\":", f);
        if (d && !verdict) fprintf(f, "\"%016" PRIx64 "\"", type); else fputs("null", f);
        fputs(",\"root_proof_hash\":", f);
        if (d && d->value && !verdict) fprintf(f, "\"%016" PRIx64 "\"", proof); else fputs("null", f);
        fprintf(f, ",\"decl_count\":%zu,\"work\":%" PRIu64 ",\"elapsed_ms\":%.3f,\"axioms\":[",
                last_input ? h->size-h->start : h->size, last_input ? k->work : h->total_work, h->elapsed_ms);
        bool has_sorry = false, has_trust = false;
        for (size_t i = 0; i < n; ++i) {
            has_sorry |= !strcmp(axioms[i], "sorryAx");
            has_trust |= !strcmp(axioms[i], "Lean.trustCompiler");
            if (i) fputc(',', f);
            json_text(f, axioms[i]);
        }
        fprintf(f, "],\"has_sorryAx\":%s,\"has_trustCompiler\":%s}",
                has_sorry ? "true" : "false", has_trust ? "true" : "false");
        bool error = ferror(f);
        if (fclose(f) || error) { free(text); text = NULL; }
    }
    free(label);
    lean_names_free(axioms, n);
    *status = text ? verdict : LEAN_RESOURCE;
    return text;
}
