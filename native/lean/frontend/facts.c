/* What this kernel has accepted, by what it says. A fact is the digest of a statement with all that it means: each
 * constant in it counts with a digest of its own, down to the first inductive types. So it does not matter which
 * module or which file it stands in, and when anything below a statement changes, it is another fact.
 *
 * A theorem is a fact once a proof of its statement was accepted that rests on no other axioms than Lean's three.
 * A definition is one with its value. */
#include "native/lean/frontend/facts.h"
#include "native_sha256.h"

#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

enum { DIGEST = 32 };
typedef uint8_t Digest[DIGEST];

/* ---- The record: a table of digests in a file, which all programs with this kernel share. ----
 * An entry is a digest and nothing else, so a damaged one matches nothing. Two programs can write to one place at the
 * same time. Then one of the two facts is lost, and somebody checks it again. */

static struct { int file; Digest *entry; size_t room, filled; char *path; dev_t device; ino_t inode; } table = {.file = -1};

static size_t first_place(const uint8_t *digest, size_t room) {
    uint64_t h;
    memcpy(&h, digest, sizeof h);
    return (size_t)h & (room - 1);
}
static bool empty(const uint8_t *digest) {
    static const Digest none;
    return !memcmp(digest, none, DIGEST);
}
/* The place of a digest, or the empty one where it belongs. A damaged table can have neither. */
static uint8_t *place(Digest *entry, size_t room, const uint8_t *digest) {
    size_t i = first_place(digest, room);
    for (size_t n = 0; n < room; ++n, i = (i + 1) & (room - 1))
        if (empty(entry[i]) || !memcmp(entry[i], digest, DIGEST)) return entry[i];
    return NULL;
}

static void close_table(void) {
    if (table.entry) munmap(table.entry, table.room * DIGEST);
    if (table.file >= 0) close(table.file);
    table.file = -1;
    table.entry = NULL;
    table.room = table.filled = 0;
}

static bool open_table(void) {
    enum { SMALLEST = 1 << 14, SAMPLE = 1 << 12 };
    struct stat s;
    bool writable = true;
    int file = open(table.path, O_RDWR | O_CREAT | O_CLOEXEC, 0644);
    if (file < 0) {
        writable = false;
        file = open(table.path, O_RDONLY | O_CLOEXEC);
    }
    if (file < 0) return false;
    if (writable && !fstat(file, &s) && !s.st_size && ftruncate(file, (off_t)SMALLEST * DIGEST)) writable = false;
    const size_t room = !fstat(file, &s) && s.st_size > 0 ? (size_t)s.st_size / DIGEST : 0;
    void *bytes = room >= SMALLEST && !(room & (room - 1)) && (size_t)s.st_size == room * DIGEST ?
        mmap(NULL, room * DIGEST, PROT_READ, MAP_SHARED, file, 0) : MAP_FAILED;
    if (bytes == MAP_FAILED) {
        close(file);
        return false;
    }
    if (!writable) {
        close(file);
        file = -1;
    }
    table.file = file;
    table.entry = bytes;
    table.room = room;
    table.device = s.st_dev;
    table.inode = s.st_ino;
    /* The digests are spread evenly. So a part of the table shows how full it is. */
    for (size_t i = 0; i < SAMPLE; ++i) table.filled += !empty(table.entry[i]);
    table.filled = table.filled * (room / SAMPLE);
    return true;
}

bool lean_facts_open(const char *path) {
    close_table();
    free(table.path);
    return (table.path = strdup(path)) && open_table();
}

/* Has another program put a wider table in the place of this one? Then that one counts. */
static bool renew(void) {
    struct stat s;
    if (!table.path || stat(table.path, &s) || (s.st_ino == table.inode && s.st_dev == table.device)) return false;
    close_table();
    return open_table();
}

/* A table of twice the size takes the place of this one. */
static void grow(void) {
    char beside[4200];
    const size_t room = 2 * table.room;
    Digest *wider = calloc(room, DIGEST);
    if (!wider || snprintf(beside, sizeof beside, "%s.%ld", table.path, (long)getpid()) >= (int)sizeof beside) {
        free(wider);
        return;
    }
    for (size_t i = 0; i < table.room; ++i)
        if (!empty(table.entry[i])) memcpy(place(wider, room, table.entry[i]), table.entry[i], DIGEST);
    int file = open(beside, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0644);
    bool good = file >= 0;
    for (size_t at = 0; good && at < room * DIGEST;) {
        ssize_t n = write(file, (const char *)wider + at, room * DIGEST - at);
        good = n > 0;
        if (good) at += (size_t)n;
    }
    if (file >= 0) good = !close(file) && good;
    free(wider);
    if (good && !rename(beside, table.path)) {
        close_table();
        (void)open_table();
    } else if (file >= 0) unlink(beside);
}

static bool on_record(const uint8_t *digest) {
    const uint8_t *p = table.entry ? place(table.entry, table.room, digest) : NULL;
    return p && !empty(p);
}

static void put_on_record(const uint8_t *digest) {
    (void)renew();
    if (table.file < 0) return;
    if (2 * (table.filled + 1) > table.room) grow();
    if (table.file < 0) return;
    const uint8_t *p = place(table.entry, table.room, digest);
    /* A full disk is an answer here. With a mapping that can be written it would end the program. */
    if (p && empty(p) && pwrite(table.file, digest, DIGEST, p - table.entry[0]) == DIGEST) ++table.filled;
}

/* ---- The digests of the constants of a kernel ---- */

typedef struct {
    Digest digest, fact;
    bool standard;               /* it rests on no other axioms than Lean's three */
} Constant;

typedef struct { uint32_t stamp, number; } Seen;

/* No term is kept here from one question to the next: the kernel gives the place of a term away that it does not need. */
typedef struct {
    LeanFacts base;
    LeanKernel *kernel;
    Constant *constants;         /* as the declarations of the kernel stand */
    size_t count, room, published;
    size_t block, block_end;     /* the declarations whose digest is computed, if they come together */
    LeanTerm params;             /* of the declaration at hand */
    uint8_t *text;
    size_t length, text_room;
    Seen *seen;                  /* the numbers of the terms in the text */
    size_t seen_room;
    uint32_t stamp, terms;
    LeanTerm *waiting;
    size_t waiting_room;
    bool standard, good;
    /* The last declaration that was looked up, and the place where it stands if the kernel adds it. */
    struct { size_t place; LeanDecl decl; Digest fact; bool good, standard; } asked;
} Facts;

static bool widen(Facts *f, void **memory, size_t *room, size_t needed, size_t size) {
    size_t wider = *room ? *room : 1024;
    while (wider < needed) wider *= 2;
    char *grown = realloc(*memory, wider * size);
    if (!grown) return f->good = false;
    memset(grown + *room * size, 0, (wider - *room) * size);
    *memory = grown;
    *room = wider;
    return true;
}
static inline bool reserve(Facts *f, void **memory, size_t *room, size_t needed, size_t size) {
    return needed <= *room || widen(f, memory, room, needed, size);
}

static void put(Facts *f, const void *bytes, size_t length) {
    if (!reserve(f, (void **)&f->text, &f->text_room, f->length + length, 1)) return;
    memcpy(f->text + f->length, bytes, length);
    f->length += length;
}
static inline void put_byte(Facts *f, uint8_t byte) {
    if (reserve(f, (void **)&f->text, &f->text_room, f->length + 1, 1)) f->text[f->length++] = byte;
}
/* Seven bits in each byte. The last one is below 128. */
static inline void put_number(Facts *f, uint64_t n) {
    if (!reserve(f, (void **)&f->text, &f->text_room, f->length + 10, 1)) return;
    for (; n > 127; n >>= 7) f->text[f->length++] = (uint8_t)(n | 128);
    f->text[f->length++] = (uint8_t)n;
}
static void put_bytes(Facts *f, const void *bytes, size_t length) {
    put_number(f, length);
    put(f, bytes, length);
}
static void put_string(Facts *f, LeanTerm x) {
    size_t length = 0;
    const char *bytes = tc_bytes(f->kernel->terms, x, &length);
    if (bytes) put_bytes(f, bytes, length);
    else f->good = false;
}
static void put_digits(Facts *f, LeanTerm x) {
    char few[24];
    size_t length = 0;
    const char *digits = lean_digits(f->kernel, x, few, &length);
    if (digits) put_bytes(f, digits, length);
    else f->good = false;
}
static void put_name(Facts *f, LeanTerm name) {
    const LeanKernel *k = f->kernel;
    for (; name != k->anonymous && f->good; name = first(k, name)) {
        const LeanTag kind = tag(k, name);
        put_byte(f, (uint8_t)kind);
        if (kind == L_NAME) put_string(f, second(k, name));
        else if (kind == L_NUMBER) put_digits(f, second(k, name));
        else f->good = false;
    }
    put_byte(f, L_NONE);
}

static void start(Facts *f) {
    f->length = 0;
    f->terms = 0;
    f->good = f->standard = true;
    if (++f->stamp) return;
    memset(f->seen, 0, f->seen_room * sizeof *f->seen);
    f->stamp = 1;
}
static void finish(Facts *f, uint8_t *out) {
    CettaNativeSha256 sha;
    cetta_native_sha256_init(&sha);
    cetta_native_sha256_update(&sha, f->text, f->length);
    cetta_native_sha256_finish(&sha, out);
}

/* A constant stands for its digest, and one that is declared together with this one for its place among them. */
static void put_constant(Facts *f, LeanTerm name) {
    const LeanDecl *d = lean_find(f->kernel, name);
    const size_t i = d ? (size_t)(d - f->kernel->decls) : SIZE_MAX;
    if (i < f->count) {
        put_byte(f, 1);
        put(f, f->constants[i].digest, DIGEST);
        f->standard = f->standard && f->constants[i].standard;
    } else if (d && i >= f->block && i < f->block_end) {
        put_byte(f, 2);
        put_number(f, i - f->block);
    } else f->good = false;
}

static inline uint32_t number(const Facts *f, LeanTerm x) {
    return x < f->seen_room && f->seen[x].stamp == f->stamp ? f->seen[x].number : 0;
}

/* The terms that stand in a term, but not the levels of a constant. */
static unsigned parts_of(const LeanKernel *k, LeanTerm x, LeanTag kind, LeanTerm *parts) {
    switch (kind) {
    case L_SUCC: case L_SORT: parts[0] = first(k, x); return 1;
    case L_MAX: case L_IMAX: case L_APP: parts[0] = first(k, x); parts[1] = second(k, x); return 2;
    case L_LAM: case L_PI: parts[0] = first(k, x); parts[1] = body_of(k, x); return 2;
    case L_LET: parts[0] = first(k, x); parts[1] = second(k, x); parts[2] = body_of(k, x); return 3;
    case L_PROJ: parts[0] = third(k, x); return 1;
    default: return 0;
    }
}

/* What a term says apart from its parts. */
static void put_head(Facts *f, LeanTerm x, LeanTag kind) {
    const LeanKernel *k = f->kernel;
    put_byte(f, (uint8_t)kind);
    switch (kind) {
    case L_ZERO: case L_SUCC: case L_SORT: case L_MAX: case L_IMAX: case L_APP: case L_LAM: case L_PI: case L_LET: return;
    case L_VAR: put_number(f, index_of(k, x)); return;
    case L_PARAM: /* A theorem is used at the levels that stand in this order. */
        for (uint32_t i = 0; i < width(k, f->params); ++i)
            if (part(k, f->params, i) == first(k, x)) { put_number(f, i); return; }
        f->good = false;
        return;
    case L_CONST: put_constant(f, first(k, x)); return;
    case L_PROJ:
        put_constant(f, first(k, x));
        put_number(f, index_of(k, second(k, x)));
        return;
    /* A literal means what the library says of these constants. */
    case L_BYTES: {
        const LeanTerm used[] = {k->nat, k->list, k->byte, k->byte_of_nat, k->byte_array, k->array_of_list};
        for (size_t i = 0; i < sizeof used / sizeof *used; ++i) put_constant(f, used[i]);
        put_string(f, first(k, x));
        return;
    }
    case L_STRING: {
        const LeanTerm used[] = {k->nat, k->list, k->character, k->char_of_nat, k->string, k->string_of_list};
        for (size_t i = 0; i < sizeof used / sizeof *used; ++i) put_constant(f, used[i]);
        put_string(f, first(k, x));
        return;
    }
    case L_NAT:
        put_constant(f, k->nat);
        put_digits(f, first(k, x));
        return;
    default: f->good = false;
    }
}

/* Writes a term behind its parts, each one once, and then the number of the whole. A part is named by its distance.
 * The kernel has each term once, and so the text is always the same for the same term. */
static void put_term(Facts *f, LeanTerm whole) {
    const LeanKernel *k = f->kernel;
    size_t n = 0;
    if (!whole) { f->good = false; return; }
    if (!reserve(f, (void **)&f->waiting, &f->waiting_room, 1, sizeof *f->waiting)) return;
    f->waiting[n++] = whole;
    while (n && f->good) {
        const LeanTerm x = f->waiting[n - 1];
        if (number(f, x)) { --n; continue; }
        const LeanTag kind = tag(k, x);
        const LeanTerm levels = kind == L_CONST ? second(k, x) : 0;
        const uint32_t used = levels ? width(k, levels) : 0;
        LeanTerm parts[3];
        const unsigned count = parts_of(k, x, kind, parts);
        const size_t before = n;
        if (!reserve(f, (void **)&f->waiting, &f->waiting_room, n + count + used, sizeof *f->waiting) ||
            !reserve(f, (void **)&f->seen, &f->seen_room, (size_t)x + 1, sizeof *f->seen)) return;
        for (unsigned i = count; i-- > 0;) if (!number(f, parts[i])) f->waiting[n++] = parts[i];
        for (uint32_t i = used; i-- > 0;) if (!number(f, part(k, levels, i))) f->waiting[n++] = part(k, levels, i);
        if (n > before) continue;
        put_head(f, x, kind);
        for (unsigned i = 0; i < count; ++i) put_number(f, f->terms - number(f, parts[i]));
        if (kind == L_CONST) put_number(f, used);
        for (uint32_t i = 0; i < used; ++i) put_number(f, f->terms - number(f, part(k, levels, i)));
        f->seen[x] = (Seen){f->stamp, ++f->terms};
        --n;
    }
    put_byte(f, L_NONE);
    put_number(f, number(f, whole));
}

/* A fact: a statement, and the value of a definition. */
static bool digest_of(Facts *f, const LeanDecl *d, uint8_t *out) {
    start(f);
    f->params = d->params;
    put_bytes(f, f->kernel->version->format, strlen(f->kernel->version->format));
    put_byte(f, (uint8_t)d->kind);
    put_number(f, width(f->kernel, d->params));
    put_term(f, d->type);
    if (d->kind == LD_DEF) put_term(f, d->value);
    if (f->good) finish(f, out);
    return f->good;
}

/* The constant itself: a fact with a name. */
static void name_digest(Facts *f, LeanTerm name, uint8_t kind, const uint8_t *fact, uint8_t *out) {
    f->length = 0;
    put_byte(f, kind);
    put(f, fact, DIGEST);
    put_name(f, name);
    if (f->good) finish(f, out);
}

static LeanTerm family_members(const LeanKernel *k, const LeanDecl *d) {
    if (d->kind != LD_CTOR) return d->kind == LD_FAMILY || d->kind == LD_REC ? d->members : 0;
    const LeanDecl *family = lean_find(k, d->family);
    return family ? family->members : 0;
}

/* Families with their constructors and recursors have one digest together. */
static size_t digest_families(Facts *f) {
    const LeanKernel *k = f->kernel;
    const size_t from = f->count;
    const LeanTerm members = k->decls[from].members;
    size_t to = from;
    Digest all;
    start(f);
    while (to < k->count && family_members(k, &k->decls[to]) == members) ++to;
    f->block = from;
    f->block_end = to;
    put_bytes(f, k->version->format, strlen(k->version->format));
    for (size_t i = from; i < to; ++i) {
        const LeanDecl *d = &k->decls[i];
        f->params = d->params;
        put_byte(f, (uint8_t)d->kind);
        put_name(f, d->name);
        put_number(f, width(k, d->params));
        put_number(f, d->num_params);
        put_number(f, d->indices);
        put_number(f, d->fields);
        put_number(f, d->ordinal);
        put_number(f, d->features);
        if (d->kind == LD_CTOR) put_constant(f, d->family);
        put_term(f, d->type);
        if (d->kind != LD_REC) continue;
        put_number(f, d->motives);
        put_number(f, d->minors);
        put_number(f, d->singleton);
        put_number(f, d->rule_count);
        for (uint32_t j = 0; j < d->rule_count; ++j) {
            put_constant(f, d->rules[j].constructor);
            put_number(f, d->rules[j].fields);
            put_term(f, d->rules[j].value);
        }
    }
    if (f->good) finish(f, all);
    f->block = f->block_end = 0;
    const bool standard = f->good && f->standard;
    for (size_t i = from; i < to; ++i) {
        Constant *c = &f->constants[i];
        *c = (Constant){.standard = standard};
        if (standard) name_digest(f, k->decls[i].name, (uint8_t)k->decls[i].kind, all, c->digest);
        c->standard = standard && f->good;
    }
    return to;
}

/* Does a proof rest on no other axioms than Lean's three? */
static bool is_standard(Facts *f, LeanTerm proof) {
    const LeanKernel *k = f->kernel;
    size_t n = 0;
    if (!proof) return false;
    start(f);
    if (!reserve(f, (void **)&f->waiting, &f->waiting_room, 1, sizeof *f->waiting)) return false;
    f->waiting[n++] = proof;
    while (n && f->good && f->standard) {
        const LeanTerm x = f->waiting[--n];
        if (number(f, x)) continue;
        const LeanTag kind = tag(k, x);
        LeanTerm parts[3];
        const unsigned count = parts_of(k, x, kind, parts);
        if (!reserve(f, (void **)&f->waiting, &f->waiting_room, n + count, sizeof *f->waiting) ||
            !reserve(f, (void **)&f->seen, &f->seen_room, (size_t)x + 1, sizeof *f->seen)) return false;
        f->seen[x] = (Seen){f->stamp, 1};
        if (kind == L_CONST || kind == L_PROJ || kind == L_STRING || kind == L_BYTES || kind == L_NAT) {
            f->length = 0;
            put_head(f, x, kind);
        }
        for (unsigned i = 0; i < count; ++i) f->waiting[n++] = parts[i];
    }
    return f->good && f->standard;
}

/* Is this the name SPACE.LAST, or LAST alone? */
static bool is_called(const LeanKernel *k, LeanTerm name, const char *space, const char *last) {
    size_t length = 0;
    const char *bytes = tag(k, name) == L_NAME && name != k->anonymous ? tc_bytes(k->terms, second(k, name), &length) : NULL;
    if (!bytes || length != strlen(last) || memcmp(bytes, last, length)) return false;
    return space ? is_called(k, first(k, name), NULL, space) : first(k, name) == k->anonymous;
}
/* This kernel admits an axiom of these names only with the statement that Lean gives it. */
static bool is_standard_axiom(const LeanKernel *k, LeanTerm name) {
    return is_called(k, name, NULL, "propext") || is_called(k, name, "Classical", "choice") || is_called(k, name, "Quot", "sound");
}

/* Between the question and the answer the kernel gives no term away, and a term of a declaration stays where it is. */
static bool was_asked(const Facts *f, const LeanDecl *d) {
    const LeanDecl *a = &f->asked.decl;
    return f->asked.place == f->count && a->kind == d->kind && a->name == d->name && a->params == d->params &&
           a->type == d->type && a->value == d->value;
}

static void digest_new_constants(Facts *f) {
    LeanKernel *k = f->kernel;
    f->good = true;
    if (!reserve(f, (void **)&f->constants, &f->room, k->count, sizeof *f->constants)) return;
    while (f->count < k->count) {
        const LeanDecl *d = &k->decls[f->count];
        Constant *c = &f->constants[f->count];
        if (d->kind == LD_FAMILY) {
            f->count = digest_families(f);
            continue;
        }
        *c = (Constant){0};
        bool good;
        if (was_asked(f, d)) {
            memcpy(c->fact, f->asked.fact, DIGEST);
            good = f->good = f->asked.good;
            f->standard = f->asked.standard;
        } else good = digest_of(f, d, c->fact);
        c->standard = good && f->standard;
        if (good) name_digest(f, d->name, (uint8_t)d->kind, c->fact, c->digest);
        good = good && f->good;
        if (d->kind == LD_AXIOM) c->standard = c->standard && is_standard_axiom(k, d->name);
        else if (d->kind == LD_THM || d->kind == LD_OPAQUE)
            c->standard = c->standard && (d->on_record || is_standard(f, d->value));
        c->standard = c->standard && good;
        ++f->count;
    }
}

static bool known(LeanFacts *base, const LeanDecl *d) {
    Facts *f = (Facts *)base;
    digest_new_constants(f);
    f->asked.place = f->count;
    f->asked.decl = *d;
    f->asked.good = digest_of(f, d, f->asked.fact);
    f->asked.standard = f->standard;
    return f->asked.good && f->asked.standard && (on_record(f->asked.fact) || (renew() && on_record(f->asked.fact)));
}

LeanFacts *lean_facts_of(LeanKernel *k) {
    Facts *f = table.entry ? calloc(1, sizeof *f) : NULL;
    if (!f) return NULL;
    f->base.known = known;
    f->kernel = k;
    f->asked.place = SIZE_MAX;
    return &f->base;
}

void lean_facts_free(LeanFacts *base) {
    Facts *f = (Facts *)base;
    if (!f) return;
    free(f->constants);
    free(f->text);
    free(f->seen);
    free(f->waiting);
    free(f);
}

void lean_facts_publish(LeanFacts *base) {
    Facts *f = (Facts *)base;
    if (!f) return;
    LeanKernel *k = f->kernel;
    /* What was taken back while the kernel read is no declaration any more. */
    if (f->count > k->count) f->count = k->count;
    if (f->published > k->count) f->published = k->count;
    digest_new_constants(f);
    f->asked.place = SIZE_MAX;
    for (; f->published < f->count; ++f->published) {
        const LeanDecl *d = &k->decls[f->published];
        const Constant *c = &f->constants[f->published];
        if (c->standard && !d->on_record && (d->kind == LD_DEF || d->kind == LD_THM || d->kind == LD_OPAQUE)) put_on_record(c->fact);
    }
}
