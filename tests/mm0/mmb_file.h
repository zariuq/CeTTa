/* mmb_file.h - MMB files (mm0-c/mmb.md) put together command by command, for
 * tests.  A file may be as wrong as the test wants. */
#ifndef TESTS_MM0_MMB_FILE_H
#define TESTS_MM0_MMB_FILE_H

#include "mm0_internal.h"

#include <stdlib.h>
#include <string.h>

typedef struct { uint8_t *data; size_t len, cap; } Buf;

static inline void put(Buf *b, const void *data, size_t n) {
    if (b->len + n > b->cap) {
        b->cap = 2 * (b->len + n) + 64;
        if (!(b->data = realloc(b->data, b->cap))) abort();
    }
    if (n) memcpy(b->data + b->len, data, n);
    b->len += n;
}
/* `n` bytes of a number, least significant first */
static inline void put_uint(Buf *b, uint64_t v, unsigned n) {
    for (unsigned i = 0; i < n; ++i) put(b, &(uint8_t){(uint8_t)(v >> (8 * i))}, 1);
}
static inline void set_uint(Buf *b, size_t at, uint64_t v, unsigned n) {
    for (unsigned i = 0; i < n; ++i) b->data[at + i] = (uint8_t)(v >> (8 * i));
}
static inline void align8(Buf *b) { while (b->len % 8) put_uint(b, 0, 1); }

/* A command, with its operand in as few bytes as possible. */
static inline void command(Buf *b, uint32_t op, uint32_t operand) {
    unsigned size = !operand ? 0 : operand <= 0xFF ? 1 : operand <= 0xFFFF ? 2 : 4;
    put_uint(b, op | (size == 4 ? 0xC0u : size * 0x40u), 1);
    put_uint(b, operand, size);
}
static inline Buf commands(size_t n, const uint32_t *pairs) {
    Buf b = {0};
    for (size_t i = 0; i < n; i += 2) command(&b, pairs[i], pairs[i + 1]);
    return b;
}
/* CMDS(command, operand, command, operand, ...) */
#define CMDS(...) commands(sizeof (uint32_t[]){__VA_ARGS__} / sizeof(uint32_t), (uint32_t[]){__VA_ARGS__})
#define TERM MMB_PROOF_TERM
#define SAVED_TERM MMB_PROOF_TERM_SAVE
#define REF MMB_PROOF_REF
#define DUMMY MMB_PROOF_DUMMY
#define THM MMB_PROOF_THM
#define HYP MMB_PROOF_HYP, 0
#define CONV MMB_PROOF_CONV, 0
#define REFL MMB_PROOF_REFL, 0
#define SORRY MMB_PROOF_SORRY, 0
#define U_TERM MMB_UNIFY_TERM
#define U_REF MMB_UNIFY_REF
#define U_HYP MMB_UNIFY_HYP, 0

/* The types of arguments: a bound variable is number k among the bound ones;
 * another variable depends on the bound ones in `deps`. */
static inline uint64_t bound(uint32_t sort, uint32_t k) {
    return MMB_TYPE_BOUND_BIT | (uint64_t)sort << 56 | UINT64_C(1) << k;
}
static inline uint64_t over(uint32_t sort, uint64_t deps) { return (uint64_t)sort << 56 | deps; }
#define TYPES(...) sizeof (uint64_t[]){__VA_ARGS__} / sizeof(uint64_t), (uint64_t[]){__VA_ARGS__}
#define NO_ARGS 0, NULL

typedef struct { size_t nargs; uint8_t sort; bool def; Buf data; } Entry;
typedef struct { Entry *items; uint32_t count; size_t cap; } Entries;
typedef struct { Buf sorts, proof; Entries terms, theorems; } File;

static inline Entry *entry(Entries *e) {
    if (!MM0_RESERVE(e->items, e->cap, e->count + 1)) abort();
    e->items[e->count] = (Entry){0};
    return &e->items[e->count++];
}
static inline void statement(File *f, uint8_t op, Buf body) {
    put_uint(&f->proof, op | 0xC0u, 1);
    put_uint(&f->proof, 5 + body.len + 1, 4);
    put(&f->proof, body.data, body.len);
    put_uint(&f->proof, MMB_CMD_END, 1);
    free(body.data);
}
static inline uint32_t add_sort(File *f, uint8_t mods) {
    put(&f->sorts, &mods, 1);
    put(&f->proof, (uint8_t[]){MMB_STMT_SORT | 0x40, 2}, 2);
    return (uint32_t)f->sorts.len - 1;
}
/* The types of the arguments, then the type of the result. */
static inline uint32_t add_term(File *f, uint32_t sort, size_t n, const uint64_t *types) {
    Entry *e = entry(&f->terms);
    *e = (Entry){.nargs = n - 1, .sort = (uint8_t)sort};
    for (size_t i = 0; i < n; ++i) put_uint(&e->data, types[i], 8);
    put(&f->proof, (uint8_t[]){MMB_STMT_DEF | 0xC0, 5, 0, 0, 0}, 5);
    return f->terms.count - 1;
}
static inline uint32_t add_def(File *f, uint32_t sort, size_t n, const uint64_t *types, Buf pattern, Buf body) {
    Entry *e = entry(&f->terms);
    *e = (Entry){.nargs = n - 1, .sort = (uint8_t)sort, .def = true};
    for (size_t i = 0; i < n; ++i) put_uint(&e->data, types[i], 8);
    put(&e->data, pattern.data, pattern.len);
    put_uint(&e->data, MMB_CMD_END, 1);
    free(pattern.data);
    statement(f, MMB_STMT_DEF, body);
    return f->terms.count - 1;
}
/* `op`: an axiom or a theorem.  The pattern has the conclusion first and then
 * the hypotheses from the last to the first. */
static inline uint32_t add_thm(File *f, uint8_t op, size_t n, const uint64_t *types, Buf pattern, Buf proof) {
    Entry *e = entry(&f->theorems);
    e->nargs = n;
    for (size_t i = 0; i < n; ++i) put_uint(&e->data, types[i], 8);
    put(&e->data, pattern.data, pattern.len);
    put_uint(&e->data, MMB_CMD_END, 1);
    free(pattern.data);
    statement(f, op, proof);
    return f->theorems.count - 1;
}

static inline void add_entries(Buf *out, size_t table, const Entries *e, bool terms) {
    for (uint32_t i = 0; i < e->count; ++i) {
        const Entry *it = &e->items[i];
        align8(out);
        set_uint(out, table + 8 * (size_t)i, it->nargs, 2);
        if (terms) out->data[table + 8 * (size_t)i + 2] = (uint8_t)(it->sort | (it->def ? 0x80 : 0));
        set_uint(out, table + 8 * (size_t)i + 4, out->len, 4);
        put(out, it->data.data, it->data.len);
        free(it->data.data);
    }
    free(e->items);
}
/* The bytes of the file, which is used up. */
static inline Buf finish(File *f) {
    Buf out = {0};
    put(&out, (uint8_t[40]){'M', 'M', '0', 'B', 1, (uint8_t)f->sorts.len}, 40);
    put(&out, f->sorts.data, f->sorts.len);
    align8(&out);
    size_t terms = out.len;
    for (uint32_t i = 0; i < f->terms.count + f->theorems.count; ++i) put_uint(&out, 0, 8);
    size_t theorems = terms + 8 * (size_t)f->terms.count;
    add_entries(&out, terms, &f->terms, true);
    add_entries(&out, theorems, &f->theorems, false);
    set_uint(&out, 8, f->terms.count, 4);
    set_uint(&out, 12, f->theorems.count, 4);
    set_uint(&out, 16, terms, 4);
    set_uint(&out, 20, theorems, 4);
    set_uint(&out, 24, out.len, 4);
    put(&out, f->proof.data, f->proof.len);
    /* the end, and room for reading an operand past it */
    put(&out, (uint8_t[5]){0}, 5);
    free(f->sorts.data);
    free(f->proof.data);
    *f = (File){0};
    return out;
}

#endif
