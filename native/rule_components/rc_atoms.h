/* rc_atoms.h - MeTTa atoms as module data: the "atoms" representation of a sort (rulec's
 * (rep SORT atoms INT STRING SYMBOL EXPRESSION)).
 *
 * A value of an atoms sort is
 *   - an application of one of the sort's constructors: a heap term tagged with the constructor (a
 *     nullary constructor: its static header);
 *   - an integer: an immediate when it lies in [-2^62, 2^62), else a byte string of its eight bytes
 *     (little-endian two's complement) tagged INT; one spelling per integer, so equal integers are
 *     equal values;
 *   - a string: a byte string tagged STRING;
 *   - a symbol that is no constructor of the sort: a byte string of its name tagged SYMBOL;
 *   - an expression that is no application of a constructor of the sort: a heap term tagged
 *     EXPRESSION whose children are all its elements, the head first.
 * A literal of the rules (a nullary constructor named by a decimal integer or a quoted string) is read
 * through the sort's view as that constructor and built as the integer or string it names.
 *
 * The run's source (rulec's (atoms-source SORT CONS CP NIL)): bytes the host sets with
 * rc_atoms_set_source, read as the list (CONS (CP n) ...) ending in NIL of their Unicode scalars
 * (UTF-8; a byte that is not UTF-8 read as U+DC80..U+DCFF, so every list reads back to its bytes).  A
 * cursor is a nonempty suffix of it: a word (position << 3 | 2) the collector neither moves nor scans;
 * the empty suffix is NIL itself.  The views read a cursor as its first cell, (CONS (CP n) rest), the
 * scalar and the rest decoded when they are read; equality reads it as the list it stands for.
 * Equality is structural (rc_atoms_equal); two values are equal exactly when they are the same atom.
 * Label: trusted (the representation is one to one on atoms; the views read it back). */
#ifndef RC_ATOMS_H
#define RC_ATOMS_H
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#include "src/utf8.h"
#include "src/byte_source.h"

#define RC_FLAG_FLOAT 4u
#define RC_FLAG_BIGINT 8u
#define RC_FLAG_BOOL 16u
#define RC_FLAG_ATOM_SUBTYPE (RC_FLAG_FLOAT | RC_FLAG_BIGINT | RC_FLAG_BOOL)
/* a symbol's byte string that carries its symbol's id in the session's table, in the four bytes after
 * its payload (rc_cetta_bridge.h's shared symbol terms) */
#define RC_FLAG_SYMBOL_ID 128u
static inline uint32_t rc_atoms_symbol_id(const T *x) {
    uint32_t id;
    memcpy(&id, (const uint8_t *)x->k + ((x->n + 7u) & ~7u), 4);
    return id;
}

#define RC_ATOMS_IMM(v) ((T *)(uintptr_t)(((uint64_t)(int64_t)(v) << 1) | 1u))
/* X, known to be a heap term, as the compiler may not trace it: a value the views read is sometimes a
 * constant word (an immediate, a static header) on a path the tests already left, where GCC's bounds
 * analysis would read the object the constant names */
static inline __attribute__((always_inline)) const T *rc_atoms_heap(const T *x) { __asm__("" : "+r"(x)); return x; }
#define RC_ATOMS_INT(x) ((int64_t)((intptr_t)(x)) >> 1)
static inline bool rc_atoms_fits(int64_t v) { return v >= -(INT64_C(1) << 62) && v < (INT64_C(1) << 62); }

/* the integer V; INTC is the sort's INT constructor */
T *rc_atoms_int(uint16_t intc, int64_t v);
/* whether X is an integer, and its value */
static inline bool rc_atoms_int_of(const T *x, uint16_t intc, int64_t *v) {
    if (RC_IS_IMM(x)) { *v = RC_ATOMS_INT(x); return true; }
    if (!RC_IS_HEAP(x)) return false;
    x = rc_atoms_heap(x);
    if (!(x->flags & RC_FLAG_BYTES) || (x->flags & RC_FLAG_ATOM_SUBTYPE) || x->tag != intc || x->n != 8) return false;
    uint64_t u = 0;
    for (int i = 7; i >= 0; i--) u = (u << 8) | rc_bytes(x)[i];
    *v = (int64_t)u;
    return true;
}
/* lossless grounded payloads carried as RC_FLAG_BYTES heap atoms (GC-transparent) */
T *rc_atoms_float(uint16_t tag, double v);
static inline bool rc_atoms_float_of(const T *x, double *v) {
    if (!RC_IS_HEAP(x)) return false;
    x = rc_atoms_heap(x);
    if (!(x->flags & RC_FLAG_FLOAT) || x->n != 8) return false;
    memcpy(v, rc_bytes(x), 8);
    return true;
}
T *rc_atoms_bigint(uint16_t tag, const uint8_t *b, size_t n);
static inline bool rc_atoms_bigint_of(const T *x, const uint8_t **b, size_t *n) {
    if (!RC_IS_HEAP(x)) return false;
    x = rc_atoms_heap(x);
    if (!(x->flags & RC_FLAG_BIGINT)) return false;
    *b = rc_bytes(x);
    *n = x->n;
    return true;
}
T *rc_atoms_bool(uint16_t tag, bool v);
static inline bool rc_atoms_bool_of(const T *x, bool *v) {
    if (!RC_IS_HEAP(x)) return false;
    x = rc_atoms_heap(x);
    if (!(x->flags & RC_FLAG_BOOL) || x->n != 1) return false;
    *v = rc_bytes(x)[0] != 0;
    return true;
}
/* Sequences.  An expression value (tagged EXPRESSION) is one of
 *   flat   its elements its children;
 *   slice  (RC_FLAG_SEQ_SLICE) the elements k[1] to k[1] + k[2] of the flat expression k[0] (the two
 *          numbers immediates);
 *   cons   (RC_FLAG_SEQ_CONS) the element k[0] before the elements of the sequence k[1], k[2] of them
 *          in all (an immediate);
 *   text   (RC_FLAG_SEQ_STR) the code points of the string k[0] from its byte k[1] on, k[2] of them,
 *          each a string of one code point (generalized UTF-8), made when it is read.
 * Slices, cons cells and texts are what the sequence operations of a module of MeTTa functions make
 * (rc_metta_ops.h: decons-atom and cons-atom in constant time, str:codepoints of a long text in
 * place); every reader of atoms here reads them as the expression of their elements. */
/* (RC_FLAG_SEQ_SLICE, RC_FLAG_SEQ_CONS, RC_FLAG_SEQ_STR: rc_rt.h) */
static inline bool rc_seq_node(const T *x) {
    return RC_IS_HEAP(x) && !(x->flags & RC_FLAG_BYTES) && (x->flags & RC_FLAG_SEQ);
}
/* the number of elements of an expression node (flat, slice, cons or text) */
static inline uint32_t rc_seq_len(const T *x) {
    if (!rc_seq_node(x)) return x->n;
    return (uint32_t)RC_ATOMS_INT(x->k[2]);
}
T *rc_atoms_bytes(uint16_t tag, const uint8_t *b, size_t n);
/* a text's element: the shared one-character strings of ASCII, when the module has them (its CeTTa
 * bridge sets them), else a string of the code point's bytes */
static T *rc_atoms_ascii_term[128];
static inline T *rc_seq_str_char(const T *str, uint32_t pos, uint32_t *width) {
    const uint8_t *b = rc_bytes(str);
    uint32_t w = 1u, scalar = b[pos];
    if (scalar < 128u) { *width = 1u; if (rc_atoms_ascii_term[scalar]) return rc_atoms_ascii_term[scalar]; }
    else (void)cetta_utf8_decode_one_in(b, str->n, pos, &scalar, &w, true);
    *width = w;
    return rc_atoms_bytes(str->tag, b + pos, w);
}
/* the byte after the first N code points of a text from byte POS */
static inline uint32_t rc_seq_str_skip(const T *str, uint32_t pos, uint32_t n) {
    const uint8_t *b = rc_bytes(str);
    for (uint32_t i = 0; i < n; i++) {
        uint32_t w = 1u, scalar;
        if (b[pos] >= 128u) (void)cetta_utf8_decode_one_in(b, str->n, pos, &scalar, &w, true);
        pos += w;
    }
    return pos;
}
typedef struct { const T *cons; const T *base; uint32_t i, end; const T *str; uint32_t left; } RcSeqIt;
static inline void rc_seq_it(RcSeqIt *it, const T *x) {
    it->cons = NULL; it->base = NULL; it->str = NULL; it->i = it->end = it->left = 0;
    if (rc_seq_node(x) && (x->flags & RC_FLAG_SEQ_CONS)) { it->cons = x; return; }
    if (rc_seq_node(x) && (x->flags & RC_FLAG_SEQ_STR)) {
        it->str = x->k[0];
        it->i = (uint32_t)RC_ATOMS_INT(x->k[1]);
        it->left = (uint32_t)RC_ATOMS_INT(x->k[2]);
        return;
    }
    if (rc_seq_node(x)) {
        it->base = x->k[0];
        it->i = (uint32_t)RC_ATOMS_INT(x->k[1]);
        it->end = it->i + (uint32_t)RC_ATOMS_INT(x->k[2]);
        return;
    }
    it->base = x; it->end = x->n;
}
static inline bool rc_seq_next(RcSeqIt *it, T **elem) {
    if (it->cons) {
        *elem = it->cons->k[0];
        const T *rest = it->cons->k[1];
        if (rc_seq_node(rest) && (rest->flags & RC_FLAG_SEQ_CONS)) it->cons = rest;
        else rc_seq_it(it, rest);
        return true;
    }
    if (it->str) {
        if (!it->left) return false;
        uint32_t w;
        *elem = rc_seq_str_char(it->str, it->i, &w);
        it->i += w;
        it->left--;
        return true;
    }
    if (it->base && it->i < it->end) { *elem = it->base->k[it->i++]; return true; }
    return false;
}
/* the first element of an expression node with at least one */
static inline T *rc_seq_first(const T *x) {
    if (rc_seq_node(x)) {
        if (x->flags & RC_FLAG_SEQ_CONS) return x->k[0];
        if (x->flags & RC_FLAG_SEQ_STR) { uint32_t w; return rc_seq_str_char(x->k[0], (uint32_t)RC_ATOMS_INT(x->k[1]), &w); }
        return x->k[0]->k[RC_ATOMS_INT(x->k[1])];
    }
    return x->k[0];
}

/* a byte string tagged TAG (STRING or SYMBOL): rc_atoms_bytes, declared above */
/* equality as atoms */
bool rc_atoms_equal(const T *a, const T *b);
/* head-apart: two expressions headed by different symbols (lib/host_terms.metta) */
bool rc_atoms_head_apart(const T *a, const T *b, const char *names, const uint32_t *ctor_name_off, uint16_t symc, uint16_t exprc);

/* ---- the run's source ---- */
typedef CettaByteSource RcAtomsSource;
extern RC_HEAP_LOCAL RcAtomsSource rc_atoms_source;
/* the module's CONS, CP and NIL (set by its rc_components_init) */
void rc_atoms_source_ctors(uint16_t cons, uint16_t cp, uint16_t nil);
static inline void rc_atoms_set_source(const uint8_t *bytes, size_t len) {
    rc_atoms_source = (RcAtomsSource){.bytes=bytes, .len=len};
}
static inline bool rc_atoms_is_cursor(const T *x) { return ((uintptr_t)x & 7u) == 2u; }
static inline size_t rc_atoms_cursor_pos(const T *x) { return (size_t)((uintptr_t)x >> 3); }
/* Inline fast path for atom equality: handles identical pointers (excluding floats/NaN),
 * non-cursor immediate mismatches, and 1-child non-bytes/non-seq constructor applications
 * whose child is an immediate (e.g. codepoint wrappers), falling back to rc_atoms_equal. */
static inline bool rc_atoms_eq_inline(const T *a, const T *b) {
    if (a == b) {
        if (!RC_IS_HEAP(a) || !(a->flags & RC_FLAG_FLOAT)) return true;
        return rc_atoms_equal(a, b);
    }
    if (!RC_IS_HEAP(a) || !RC_IS_HEAP(b)) {
        if (rc_atoms_is_cursor(a) || rc_atoms_is_cursor(b)) return rc_atoms_equal(a, b);
        return false;
    }
    if (!((a->flags | b->flags) & (RC_FLAG_BYTES | RC_FLAG_ATOM_SUBTYPE | RC_FLAG_SEQ)) &&
        a->n == 1u && b->n == 1u && RC_IS_IMM(a->k[0])) {
        return a->tag == b->tag && a->k[0] == b->k[0];
    }
    return rc_atoms_equal(a, b);
}
/* the suffix of the source from byte POS (a scalar's start): a cursor, or NIL at the end */
T *rc_atoms_cursor(size_t pos);
/* a cursor's first scalar, as (CP n), and the rest */
T *rc_atoms_cursor_head(const T *x);
T *rc_atoms_cursor_tail(const T *x);
/* the scalar at byte POS of the source (POS < len) and the bytes it takes */
size_t rc_atoms_scalar_at(size_t pos, uint32_t *scalar);
#endif
