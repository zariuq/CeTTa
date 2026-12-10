/* rc_metta_ops.h - MeTTa's grounded operations on rulec's atoms representation, the primitives
 * of a module compiled from MeTTa functions (native/gslt_rulec_direct_v1.c, the C target's
 * functions: each operation a block of the module's binding table).
 *
 * Included inside a module instance's translation unit after rc_cetta_bridge.h.  The operations
 * are those of CeTTa's PeTTa lane, whose programs the functions are:
 *   - the atoms' structure: cons-atom, decons-atom, car-atom, cdr-atom, size-atom, index-atom,
 *     get-metatype, get-type, is-member (an expression is any expression value: a constructor
 *     application of the module, read as its head symbol and its children, or another expression);
 *   - booleans: the values true and false (a MeTTa boolean is a grounded atom on the PeTTa lane,
 *     whatever its spelling), and the truth of a value, %true or %false, which a conditional's
 *     rules dispatch on;
 *   - numbers: + - * on integers of any size (big_integer.h) and on floats, and the orders;
 *   - the operations of lib/str, lib/float and lib/integer, by name, on atoms: the native tables
 *     of str_natives.h, float_natives.h and integer_natives.h, a refusal the Error atom the
 *     library gives on the PeTTa lane; lib/binary's through its module's call;
 *   - the tuples a pattern reads: an expression of N elements, whatever its head, as the
 *     constructor (%tuple N) of its elements, and back;
 *   - any other grounded operation (sort-atom, unique-atom, union-atom, ...) by its name, through
 *     CeTTa's grounded dispatch with the PeTTa lane active.
 * An operation outside its domain has no result (the rule calling it fails), as a PeTTa call
 * that does not reduce gives the rules no value.
 * Label: trusted (each operation states the PeTTa lane's; the native tables are CeTTa's). */
#ifndef RC_METTA_OPS_H
#define RC_METTA_OPS_H

#include "native/rule_components/rc_metta_ops_decls.h"

#include "src/big_integer.h"
#include "src/eval.h"
#include "src/grounded.h"
#include "src/float_natives.h"
#include "src/integer_natives.h"
#include "src/library_binary.h"
#include "src/str_natives.h"
#include "src/string_ops.h"
#include "src/utf8.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

/* the operations, the instance's own (rc_metta_ops_decls.h declared them before the module's C): each a
 * call (RC_METTA_OP), but those a module's rules call most in line at their calls (RC_METTA_HOT).  Of
 * those, car-atom, cdr-atom and size-atom are in line for the cases a module's rules meet most and call
 * their rest (RC_METTA_REST, the operation whole) for every other: on the Python host's core stage, a
 * slice's or an application's first element (99% of car-atom's calls), the rest of a slice or an
 * application (98% of cdr-atom's: in line when it is empty, else one call that makes it) and an
 * expression's length (all of size-atom's).  truth and same-truth are in line whole, reading the truths
 * the bridge found when it started.  cons-atom is one call: in line, even its choice of a cons cell (the
 * cell made by a call) took 68 KB of the Python host's code */
#define RC_METTA_HOT static inline __attribute__((always_inline))
#define RC_METTA_OP static __attribute__((noinline, unused))
#define RC_METTA_REST static __attribute__((noinline, unused))

/* ---- the module's own constructors of these operations ---- */

static int rc_metta_c_true = -2, rc_metta_c_false = -2;
static int rc_metta_c_tuple[17];
static bool rc_metta_ready;

static inline void rc_metta_init(void) {
    if (rc_metta_ready) return;
    rc_bridge_init();
    /* the truth views and the tuple views, (%tuple N) for N up to 16, by their names */
    rc_metta_c_true = rc_ctor_by_name_of("%true", 0);
    rc_metta_c_false = rc_ctor_by_name_of("%false", 0);
    for (int n = 0; n <= 16; n++) {
        char nm[32];
        snprintf(nm, sizeof nm, "(%%tuple %d)", n);
        rc_metta_c_tuple[n] = rc_ctor_by_name_of(nm, 0);
    }
    rc_metta_ready = true;
}

/* ---- atoms and back: a scratch arena per operation ---- */

static RC_HEAP_LOCAL Arena rc_metta_arena;
static RC_HEAP_LOCAL bool rc_metta_arena_ready;

static inline Arena *rc_metta_scratch(ArenaMark *mark) {
    if (!rc_metta_arena_ready) {
        /* its atoms are an operation's arguments and results, read back at once: interned nowhere */
        arena_init_detached(&rc_metta_arena);
        rc_metta_arena_ready = true;
    }
    *mark = arena_mark(&rc_metta_arena);
    return &rc_metta_arena;
}

/* ---- the structure of atoms ----
 * An expression value is a constructor application of the module (read as its head symbol and its
 * children) or an expression node (rc_atoms.h's sequences: flat, a slice, a cons cell).  The
 * operations keep one spelling per value: an expression whose head is a symbol S and whose other
 * elements are N is the module's constructor (S N) when there is one. */

static inline __attribute__((always_inline)) bool rc_metta_is_seq(const T *x) {
    return RC_IS_HEAP(x) && !(x->flags & RC_FLAG_BYTES) && x->tag == (uint16_t)rc_bridge_c_expression;
}

static inline __attribute__((always_inline)) bool rc_metta_is_app(const T *x) {
    return RC_IS_HEAP(x) && !(x->flags & RC_FLAG_BYTES) && x->tag != (uint16_t)rc_bridge_c_expression &&
           rc_bridge_ctor_is_expr[x->tag];
}

/* the number of elements of an expression value, or -1 */
static inline __attribute__((always_inline)) int64_t rc_metta_len(const T *x) {
    if (rc_metta_is_seq(x)) return (int64_t)rc_seq_len(x);
    if (rc_metta_is_app(x)) return (int64_t)x->n + 1;
    return -1;
}

/* the head of an application of the constructor C: its symbol's term, kept per constructor */
static RC_HEAP_LOCAL T **rc_metta_heads;
static RC_HEAP_LOCAL const SymbolTable *rc_metta_heads_table;
static inline __attribute__((always_inline)) T *rc_metta_head(uint16_t c) {
    if (rc_metta_heads_table != g_symbols) {
        free(rc_metta_heads);
        rc_metta_heads = (T **)calloc((size_t)(rc_nctors > 0 ? rc_nctors : 1), sizeof(T *));
        if (!rc_metta_heads) abort();
        rc_metta_heads_table = g_symbols;
    }
    T *h = rc_metta_heads[c];
    if (!h) h = rc_metta_heads[c] = rc_bridge_mk_sym_id(rc_bridge_ctor_symbol(c));
    return h;
}

/* element I of an expression value of more than I (a cons cell's rest is a flat expression, a slice
 * or a cons cell: cons-atom onto an application copies) */
/* a text of COUNT code points of the string STR from its byte POS (rc_atoms.h), or the empty expression */
static inline T *rc_metta_text(T *str, uint32_t pos, uint32_t count) {
    if (!count) return rc_bridge_empty_expr();
    T *t = rc_mk((uint16_t)rc_bridge_c_expression, 3u);
    t->flags |= RC_FLAG_SEQ_STR;
    t->k[0] = str;
    t->k[1] = RC_ATOMS_IMM((int64_t)pos);
    t->k[2] = RC_ATOMS_IMM((int64_t)count);
    return t;
}
static inline __attribute__((always_inline)) T *rc_metta_at(const T *x, uint32_t i) {
    if (rc_metta_is_app(x)) return i == 0u ? rc_metta_head(x->tag) : x->k[i - 1u];
    while (rc_seq_node(x) && (x->flags & RC_FLAG_SEQ_CONS)) {
        if (i == 0u) return x->k[0];
        x = x->k[1];
        i--;
    }
    if (!rc_seq_node(x)) return x->k[i];
    if (x->flags & RC_FLAG_SEQ_STR) {
        uint32_t w;
        return rc_seq_str_char(x->k[0], rc_seq_str_skip(x->k[0], (uint32_t)RC_ATOMS_INT(x->k[1]), i), &w);
    }
    return x->k[0]->k[RC_ATOMS_INT(x->k[1]) + i];
}

/* the elements of an expression value into BUF (N of them) */
static inline void rc_metta_items(const T *x, T **buf) {
    if (rc_metta_is_app(x)) {
        buf[0] = rc_metta_head(x->tag);
        for (uint32_t i = 0u; i < x->n; i++) buf[i + 1u] = x->k[i];
        return;
    }
    RcSeqIt it;
    T *e;
    uint32_t i = 0u;
    rc_seq_it(&it, x);
    while (rc_seq_next(&it, &e)) buf[i++] = e;
}

/* the expression of N elements, the first HEAD when given */
static inline T *rc_metta_expression(T *head, T *const *rest, uint32_t nrest) {
    uint32_t len = nrest + (head ? 1u : 0u);
    T *stack_buf[16];
    T **buf = len <= 16u ? stack_buf : (T **)malloc((size_t)len * sizeof(T *));
    if (!buf) abort();
    uint32_t at = 0u;
    if (head) buf[at++] = head;
    if (nrest) memcpy(buf + at, rest, (size_t)nrest * sizeof(T *));
    T *r = len ? rc_bridge_mk_flat_expr(len, buf) : rc_bridge_empty_expr();
    if (buf != stack_buf) free(buf);
    return r;
}

/* whether a sequence of LEN elements whose first is FIRST is spelled by a constructor */
static inline __attribute__((always_inline)) bool rc_metta_spelled_by_ctor(const T *first, uint32_t len) {
    SymbolId sym;
    return len > 0u && rc_bridge_sym_of(first, &sym) && rc_bridge_lookup(sym, len - 1u, 1u) >= 0;
}

/* the children of BASE (a flat expression: its elements; an application: its elements after its
 * head) from OFF, LEN of them, as a value: a slice, never a copy, unless a constructor spells it */
static inline __attribute__((always_inline)) T *rc_metta_slice(T *base, uint32_t off, uint32_t len) {
    if (len == 0u) return rc_bridge_empty_expr();
    if (rc_metta_spelled_by_ctor(base->k[off], len))
        return rc_metta_expression(NULL, base->k + off, len);
    T *s = rc_mk((uint16_t)rc_bridge_c_expression, 3u);
    s->flags |= RC_FLAG_SEQ_SLICE;
    s->k[0] = base;
    s->k[1] = RC_ATOMS_IMM((int64_t)off);
    s->k[2] = RC_ATOMS_IMM((int64_t)len);
    return s;
}

/* X's elements after its first (X has one) */
static inline __attribute__((always_inline)) T *rc_metta_rest(T *x) {
    if (rc_metta_is_app(x)) return rc_metta_slice(x, 0u, x->n);
    if (!rc_seq_node(x)) return rc_metta_slice(x, 1u, x->n - 1u);
    if (x->flags & RC_FLAG_SEQ_CONS) return x->k[1];
    if (x->flags & RC_FLAG_SEQ_STR)
        return rc_metta_text(x->k[0], rc_seq_str_skip(x->k[0], (uint32_t)RC_ATOMS_INT(x->k[1]), 1u),
                             (uint32_t)RC_ATOMS_INT(x->k[2]) - 1u);
    return rc_metta_slice(x->k[0], (uint32_t)RC_ATOMS_INT(x->k[1]) + 1u, (uint32_t)RC_ATOMS_INT(x->k[2]) - 1u);
}

RC_METTA_OP T *rc_metta_cons_atom(T *h, T *t) {
    int64_t n = rc_metta_len(t);
    if (n < 0) return NULL;
    /* a cons cell's rest is an expression node; onto a constructor application (a few elements) the
     * elements are copied */
    if (rc_metta_is_app(t) || rc_metta_spelled_by_ctor(h, (uint32_t)n + 1u)) {
        T *stack_buf[16];
        T **buf = n + 1 <= 16 ? stack_buf : (T **)malloc((size_t)(n + 1) * sizeof(T *));
        if (!buf) abort();
        buf[0] = h;
        rc_metta_items(t, buf + 1);
        T *r = rc_bridge_mk_flat_expr((uint32_t)n + 1u, buf);
        if (buf != stack_buf) free(buf);
        return r;
    }
    T *c = rc_mk((uint16_t)rc_bridge_c_expression, 3u);
    c->flags |= RC_FLAG_SEQ_CONS;
    c->k[0] = h;
    c->k[1] = t;
    c->k[2] = RC_ATOMS_IMM(n + 1);
    return c;
}

RC_METTA_REST T *rc_metta_car_atom_rest(T *e) {
    if (rc_metta_len(e) <= 0) return NULL;
    return rc_metta_at(e, 0u);
}
/* in line: a slice's first element, an application's head (its symbol's term, once made for the
 * session's symbol table) */
RC_METTA_HOT T *rc_metta_car_atom(T *e) {
    if (RC_IS_HEAP(e) && !(e->flags & RC_FLAG_BYTES)) {
        if (e->tag == (uint16_t)rc_bridge_c_expression) {
            if ((e->flags & RC_FLAG_SEQ) == RC_FLAG_SEQ_SLICE && RC_ATOMS_INT(e->k[2]) > 0)
                return e->k[0]->k[RC_ATOMS_INT(e->k[1])];
        } else if (rc_bridge_ctor_is_expr[e->tag] && rc_metta_heads_table == g_symbols) {
            T *h = rc_metta_heads[e->tag];
            if (h) return h;
        }
    }
    return rc_metta_car_atom_rest(e);
}

RC_METTA_REST T *rc_metta_cdr_atom_rest(T *e) {
    if (rc_metta_len(e) <= 0) return NULL;
    return rc_metta_rest(e);
}
/* the LEN > 0 elements of BASE from OFF, as rc_metta_slice spells them */
RC_METTA_REST T *rc_metta_slice_of(T *base, uint32_t off, uint32_t len) { return rc_metta_slice(base, off, len); }
/* in line: the rest of a slice or an application (the empty expression, or the slice made by a call) */
RC_METTA_HOT T *rc_metta_cdr_atom(T *e) {
    if (RC_IS_HEAP(e) && !(e->flags & RC_FLAG_BYTES)) {
        T *base;
        uint32_t off;
        int64_t len;
        if (e->tag == (uint16_t)rc_bridge_c_expression) {
            if ((e->flags & RC_FLAG_SEQ) != RC_FLAG_SEQ_SLICE) goto rest;
            base = e->k[0];
            off = (uint32_t)RC_ATOMS_INT(e->k[1]) + 1u;
            len = RC_ATOMS_INT(e->k[2]) - 1;
        } else if (rc_bridge_ctor_is_expr[e->tag]) {
            base = e;
            off = 0u;
            len = (int64_t)e->n;
        } else {
            goto rest;
        }
        if (len == 0) return rc_bridge_empty_expr();
        if (len > 0) return rc_metta_slice_of(base, off, (uint32_t)len);
    }
rest:
    return rc_metta_cdr_atom_rest(e);
}

/* (decons-atom E): (HEAD TAIL), an expression of two elements */
RC_METTA_OP T *rc_metta_decons_atom(T *e) {
    if (rc_metta_len(e) <= 0) return NULL;
    T *pair[2] = {rc_metta_at(e, 0u), rc_metta_rest(e)};
    return rc_metta_expression(NULL, pair, 2u);
}

/* (union-atom A B): A's elements, then B's (PeTTa's append) */
RC_METTA_OP T *rc_metta_union_atom(T *a, T *b) {
    int64_t na = rc_metta_len(a), nb = rc_metta_len(b);
    if (na < 0 || nb < 0) return NULL;
    uint64_t n = (uint64_t)na + (uint64_t)nb;
    T *stack_buf[16];
    T **buf = n <= 16u ? stack_buf : (T **)malloc((size_t)n * sizeof(T *));
    if (!buf) abort();
    rc_metta_items(a, buf);
    rc_metta_items(b, buf + na);
    T *r = rc_metta_expression(NULL, buf, (uint32_t)n);
    if (buf != stack_buf) free(buf);
    return r;
}

/* lib/list's prefix and suffix actions (list:take, list:drop): the first N elements of XS, or what
 * follows them; a count beyond the length takes the whole sequence (drops all of it), a count of 0 or
 * less takes none (drops none).  A flat sequence or a slice gives a slice of the same elements, never
 * a copy; a cons cell's rest is reached in place (drop), its prefix copied flat (take). */
static inline T *rc_metta_list_part(T *n, T *xs, bool take) {
    int64_t k, len = rc_metta_len(xs);
    if (len < 0 || !rc_atoms_int_of(n, (uint16_t)rc_bridge_c_int, &k)) return NULL;
    if (k < 0) k = 0;
    if (k > len) k = len;
    if (take ? k == len : k == 0) return xs;
    if (take ? k == 0 : k == len) return rc_bridge_empty_expr();
    uint32_t from = take ? 0u : (uint32_t)k, count = take ? (uint32_t)k : (uint32_t)(len - k);
    if (rc_metta_is_seq(xs) && (xs->flags & RC_FLAG_SEQ_CONS)) {
        T *x = xs;
        for (uint32_t i = 0; i < from; i++) x = x->k[1];   /* a cons cell's rest: a sequence node */
        if (!take) return x;
        T *stack_buf[16] = {0};
        T **buf = count <= 16u ? stack_buf : (T **)malloc((size_t)count * sizeof(T *));
        if (!buf) abort();
        RcSeqIt it;
        rc_seq_it(&it, x);
        for (uint32_t i = 0; i < count; i++)
            if (!rc_seq_next(&it, &buf[i])) abort();   /* COUNT is within the sequence's length */
        T *r = rc_metta_expression(NULL, buf, count);
        if (buf != stack_buf) free(buf);
        return r;
    }
    if (rc_metta_is_seq(xs) && (xs->flags & RC_FLAG_SEQ_SLICE))
        return rc_metta_slice(xs->k[0], (uint32_t)RC_ATOMS_INT(xs->k[1]) + from, count);
    if (rc_metta_is_seq(xs) && (xs->flags & RC_FLAG_SEQ_STR))
        return rc_metta_text(xs->k[0], rc_seq_str_skip(xs->k[0], (uint32_t)RC_ATOMS_INT(xs->k[1]), from), count);
    if (rc_metta_is_seq(xs)) return rc_metta_slice(xs, from, count);
    /* an application: its elements, the head first */
    T *stack_buf[16];
    T **buf = len <= 16 ? stack_buf : (T **)malloc((size_t)len * sizeof(T *));
    if (!buf) abort();
    rc_metta_items(xs, buf);
    T *r = rc_metta_expression(NULL, buf + from, count);
    if (buf != stack_buf) free(buf);
    return r;
}
RC_METTA_OP T *rc_metta_list_take(T *n, T *xs) { return rc_metta_list_part(n, xs, true); }
RC_METTA_OP T *rc_metta_list_drop(T *n, T *xs) { return rc_metta_list_part(n, xs, false); }

RC_METTA_REST T *rc_metta_size_atom_rest(T *e) {
    int64_t n = rc_metta_len(e);
    return n < 0 ? NULL : rc_bridge_mk_int(n);
}
/* in line: an expression's length, an immediate (a sequence node's is its third child) */
RC_METTA_HOT T *rc_metta_size_atom(T *e) {
    if (RC_IS_HEAP(e) && !(e->flags & RC_FLAG_BYTES)) {
        if (e->tag == (uint16_t)rc_bridge_c_expression)
            return (e->flags & RC_FLAG_SEQ) ? e->k[2] : RC_ATOMS_IMM((int64_t)e->n);
        if (rc_bridge_ctor_is_expr[e->tag]) return RC_ATOMS_IMM((int64_t)e->n + 1);
    }
    return rc_metta_size_atom_rest(e);
}

RC_METTA_OP T *rc_metta_index_atom(T *e, T *i) {
    int64_t k, n = rc_metta_len(e);
    if (n < 0 || !rc_atoms_int_of(i, (uint16_t)rc_bridge_c_int, &k) || k < 0 || k >= n) return NULL;
    return rc_metta_at(e, (uint32_t)k);
}

/* an expression value of N elements as the tuple (%tuple N) of them */
static inline T *rc_metta_tuple_n(T *e, uint32_t want) {
    rc_metta_init();
    if (want > 16u || rc_metta_c_tuple[want] < 0 || rc_metta_len(e) != (int64_t)want) return NULL;
    T *buf[16];
    rc_metta_items(e, buf);
    return rc_mkv((uint16_t)rc_metta_c_tuple[want], want, buf);
}
/* a case's views: an expression of N elements as (%tuple N) of them, when the module has that
 * constructor; a boolean as %true or %false; any other value as it is */
RC_METTA_OP T *rc_metta_tuple_view(T *e) {
    rc_metta_init();
    int64_t n = rc_metta_len(e);
    if (n < 0 || n > 16 || rc_metta_c_tuple[n] < 0) return e;
    T *buf[16];
    rc_metta_items(e, buf);
    return rc_mkv((uint16_t)rc_metta_c_tuple[n], (uint32_t)n, buf);
}
RC_METTA_OP T *rc_metta_truth_view(T *x) {
    rc_metta_init();
    bool v;
    if (!rc_atoms_bool_of(x, &v) || rc_metta_c_true < 0 || rc_metta_c_false < 0) return x;
    return RC_NUL_symbolic(v ? rc_metta_c_true : rc_metta_c_false);
}
#define RC_METTA_TUPLE(N) RC_METTA_OP T *rc_metta_tuple_##N(T *e) { return rc_metta_tuple_n(e, N##u); }
RC_METTA_TUPLE(1) RC_METTA_TUPLE(2) RC_METTA_TUPLE(3) RC_METTA_TUPLE(4)
RC_METTA_TUPLE(5) RC_METTA_TUPLE(6) RC_METTA_TUPLE(7) RC_METTA_TUPLE(8) RC_METTA_TUPLE(9)
RC_METTA_TUPLE(10) RC_METTA_TUPLE(11) RC_METTA_TUPLE(12)
#undef RC_METTA_TUPLE

/* the expression of these elements (its head need not be a symbol) */
RC_METTA_OP T *rc_metta_expr_1(T *a) { T *k[1] = {a}; return rc_metta_expression(NULL, k, 1u); }
RC_METTA_OP T *rc_metta_expr_2(T *a, T *b) { T *k[2] = {a, b}; return rc_metta_expression(NULL, k, 2u); }
RC_METTA_OP T *rc_metta_expr_3(T *a, T *b, T *c) { T *k[3] = {a, b, c}; return rc_metta_expression(NULL, k, 3u); }
RC_METTA_OP T *rc_metta_expr_4(T *a, T *b, T *c, T *d) { T *k[4] = {a, b, c, d}; return rc_metta_expression(NULL, k, 4u); }
RC_METTA_OP T *rc_metta_expr_5(T *a, T *b, T *c, T *d, T *e) { T *k[5] = {a, b, c, d, e}; return rc_metta_expression(NULL, k, 5u); }
RC_METTA_OP T *rc_metta_expr_6(T *a, T *b, T *c, T *d, T *e, T *f) { T *k[6] = {a, b, c, d, e, f}; return rc_metta_expression(NULL, k, 6u); }

/* a value as itself, for a pattern to read */
RC_METTA_HOT T *rc_metta_value(T *x) { return x; }

/* ---- booleans ---- */

RC_METTA_HOT T *rc_metta_true(void) { return rc_bridge_mk_bool(true); }
RC_METTA_HOT T *rc_metta_false(void) { return rc_bridge_mk_bool(false); }

static inline T *rc_metta_bool(bool v) { return rc_bridge_mk_bool(v); }

/* a boolean's truth, the constructor a conditional's rules dispatch on: the truths' static terms, by the
 * constructors rulec names (RC_TRUTH_FALSE, RC_TRUTH_TRUE: then the C compiler knows which a conditional
 * reads, and its dispatch is a test of the boolean), else rc_bridge_truths (the bridge starts before any rule
 * runs, as every operation here reads its constructors) */
#ifdef RC_TRUTH_TRUE
#define RC_METTA_TRUTH(v) RC_NUL_symbolic((v) ? RC_TRUTH_TRUE : RC_TRUTH_FALSE)
#else
#define RC_METTA_TRUTH(v) rc_bridge_truths[(v) ? 1 : 0]
#endif
RC_METTA_HOT T *rc_metta_truth(T *x) {
    bool v;
    return rc_atoms_bool_of(x, &v) ? RC_METTA_TRUTH(v) : NULL;
}

/* (== A B): whether A and B are the same atom; and as a truth */
RC_METTA_HOT T *rc_metta_same(T *a, T *b) { return rc_metta_bool(rc_atoms_equal(a, b)); }
RC_METTA_HOT T *rc_metta_same_truth(T *a, T *b) { return RC_METTA_TRUTH(rc_atoms_equal(a, b)); }

/* ---- metatypes ---- */

/* the symbols the metatype and type operations answer, for the session's symbol table */
enum { RC_METTA_GROUNDED, RC_METTA_SYMBOL, RC_METTA_EXPRESSION, RC_METTA_NUMBER, RC_METTA_BOOL, RC_METTA_STRING,
       RC_METTA_UNDEFINED, RC_METTA_NAMES };
static RC_HEAP_LOCAL T *rc_metta_names[RC_METTA_NAMES];
static RC_HEAP_LOCAL const SymbolTable *rc_metta_names_table;
static inline T *rc_metta_name(int which) {
    if (rc_metta_names_table != g_symbols) {
        static const char *const names[RC_METTA_NAMES] = {"Grounded", "Symbol", "Expression", "Number", "Bool", "String",
                                                          "%Undefined%"};
        for (int i = 0; i < RC_METTA_NAMES; i++) rc_metta_names[i] = rc_bridge_mk_sym(names[i]);
        rc_metta_names_table = g_symbols;
    }
    return rc_metta_names[which];
}

RC_METTA_HOT T *rc_metta_get_metatype(T *x) {
    int which;
    if (RC_IS_IMM(x)) which = RC_METTA_GROUNDED;
    else if (!RC_IS_HEAP(x)) which = RC_METTA_GROUNDED;
    else if (x->flags & RC_FLAG_BYTES)
        which = (!(x->flags & RC_FLAG_ATOM_SUBTYPE) && x->tag == (uint16_t)rc_bridge_c_symbol) ? RC_METTA_SYMBOL : RC_METTA_GROUNDED;
    else if (x->tag == (uint16_t)rc_bridge_c_expression || rc_bridge_ctor_is_expr[x->tag]) which = RC_METTA_EXPRESSION;
    else if (x->tag == (uint16_t)rc_bridge_c_int || x->tag == (uint16_t)rc_bridge_c_string) which = RC_METTA_GROUNDED;
    else which = RC_METTA_SYMBOL;
    return rc_metta_name(which);
}

RC_METTA_OP T *rc_metta_get_type(T *x) {
    int64_t iv; double fv; bool bv; const uint8_t *bb; size_t bn; const char *s; size_t sn;
    if (rc_atoms_int_of(x, (uint16_t)rc_bridge_c_int, &iv) || rc_atoms_float_of(x, &fv) ||
        rc_atoms_bigint_of(x, &bb, &bn))
        return rc_metta_name(RC_METTA_NUMBER);
    if (rc_atoms_bool_of(x, &bv)) return rc_metta_name(RC_METTA_BOOL);
    if (rc_bridge_str_of(x, &s, &sn)) return rc_metta_name(RC_METTA_STRING);
    return rc_metta_name(RC_METTA_UNDEFINED);
}

RC_METTA_OP T *rc_metta_is_member(T *x, T *list) {
    if (rc_metta_len(list) < 0) return NULL;
    if (rc_metta_is_app(list)) {
        if (rc_atoms_equal(rc_metta_at(list, 0u), x)) return rc_metta_bool(true);
        for (uint32_t i = 0u; i < list->n; i++) if (rc_atoms_equal(list->k[i], x)) return rc_metta_bool(true);
        return rc_metta_bool(false);
    }
    RcSeqIt it;
    T *e;
    rc_seq_it(&it, list);
    while (rc_seq_next(&it, &e)) if (rc_atoms_equal(e, x)) return rc_metta_bool(true);
    return rc_metta_bool(false);
}

/* ---- numbers ---- */

static inline bool rc_metta_number_double(const T *x, double *out) {
    int64_t iv;
    if (rc_atoms_float_of(x, out)) return true;
    if (rc_atoms_int_of(x, (uint16_t)rc_bridge_c_int, &iv)) { *out = (double)iv; return true; }
    CettaBigInteger b;
    cetta_big_init(&b);
    bool ok = rc_bridge_big_of(x, false, &b);
    if (ok) {
        char *text = cetta_big_text(&b);
        if (!text) abort();
        *out = strtod(text, NULL);
        free(text);
    }
    cetta_big_free(&b);
    return ok;
}

static inline bool rc_metta_is_float(const T *x) {
    if (!RC_IS_HEAP(x)) return false;
    x = rc_atoms_heap(x);
    return (x->flags & RC_FLAG_BYTES) && (x->flags & RC_FLAG_FLOAT) && x->n == 8u;
}

static inline T *rc_metta_arith(CettaExactIntegerV1Operation op, char sym, T *a, T *b) {
    /* two machine integers: no float among them */
    if (RC_IS_IMM(a) && RC_IS_IMM(b)) return rc_bridge_exact_integer(op, a, b, false);
    if (rc_metta_is_float(a) || rc_metta_is_float(b)) {
        double x, y;
        if (!rc_metta_number_double(a, &x) || !rc_metta_number_double(b, &y)) return NULL;
        return rc_bridge_mk_float(sym == '+' ? x + y : sym == '-' ? x - y : x * y);
    }
    return rc_bridge_exact_integer(op, a, b, false);
}

RC_METTA_OP T *rc_metta_add(T *a, T *b) { return rc_metta_arith(CETTA_EXACT_INTEGER_V1_ADD, '+', a, b); }
RC_METTA_OP T *rc_metta_sub(T *a, T *b) { return rc_metta_arith(CETTA_EXACT_INTEGER_V1_SUB, '-', a, b); }
RC_METTA_OP T *rc_metta_mul(T *a, T *b) { return rc_metta_arith(CETTA_EXACT_INTEGER_V1_MUL, '*', a, b); }

/* the order of two numbers: -1, 0, 1, or 2 when either is no number */
static inline int rc_metta_compare(const T *a, const T *b) {
    int64_t x, y;
    if (rc_atoms_int_of(a, (uint16_t)rc_bridge_c_int, &x) && rc_atoms_int_of(b, (uint16_t)rc_bridge_c_int, &y))
        return x < y ? -1 : x > y ? 1 : 0;
    if (rc_metta_is_float(a) || rc_metta_is_float(b)) {
        double u, v;
        if (!rc_metta_number_double(a, &u) || !rc_metta_number_double(b, &v) || isnan(u) || isnan(v)) return 2;
        return u < v ? -1 : u > v ? 1 : 0;
    }
    CettaBigInteger ba, bb;
    cetta_big_init(&ba);
    cetta_big_init(&bb);
    int c = rc_bridge_big_of(a, false, &ba) && rc_bridge_big_of(b, false, &bb) ? cetta_big_cmp(&ba, &bb) : 2;
    cetta_big_free(&ba);
    cetta_big_free(&bb);
    return c;
}

RC_METTA_OP T *rc_metta_less(T *a, T *b) { int c = rc_metta_compare(a, b); return c == 2 ? NULL : rc_metta_bool(c < 0); }
RC_METTA_OP T *rc_metta_less_equal(T *a, T *b) { int c = rc_metta_compare(a, b); return c == 2 ? NULL : rc_metta_bool(c <= 0); }
RC_METTA_OP T *rc_metta_greater(T *a, T *b) { int c = rc_metta_compare(a, b); return c == 2 ? NULL : rc_metta_bool(c > 0); }
RC_METTA_OP T *rc_metta_greater_equal(T *a, T *b) { int c = rc_metta_compare(a, b); return c == 2 ? NULL : rc_metta_bool(c >= 0); }

/* a float literal of the functions, by its text */
RC_METTA_OP T *rc_metta_float_literal(T *text) {
    const char *s; size_t n;
    if (!rc_bridge_str_of(text, &s, &n)) return NULL;
    char buf[64];
    if (n >= sizeof buf) return NULL;
    memcpy(buf, s, n);
    buf[n] = '\0';
    return rc_bridge_mk_float(strtod(buf, NULL));
}

/* an integer literal beyond the machine's words, from its decimal text */
RC_METTA_OP T *rc_metta_integer_literal(T *text) {
    const char *s; size_t n;
    if (!rc_bridge_str_of(text, &s, &n)) return NULL;
    return rc_bridge_mk_bigint_bytes(s, n);
}

/* ---- the library operations, by name ---- */

/* an operation's value as module data: a list value (str:codepoints', str:split's) is the expression
 * of its elements, the sequence every operation here reads it as */
RC_METTA_OP T *rc_metta_from_atom(const Atom *a) {
    bool truth;
    /* a truth value of the PeTTa lane, whatever its spelling: a boolean */
    if (a && a->kind == ATOM_SYMBOL && petta_semantics_truth_value(a, &truth)) return rc_bridge_mk_bool(truth);
    if (a && a->kind == ATOM_EXPR) {
        Atom *const *elems;
        CettaExprLen len;
        if (!atom_sequence_view(a, &elems, &len)) return rc_bridge_from_atom(a);
        if (len == 0u) return rc_bridge_empty_expr();
        T *stack_buf[16];
        T **buf = len <= 16u ? stack_buf : (T **)malloc((size_t)len * sizeof(T *));
        if (!buf) abort();
        for (CettaExprLen i = 0u; i < len; i++) buf[i] = rc_metta_from_atom(elems[i]);
        T *r = rc_bridge_mk_flat_expr((uint32_t)len, buf);
        if (buf != stack_buf) free(buf);
        return r;
    }
    return rc_bridge_from_atom(a);
}


/* the call's atom (Error (LIB:NAME ARGS...) DETAIL), as lib/str, lib/float and lib/integer give it */
static inline T *rc_metta_refusal(Arena *a, const char *lib, const char *name, Atom *const *args, uint32_t n,
                                  Atom *detail) {
    size_t len = strlen(lib) + strlen(name) + 2u;
    char *public_name = arena_alloc(a, len);
    snprintf(public_name, len, "%s:%s", lib, name);
    Atom **elems = arena_alloc(a, (size_t)(n + 1u) * sizeof(Atom *));
    elems[0] = atom_symbol(a, public_name);
    for (uint32_t i = 0u; i < n; i++) elems[i + 1u] = args[i];
    Atom *call = atom_expr(a, elems, n + 1u);
    return rc_metta_from_atom(atom_error(a, call, detail));
}

typedef struct { const T *op; const void *native; } RcMettaNativeSlot;
static RC_HEAP_LOCAL RcMettaNativeSlot rc_metta_native_cache[3][64];

/* LIB 0 str, 1 float, 2 integer: the operation OP (a string) of the library's table */
static inline const void *rc_metta_native(int lib, T *op, const char **name_out) {
    const char *s; size_t n;
    if (!rc_bridge_str_of(op, &s, &n) || n >= 64u) return NULL;
    char name[64];
    memcpy(name, s, n);
    name[n] = '\0';
    *name_out = NULL;
    RcMettaNativeSlot *slot = &rc_metta_native_cache[lib][((uintptr_t)op >> 3) & 63u];
    const void *native = slot->op == op ? slot->native : NULL;
    if (native) {   /* the term may be another string at the same address now: its name decides */
        const char *cached = lib == 0 ? ((const CettaStrNative *)native)->name
                           : lib == 1 ? ((const CettaFloatNative *)native)->name
                                      : ((const CettaIntegerNative *)native)->name;
        if (strcmp(cached, name) != 0) native = NULL;
    }
    if (!native) {
        native = lib == 0 ? (const void *)cetta_str_native(name)
               : lib == 1 ? (const void *)cetta_float_native(name)
                          : (const void *)cetta_integer_native(name);
        if (!native) return NULL;
        slot->op = op;
        slot->native = native;
    }
    *name_out = lib == 0 ? ((const CettaStrNative *)native)->name
              : lib == 1 ? ((const CettaFloatNative *)native)->name
                         : ((const CettaIntegerNative *)native)->name;
    return native;
}

/* str:codepoints on the atoms representation: the text's code points as the library reads them
 * (generalized UTF-8, cetta_utf8_units_in) as one-codepoint strings, the text read in place; NULL
 * where the library refuses (its Error atom is made by the general path) */
RC_METTA_OP T *rc_metta_codepoints(T *text) {
    const char *s;
    size_t n, count = 0u, bad = 0u;
    if (!rc_bridge_str_of(text, &s, &n) || !cetta_utf8_count_in(s, n, &count, &bad, true) || count > UINT32_MAX)
        return NULL;
    if (count == 0u) return rc_bridge_empty_expr();
    /* a long text read in place: its code points made as they are read */
    if (count >= 64u && n <= UINT32_MAX) return rc_metta_text(text, 0u, (uint32_t)count);
    /* the flat expression made at once and filled as the text is read: a string is never the head
     * of a constructor's spelling */
    T *r = rc_mk((uint16_t)rc_bridge_c_expression, (uint32_t)count);
    const uint8_t *bytes = (const uint8_t *)s;
    size_t i = 0u;
    for (size_t k = 0u; k < count; k++) {
        uint32_t scalar = bytes[i], width = 1u;
        if (bytes[i] >= 0x80u) (void)cetta_utf8_decode_one_in(bytes, n, i, &scalar, &width, true);
        r->k[k] = rc_bridge_mk_str(s + i, width);
        i += width;
    }
    return r;
}

/* lib/list's reverse (list:reverse): the elements of XS in the other order, one flat node */
RC_METTA_OP T *rc_metta_list_reverse(T *xs) {
    int64_t len = rc_metta_len(xs);
    if (len < 0 || len > (int64_t)UINT32_MAX) return NULL;
    if (len < 2) return xs;
    /* filled in place, from the end (a sequence's last element first is no constructor's spelling
     * unless it is a symbol: then the general builder decides) */
    T *r = rc_mk((uint16_t)rc_bridge_c_expression, (uint32_t)len);
    if (rc_metta_is_app(xs)) rc_metta_items(xs, r->k);
    else {
        RcSeqIt it;
        T *e;
        uint32_t i = 0u;
        rc_seq_it(&it, xs);
        while (rc_seq_next(&it, &e)) r->k[i++] = e;
    }
    for (uint32_t a = 0u, b = (uint32_t)len - 1u; a < b; a++, b--) { T *t = r->k[a]; r->k[a] = r->k[b]; r->k[b] = t; }
    if (rc_metta_spelled_by_ctor(r->k[0], (uint32_t)len)) return rc_metta_expression(NULL, r->k, (uint32_t)len);
    return r;
}

/* str:join and str:concat of strings on the atoms representation: the pieces' bytes read in place,
 * never made atoms; NULL for anything else (a symbol piece, a refusal: the general path answers) */
RC_METTA_OP T *rc_metta_join(T *sep, T *items, bool pair) {
    const char *s, *p;
    size_t sn, pn;
    if (!rc_bridge_str_of(sep, &s, &sn)) return NULL;
    if (pair) {
        if (!rc_bridge_str_of(items, &p, &pn)) return NULL;
        if (!sn) return items;
        if (!pn) return sep;
    }
    CettaByteBuffer out;
    cetta_byte_buffer_init(&out);
    if (pair) {
        cetta_byte_buffer_put(&out, s, sn);
        cetta_byte_buffer_put(&out, p, pn);
    } else {
        int64_t len = rc_metta_len(items);
        if (len < 0) return NULL;
        RcSeqIt it = {0};
        bool app = rc_metta_is_app(items);
        if (!app) rc_seq_it(&it, items);
        for (int64_t i = 0; i < len; i++) {
            T *x = NULL;
            if (app) x = rc_metta_at(items, (uint32_t)i);
            else if (!rc_seq_next(&it, &x)) x = NULL;
            if (!x || !rc_bridge_str_of(x, &p, &pn)) { cetta_byte_buffer_free(&out); return NULL; }
            if (i > 0) cetta_byte_buffer_put(&out, s, sn);
            cetta_byte_buffer_put(&out, p, pn);
        }
    }
    T *r = rc_bridge_mk_str(out.bytes ? out.bytes : "", out.len);
    cetta_byte_buffer_free(&out);
    return r;
}

static inline T *rc_metta_library_call(int lib, T *op, T *const *args, uint32_t n) {
    const char *name = NULL;
    const void *native = rc_metta_native(lib, op, &name);
    if (lib == 0 && n == 1u && native && strcmp(name, "codepoints") == 0) {
        T *r = rc_metta_codepoints(args[0]);
        if (r) return r;
    }
    if (lib == 0 && n == 2u && native && (strcmp(name, "join") == 0 || strcmp(name, "concat") == 0)) {
        T *r = name[0] == 'j' ? rc_metta_join(args[0], args[1], false) : rc_metta_join(args[0], args[1], true);
        if (r) return r;
    }
    /* a text's code points counted, a run of them taken, or whether each is in a class, read in the
     * term's bytes; a malformed text or another argument takes the path below, which refuses it */
    if (lib == 0 && native) {
        const char *t;
        size_t tn, bad = 0u;
        if (n == 1u && strcmp(name, "codepoint-count") == 0 && rc_bridge_str_of(args[0], &t, &tn)) {
            size_t count = 0u;
            if (cetta_utf8_count_in(t, tn, &count, &bad, true)) return rc_bridge_mk_int((int64_t)count);
        }
        int64_t start, stop;
        if (n == 3u && strcmp(name, "codepoint-slice") == 0 && rc_bridge_str_of(args[0], &t, &tn) &&
            rc_atoms_int_of(args[1], (uint16_t)rc_bridge_c_int, &start) && start >= 0 &&
            rc_atoms_int_of(args[2], (uint16_t)rc_bridge_c_int, &stop) && stop >= 0) {
            /* str:codepoint-slice's reading (str_codepoint_slice): the bounds clipped to the text */
            if (stop < start) stop = start;
            size_t from = cetta_utf8_advance(t, tn, 0u, (size_t)start);
            size_t to = cetta_utf8_advance(t, tn, from, (size_t)(stop - start));
            return rc_bridge_mk_str(t + from, to - from);
        }
        SymbolId cls_sym;
        CettaCharClass cls;
        if (n == 2u && strcmp(name, "is-all-in") == 0 && rc_bridge_str_of(args[1], &t, &tn) &&
            rc_bridge_sym_of(args[0], &cls_sym) && cetta_char_class_from_name(symbol_bytes(g_symbols, cls_sym), &cls)) {
            bool holds = false;
            if (cetta_utf8_spelled_in(t, tn, NULL, &cls, &holds, &bad, true)) return rc_bridge_mk_bool(holds);
        }
    }
    ArenaMark mark;
    Arena *a = rc_metta_scratch(&mark);
    static const char *const libs[3] = {"str", "float", "integer"};
    Atom *atoms[3];
    for (uint32_t i = 0u; i < n; i++) atoms[i] = rc_bridge_to_atom(a, args[i]);
    T *result = NULL;
    if (!native) {
        const char *s; size_t sn;
        char unknown[96];
        if (!rc_bridge_str_of(op, &s, &sn)) s = "", sn = 0u;
        snprintf(unknown, sizeof unknown, "%.*s", (int)(sn < 64u ? sn : 64u), s);
        result = rc_metta_refusal(a, libs[lib], unknown, atoms, n,
                                  lib == 0 ? atom_symbol(a, "unknown string operation")
                                  : atom_string(a, lib == 1 ? "unknown float operation" : "unknown integer operation"));
    } else if (lib == 0) {
        const CettaStrNative *f = native;
        CettaStrRefusal refusal = {0};
        Atom *r = f->arity == n ? f->fn(a, atoms, &refusal) : NULL;
        if (r) result = rc_metta_from_atom(r);
        else if (f->arity != n) result = rc_metta_refusal(a, "str", name, atoms, n, atom_symbol(a, "wrong number of arguments"));
        else if (refusal.reason)
            result = rc_metta_refusal(a, "str", name, atoms, n,
                                      atom_expr2(a, atom_symbol(a, refusal.reason), atom_int(a, (int64_t)refusal.offset)));
        else result = rc_metta_refusal(a, "str", name, atoms, n, atom_symbol(a, refusal.expected));
    } else if (lib == 1) {
        const CettaFloatNative *f = native;
        CettaFloatRefusal refusal = {0};
        Atom *r = f->arity == n ? f->fn(a, atoms, &refusal) : NULL;
        result = r ? rc_metta_from_atom(r)
                   : rc_metta_refusal(a, "float", name, atoms, n,
                                      atom_string(a, f->arity != n ? "wrong number of arguments" : refusal.expected));
    } else {
        const CettaIntegerNative *f = native;
        CettaIntegerRefusal refusal = {0};
        Atom *r = f->arity == n ? f->fn(a, atoms, &refusal) : NULL;
        result = r ? rc_metta_from_atom(r)
                   : rc_metta_refusal(a, "integer", name, atoms, n,
                                      atom_string(a, f->arity != n ? "wrong number of arguments" : refusal.expected));
    }
    arena_reset(a, mark);
    return result;
}

/* binary:portable-kind of a number or a string, read in place: Natural (an integer of no sign),
 * Integer, Float or Text, as lib/binary answers (src/library_binary.c, portable_kind); NULL for any
 * other value (the module answers) */
static RC_HEAP_LOCAL T *rc_metta_kinds[4];
static RC_HEAP_LOCAL const SymbolTable *rc_metta_kinds_table;
static inline T *rc_metta_portable_kind(T *x) {
    int which = -1;
    int64_t v;
    if (RC_IS_IMM(x)) which = RC_ATOMS_INT(x) >= 0 ? 0 : 1;
    else if (rc_metta_is_float(x)) which = 2;
    else if (rc_atoms_int_of(x, (uint16_t)rc_bridge_c_int, &v)) which = v >= 0 ? 0 : 1;
    else {
        const char *t; size_t tn;
        if (rc_bridge_str_of(x, &t, &tn)) which = 3;
    }
    if (which < 0) return NULL;
    if (rc_metta_kinds_table != g_symbols) {
        static const char *const names[4] = {"Natural", "Integer", "Float", "Text"};
        for (int i = 0; i < 4; i++) rc_metta_kinds[i] = rc_bridge_mk_sym(names[i]);
        rc_metta_kinds_table = g_symbols;
    }
    return rc_metta_kinds[which];
}

/* lib/binary's operations (its module's call), by name */
static inline T *rc_metta_binary_call(T *op, T *const *args, uint32_t n) {
    const char *s; size_t sn;
    if (!rc_bridge_str_of(op, &s, &sn) || sn > 64u) return NULL;
    if (n == 1u && sn == 13u && !memcmp(s, "portable-kind", 13u)) {
        T *k = rc_metta_portable_kind(args[0]);
        if (k) return k;
    }
    char name[80];
    snprintf(name, sizeof name, "binary:%.*s", (int)sn, s);
    ArenaMark mark;
    Arena *a = rc_metta_scratch(&mark);
    Atom *atoms[3];
    for (uint32_t i = 0u; i < n; i++) atoms[i] = rc_bridge_to_atom(a, args[i]);
    CettaCallOutcome out;
    memset(&out, 0, sizeof out);
    T *result = cetta_binary_module_call(NULL, NULL, a, atom_symbol(a, name), atoms, n, &out) && out.term
        ? rc_metta_from_atom(out.term) : NULL;
    arena_reset(a, mark);
    return result;
}
RC_METTA_OP T *rc_metta_binary_0(T *op) { return rc_metta_binary_call(op, NULL, 0u); }
RC_METTA_OP T *rc_metta_binary_1(T *op, T *a) { T *k[1] = {a}; return rc_metta_binary_call(op, k, 1u); }
RC_METTA_OP T *rc_metta_binary_2(T *op, T *a, T *b) { T *k[2] = {a, b}; return rc_metta_binary_call(op, k, 2u); }
RC_METTA_OP T *rc_metta_binary_3(T *op, T *a, T *b, T *c) { T *k[3] = {a, b, c}; return rc_metta_binary_call(op, k, 3u); }

#define RC_METTA_LIBRARY(LIB, ID)                                                                   \
    RC_METTA_OP T *rc_metta_##LIB##_0(T *op) { return rc_metta_library_call(ID, op, NULL, 0u); }         \
    RC_METTA_OP T *rc_metta_##LIB##_1(T *op, T *a) { T *k[1] = {a}; return rc_metta_library_call(ID, op, k, 1u); } \
    RC_METTA_OP T *rc_metta_##LIB##_2(T *op, T *a, T *b) { T *k[2] = {a, b}; return rc_metta_library_call(ID, op, k, 2u); } \
    RC_METTA_OP T *rc_metta_##LIB##_3(T *op, T *a, T *b, T *c) { T *k[3] = {a, b, c}; return rc_metta_library_call(ID, op, k, 3u); }
RC_METTA_LIBRARY(str, 0)
RC_METTA_LIBRARY(float, 1)
RC_METTA_LIBRARY(integer, 2)
#undef RC_METTA_LIBRARY

/* ---- the other grounded operations of the PeTTa lane, by name ---- */

static inline T *rc_metta_grounded_call(T *op, T *const *args, uint32_t n) {
    SymbolId sym;
    if (!rc_bridge_sym_of(op, &sym)) return NULL;
    ArenaMark mark;
    Arena *a = rc_metta_scratch(&mark);
    Atom *atoms[3];
    for (uint32_t i = 0u; i < n; i++) atoms[i] = rc_bridge_to_atom(a, args[i]);
    CettaLanguageId prev = eval_set_active_language_id(CETTA_LANGUAGE_PETTA);
    Atom *r = grounded_dispatch(a, atom_symbol_id(a, sym), atoms, n);
    eval_set_active_language_id(prev);
    T *result = r && !atom_is_petta_no_result(r) ? rc_metta_from_atom(r) : NULL;
    arena_reset(a, mark);
    return result;
}

RC_METTA_OP T *rc_metta_grounded_0(T *op) { return rc_metta_grounded_call(op, NULL, 0u); }
RC_METTA_OP T *rc_metta_grounded_1(T *op, T *a) { T *k[1] = {a}; return rc_metta_grounded_call(op, k, 1u); }
RC_METTA_OP T *rc_metta_grounded_2(T *op, T *a, T *b) { T *k[2] = {a, b}; return rc_metta_grounded_call(op, k, 2u); }
RC_METTA_OP T *rc_metta_grounded_3(T *op, T *a, T *b, T *c) { T *k[3] = {a, b, c}; return rc_metta_grounded_call(op, k, 3u); }

#endif /* RC_METTA_OPS_H */
