/* rc_cetta_bridge.h - Generic CeTTa Atom <-> rulec rc_atoms (T *) bridge.
 *
 * Included inside a rulec module instance translation unit AFTER rc_rt.c,
 * rc_atoms.c, and the generated module C file (whose global names are isolated
 * by tools/rulec/instance_names.sh).  Provides O(1) lossless conversion between
 * CeTTa Atoms (int64, BigInt, float64, bool, string, symbol, expression) and
 * rulec's atoms representation (T *), plus uniform constructor/expression
 * helpers for C realizations of moded external capabilities (rc_ext_*).
 */
#ifndef RC_CETTA_BRIDGE_H
#define RC_CETTA_BRIDGE_H

#include "src/atom.h"
#include "src/big_integer.h"
#include "src/eval.h"
#include "src/exact_integer.h"
#include "src/petta_semantics.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    SymbolId sym;
    uint32_t arity;
    uint8_t is_expr;
    int ctor;      /* the constructor plus one; -1 none; 0 an empty slot */
} RcBridgeSlot;

static bool rc_bridge_ready;
/* the truths' terms, %false and %true, the constructors a conditional's rules dispatch on (NULL when the
 * module has not both) */
static T *rc_bridge_truths[2];
/* a boolean written as CeTTa's boolean atom even where the PeTTa lane writes it as its symbol: a
 * value crossing between compiled modules (rc_linked.h) reads back as itself */
static RC_HEAP_LOCAL bool rc_bridge_exact;
static int rc_bridge_c_int = -1;
static int rc_bridge_c_string = -1;
static int rc_bridge_c_symbol = -1;
static int rc_bridge_c_expression = -1;
static int rc_bridge_c_yes = -1;
static int rc_bridge_s_term = -1;
/* by constructor: its head symbol, found when first asked (SYMBOL_ID_NONE: not yet, or none), and
 * whether it is an expression constructor (SYM N) of the atoms' term sort */
static SymbolId *rc_bridge_ctor_sym;
static uint8_t *rc_bridge_ctor_sym_known;
static uint8_t *rc_bridge_ctor_is_expr;
/* (symbol, arity, form) -> constructor, filled as atoms are read (each thread its own, for the
 * session's symbol table) */
static RC_HEAP_LOCAL RcBridgeSlot *rc_bridge_map;
static RC_HEAP_LOCAL size_t rc_bridge_map_mask, rc_bridge_map_len;
static RC_HEAP_LOCAL const SymbolTable *rc_bridge_map_table;
/* shared terms of values with no parts that are terms (made once, outside the collected spaces,
 * RC_SPACE_STATIC): the booleans (rc_atoms.h: RC_FLAG_BOOL), the one-character strings of the ASCII
 * characters and the empty string */
static _Alignas(8) struct { TH h; uint8_t b[8]; } rc_bridge_bools[2], rc_bridge_ascii[128], rc_bridge_empty_str;

static inline uint64_t rc_bridge_hash_key(SymbolId sym, uint32_t arity, uint8_t is_expr) {
    uint64_t h = ((uint64_t)sym * UINT64_C(0x9e3779b97f4a7c15)) ^
                 ((uint64_t)arity * UINT64_C(0xbf58476d1ce4e5b9)) ^
                 ((uint64_t)is_expr * UINT64_C(0x94d049bb133111eb));
    h ^= h >> 30;
    h *= UINT64_C(0xbf58476d1ce4e5b9);
    h ^= h >> 27;
    h *= UINT64_C(0x94d049bb133111eb);
    return h ^ (h >> 31);
}

/* a constructor or a judgment by its name, or -1: the module's static index of its names (the
 * FNV-1a hash of each, rulec's emit_c.c), so finding one costs a probe and a comparison, and nothing
 * is made at start */
static inline uint64_t rc_bridge_name_hash(const char *s) {
    uint64_t h = 1469598103934665603ull;
    for (; *s; s++) h = (h ^ (uint8_t)*s) * 1099511628211ull;
    return h;
}
static inline uint64_t rc_bridge_name_hash_n(const char *s, size_t n) {
    uint64_t h = 1469598103934665603ull;
    for (size_t i = 0; i < n; i++) h = (h ^ (uint8_t)s[i]) * 1099511628211ull;
    return h;
}
/* the first constructor of NAME (the lowest), of those that are judgments when JUDGMENT is 1 and
 * data when it is 0 (-1: either) */
static inline int rc_ctor_by_name_of(const char *name, int judgment) {
    int best = -1;
    for (uint32_t i = (uint32_t)rc_bridge_name_hash(name) & rc_ctor_index_mask; rc_ctor_index[i];
         i = (i + 1u) & rc_ctor_index_mask) {
        int c = rc_ctor_index[i] - 1;
        if ((best < 0 || c < best) && (judgment < 0 || (rc_ctor_judgment[c] != 0) == (judgment == 1)) &&
            strcmp(rc_ctor_name(c), name) == 0)
            best = c;
    }
    return best;
}
static inline int rc_ctor_by_name(const char *name) { return rc_ctor_by_name_of(name, -1); }
/* a judgment by its name (MODE), or -1 */
static inline int rc_bridge_judgment_of(const char *mode) { return rc_ctor_by_name_of(mode, 1); }

/* whether constructor C is one the atoms' terms are read as: data of the term sort, not one of its
 * four kinds of leaf, nor a literal */
static inline bool rc_bridge_term_ctor(int c) {
    if (rc_ctor_judgment[c] || rc_ctor_sort[c] != rc_bridge_s_term) return false;
    if (c == rc_bridge_c_int || c == rc_bridge_c_string || c == rc_bridge_c_symbol || c == rc_bridge_c_expression)
        return false;
    const char *nm = rc_ctor_name(c);
    size_t n = strlen(nm);
    if (n >= 2 && nm[0] == '"' && nm[n - 1] == '"') return false; /* string literal */
    if (n >= 1 && ((nm[0] >= '0' && nm[0] <= '9') || (nm[0] == '-' && n >= 2 && nm[1] >= '0' && nm[1] <= '9'))) {
        char *end = NULL;
        (void)strtoll(nm, &end, 10);
        if (end && *end == '\0') return false; /* int literal */
    }
    return true;
}

/* the head symbol of constructor C: (SYM N)'s SYM, or a nullary constructor's name; SYMBOL_ID_NONE
 * when C is no term constructor */
static inline SymbolId rc_bridge_ctor_symbol(int c) {
    if (__atomic_load_n(&rc_bridge_ctor_sym_known[c], __ATOMIC_ACQUIRE)) return rc_bridge_ctor_sym[c];
    SymbolId sym = SYMBOL_ID_NONE;
    if (rc_bridge_term_ctor(c)) {
        const char *nm = rc_ctor_name(c);
        if (nm[0] == '(') {
            const char *sp = strrchr(nm, ' ');
            if (sp && sp > nm + 1) sym = symbol_intern_bytes(g_symbols, (const uint8_t *)(nm + 1), (uint32_t)(sp - (nm + 1)));
        } else {
            sym = symbol_intern_bytes(g_symbols, (const uint8_t *)nm, (uint32_t)strlen(nm));
        }
    }
    rc_bridge_ctor_sym[c] = sym;
    __atomic_store_n(&rc_bridge_ctor_sym_known[c], 1u, __ATOMIC_RELEASE);
    return sym;
}

/* the term constructor read as SYM with ARITY children (IS_EXPR: of the form (SYM N)), by its
 * name, or -1 */
static int rc_bridge_find(SymbolId sym, uint32_t arity, uint8_t is_expr) {
    const char *b = symbol_bytes(g_symbols, sym);
    uint32_t n = symbol_len(g_symbols, sym);
    char stack_name[128];
    size_t need = (size_t)n + 16u;
    char *name = need <= sizeof stack_name ? stack_name : (char *)malloc(need);
    if (!name) abort();
    size_t len = 0;
    if (is_expr) {
        name[len++] = '(';
        memcpy(name + len, b, n);
        len += n;
        char digits[12];
        size_t nd = 0;
        uint32_t v = arity;
        do digits[nd++] = (char)('0' + v % 10u); while ((v /= 10u) != 0u);
        name[len++] = ' ';
        while (nd) name[len++] = digits[--nd];
        name[len++] = ')';
        name[len] = '\0';
    } else {
        if (arity) { if (name != stack_name) free(name); return -1; }
        memcpy(name, b, n);
        len = n;
        name[len] = '\0';
    }
    int best = -1;
    for (uint32_t i = (uint32_t)rc_bridge_name_hash_n(name, len) & rc_ctor_index_mask; rc_ctor_index[i];
         i = (i + 1u) & rc_ctor_index_mask) {
        int c = rc_ctor_index[i] - 1;
        if ((best < 0 || c < best) && (uint32_t)rc_ctor_arity[c] == (is_expr ? arity : 0u) &&
            strcmp(rc_ctor_name(c), name) == 0 && rc_bridge_term_ctor(c))
            best = c;
    }
    if (name != stack_name) free(name);
    return best;
}

static void rc_bridge_map_put(SymbolId sym, uint32_t arity, uint8_t is_expr, int ctor) {
    if (2u * (rc_bridge_map_len + 1u) > rc_bridge_map_mask + 1u) {
        size_t cap = rc_bridge_map ? 2u * (rc_bridge_map_mask + 1u) : 1024u;
        RcBridgeSlot *m = (RcBridgeSlot *)calloc(cap, sizeof *m);
        if (!m) abort();
        for (size_t i = 0; rc_bridge_map && i <= rc_bridge_map_mask; i++) {
            if (rc_bridge_map[i].ctor == 0) continue;
            const RcBridgeSlot *s = &rc_bridge_map[i];
            size_t j = (size_t)rc_bridge_hash_key(s->sym, s->arity, s->is_expr) & (cap - 1u);
            while (m[j].ctor != 0) j = (j + 1u) & (cap - 1u);
            m[j] = *s;
        }
        free(rc_bridge_map);
        rc_bridge_map = m;
        rc_bridge_map_mask = cap - 1u;
    }
    size_t i = (size_t)rc_bridge_hash_key(sym, arity, is_expr) & rc_bridge_map_mask;
    while (rc_bridge_map[i].ctor != 0) i = (i + 1u) & rc_bridge_map_mask;
    rc_bridge_map[i] = (RcBridgeSlot){sym, arity, is_expr, ctor >= 0 ? ctor + 1 : -1};
    rc_bridge_map_len++;
}

static inline int rc_bridge_lookup(SymbolId sym, uint32_t arity, uint8_t is_expr) {
    if (__builtin_expect(rc_bridge_map_table != g_symbols, 0)) {
        free(rc_bridge_map);
        rc_bridge_map = NULL;
        rc_bridge_map_mask = rc_bridge_map_len = 0;
        rc_bridge_map_table = g_symbols;
    }
    if (rc_bridge_map) {
        size_t i = (size_t)rc_bridge_hash_key(sym, arity, is_expr) & rc_bridge_map_mask;
        for (;;) {
            const RcBridgeSlot *s = &rc_bridge_map[i];
            if (s->ctor == 0) break;
            if (s->sym == sym && s->arity == arity && s->is_expr == is_expr) return s->ctor > 0 ? s->ctor - 1 : -1;
            i = (i + 1u) & rc_bridge_map_mask;
        }
    }
    if (!rc_bridge_ready || sym == SYMBOL_ID_NONE) return -1;
    int c = rc_bridge_find(sym, arity, is_expr);
    rc_bridge_map_put(sym, arity, is_expr, c);
    return c;
}

/* the first data constructor named NAME of the sort named SORT, or -1 */
static int rc_bridge_ctor_of_sort(const char *name, const char *sort) {
    int best = -1;
    for (uint32_t i = (uint32_t)rc_bridge_name_hash(name) & rc_ctor_index_mask; rc_ctor_index[i];
         i = (i + 1u) & rc_ctor_index_mask) {
        int c = rc_ctor_index[i] - 1;
        if ((best < 0 || c < best) && !rc_ctor_judgment[c] && strcmp(rc_ctor_name(c), name) == 0 &&
            (!sort || strcmp(rc_sort_name(rc_ctor_sort[c]), sort) == 0))
            best = c;
    }
    return best;
}

static void rc_bridge_init(void) {
    if (rc_bridge_ready) return;
    rc_components_init();
    rc_bridge_c_int = rc_bridge_ctor_of_sort("other integer", NULL);
    rc_bridge_c_string = rc_bridge_ctor_of_sort("other string", NULL);
    rc_bridge_c_symbol = rc_bridge_ctor_of_sort("other symbol", NULL);
    rc_bridge_c_expression = rc_bridge_ctor_of_sort("other expression", NULL);
    rc_bridge_c_yes = rc_bridge_ctor_of_sort("yes", "Unit");
    rc_bridge_s_term = rc_bridge_c_int >= 0 ? rc_ctor_sort[rc_bridge_c_int] : 0;
    rc_seq_ctor = rc_bridge_c_expression;   /* compactions keep cons chains flat (rc_rt.c) */
    rc_text_ctor = rc_bridge_c_string;      /* and chains of ASCII characters as texts */
    for (int v = 0; v < 2; v++) {
        rc_bridge_bools[v].h = (TH){(uint16_t)rc_bridge_c_int, RC_SPACE_STATIC, RC_FLAG_BYTES | RC_FLAG_BOOL, 1};
        rc_bridge_bools[v].b[0] = (uint8_t)v;
    }
    for (int ch = 0; ch < 128; ch++) {
        rc_bridge_ascii[ch].h = (TH){(uint16_t)rc_bridge_c_string, RC_SPACE_STATIC, RC_FLAG_BYTES, 1};
        rc_bridge_ascii[ch].b[0] = (uint8_t)ch;
        rc_atoms_ascii_term[ch] = (T *)(void *)&rc_bridge_ascii[ch];   /* a text's elements (rc_atoms.h) */
    }
    rc_text_ascii = rc_atoms_ascii_term;
    rc_bridge_empty_str.h = (TH){(uint16_t)rc_bridge_c_string, RC_SPACE_STATIC, RC_FLAG_BYTES, 0};

    size_t nc = (size_t)(rc_nctors > 0 ? rc_nctors : 1);
    rc_bridge_ctor_sym = (SymbolId *)calloc(nc, sizeof(SymbolId));
    rc_bridge_ctor_sym_known = (uint8_t *)calloc(nc, sizeof(uint8_t));
    rc_bridge_ctor_is_expr = (uint8_t *)calloc(nc, sizeof(uint8_t));
    if (!rc_bridge_ctor_sym || !rc_bridge_ctor_sym_known || !rc_bridge_ctor_is_expr) abort();
    /* an expression constructor's form is its name's, (SYM N): nothing is interned until it is read */
    for (int c = 0; c < rc_nctors; c++) {
        const char *nm = rc_ctor_name(c);
        if (nm[0] != '(' || rc_ctor_judgment[c] || rc_ctor_sort[c] != rc_bridge_s_term || c == rc_bridge_c_expression)
            continue;
        const char *sp = strrchr(nm, ' ');
        if (sp && sp > nm + 1) rc_bridge_ctor_is_expr[c] = 1u;
    }
    int c_true = rc_ctor_by_name_of("%true", 0), c_false = rc_ctor_by_name_of("%false", 0);
    rc_bridge_truths[0] = c_true >= 0 && c_false >= 0 ? RC_NUL_symbolic(c_false) : NULL;
    rc_bridge_truths[1] = c_true >= 0 && c_false >= 0 ? RC_NUL_symbolic(c_true) : NULL;
    rc_bridge_ready = true;
}

/* ---- shared terms ----
 * A value with no parts that are terms (a symbol that is no constructor, a boolean, a short string,
 * the empty expression) is one term for every use: made once, outside the collected spaces
 * (RC_SPACE_STATIC). */

/* symbols that are no constructor of the module, by symbol: one static term each, for the session's
 * symbol table (another table makes them anew) */
typedef struct { SymbolId sym; T *term; } RcBridgeSymTerm;
static RC_HEAP_LOCAL RcBridgeSymTerm *rc_bridge_sym_terms;
static RC_HEAP_LOCAL size_t rc_bridge_sym_terms_cap, rc_bridge_sym_terms_len;
static RC_HEAP_LOCAL const SymbolTable *rc_bridge_sym_terms_table;

static void rc_bridge_sym_terms_clear(void) {
    for (size_t i = 0; i < rc_bridge_sym_terms_cap; i++) free(rc_bridge_sym_terms[i].term);
    free(rc_bridge_sym_terms);
    rc_bridge_sym_terms = NULL;
    rc_bridge_sym_terms_cap = rc_bridge_sym_terms_len = 0;
}

static inline size_t rc_bridge_sym_slot(SymbolId sym, size_t mask) {
    return (size_t)(((uint64_t)sym * UINT64_C(0x9e3779b97f4a7c15)) >> 17) & mask;
}

/* the static term of SYM, a symbol that is no constructor */
static T *rc_bridge_sym_term(SymbolId sym) {
    if (rc_bridge_sym_terms_table != g_symbols) {
        rc_bridge_sym_terms_clear();
        rc_bridge_sym_terms_table = g_symbols;
    }
    if (2u * (rc_bridge_sym_terms_len + 1u) > rc_bridge_sym_terms_cap) {
        size_t cap = rc_bridge_sym_terms_cap ? 2u * rc_bridge_sym_terms_cap : 256u;
        RcBridgeSymTerm *t = (RcBridgeSymTerm *)calloc(cap, sizeof *t);
        if (!t) abort();
        for (size_t i = 0; i < rc_bridge_sym_terms_cap; i++) {
            if (!rc_bridge_sym_terms[i].term) continue;
            size_t j = rc_bridge_sym_slot(rc_bridge_sym_terms[i].sym, cap - 1u);
            while (t[j].term) j = (j + 1u) & (cap - 1u);
            t[j] = rc_bridge_sym_terms[i];
        }
        free(rc_bridge_sym_terms);
        rc_bridge_sym_terms = t;
        rc_bridge_sym_terms_cap = cap;
    }
    size_t mask = rc_bridge_sym_terms_cap - 1u, j = rc_bridge_sym_slot(sym, mask);
    for (; rc_bridge_sym_terms[j].term; j = (j + 1u) & mask)
        if (rc_bridge_sym_terms[j].sym == sym) return rc_bridge_sym_terms[j].term;
    const char *b = symbol_bytes(g_symbols, sym);
    uint32_t n = symbol_len(g_symbols, sym);
    size_t pay = ((size_t)n + 7u) & ~(size_t)7u;
    /* its bytes, then its symbol's id (RC_FLAG_SYMBOL_ID) */
    T *x = (T *)calloc(1, sizeof(TH) + pay + 8u);
    if (!x) abort();
    x->tag = (uint16_t)rc_bridge_c_symbol;
    x->space = RC_SPACE_STATIC;
    x->flags = RC_FLAG_BYTES | RC_FLAG_SYMBOL_ID;
    x->n = n;
    if (n) memcpy(x->k, b, n);
    uint32_t id = (uint32_t)sym;
    memcpy((uint8_t *)x->k + pay, &id, 4);
    rc_bridge_sym_terms[j] = (RcBridgeSymTerm){sym, x};
    rc_bridge_sym_terms_len++;
    return x;
}

/* the empty expression: the static header of the module's "other expression" */
static inline T *rc_bridge_empty_expr(void) { return RC_NUL_symbolic(rc_bridge_c_expression); }

static inline T *rc_bridge_mk_int(int64_t v) {
    return rc_atoms_int((uint16_t)rc_bridge_c_int, v);
}

static inline T *rc_bridge_mk_float(double v) {
    return rc_atoms_float((uint16_t)rc_bridge_c_int, v);
}

static inline T *rc_bridge_mk_bigint_bytes(const char *s, size_t len) {
    return rc_atoms_bigint((uint16_t)rc_bridge_c_int, (const uint8_t *)s, len);
}

static inline T *rc_bridge_mk_bigint_cstr(const char *s) {
    return rc_bridge_mk_bigint_bytes(s, strlen(s));
}

static inline T *rc_bridge_mk_bool(bool v) {
    return (T *)(void *)&rc_bridge_bools[v ? 1 : 0];
}

/* An integer term, machine or big (a bool as 0 or 1 when `bools`), as a big
 * integer of big_integer.h; false for any other term. */
static inline bool rc_bridge_big_of(const T *x, bool bools, CettaBigInteger *out) {
    int64_t iv;
    bool bv;
    const uint8_t *bb;
    size_t bn;
    if (rc_atoms_int_of(x, (uint16_t)rc_bridge_c_int, &iv))
        return cetta_big_set_i64(out, iv);
    if (bools && rc_atoms_bool_of(x, &bv))
        return cetta_big_set_i64(out, bv ? 1 : 0);
    if (!rc_atoms_bigint_of(x, &bb, &bn))
        return false;
    char *text = (char *)malloc(bn + 1u);
    if (!text)
        abort();
    memcpy(text, bb, bn);
    text[bn] = '\0';
    bool ok = cetta_big_set_text(out, text);
    free(text);
    return ok;
}

/* A big integer as a term: a machine integer when it fits. */
static inline T *rc_bridge_mk_big(const CettaBigInteger *x) {
    int64_t small;
    if (cetta_big_fits_i64(x, &small))
        return rc_bridge_mk_int(small);
    char *text = cetta_big_text(x);
    if (!text)
        abort();
    T *r = rc_bridge_mk_bigint_cstr(text);
    free(text);
    return r;
}

/* One operation of the exact-integer theory on integer terms of any size (a
 * bool as 0 or 1 when `bools`): machine integers first, then big integers on
 * the build's engine (big_integer.h), a big integer held as its decimal text.
 * NULL for an undefined call or a term that is no integer. */
static inline T *rc_bridge_exact_integer(CettaExactIntegerV1Operation operation,
                                         const T *a, const T *b, bool bools) {
    int64_t x, y, z;
    if (rc_atoms_int_of(a, (uint16_t)rc_bridge_c_int, &x) &&
        rc_atoms_int_of(b, (uint16_t)rc_bridge_c_int, &y)) {
        switch (cetta_exact_integer_small(operation, x, y, &z)) {
        case CETTA_EXACT_INTEGER_VALUE: return rc_bridge_mk_int(z);
        case CETTA_EXACT_INTEGER_UNDEFINED: return NULL;
        default: break;
        }
    }
    CettaBigInteger ba, bb;
    cetta_big_init(&ba);
    cetta_big_init(&bb);
    T *res = rc_bridge_big_of(a, bools, &ba) && rc_bridge_big_of(b, bools, &bb) &&
             cetta_big_operation(operation, &ba, &ba, &bb)
        ? rc_bridge_mk_big(&ba) : NULL;
    cetta_big_free(&ba);
    cetta_big_free(&bb);
    return res;
}

static inline T *rc_bridge_mk_str(const char *s, size_t len) {
    if (len == 1u && (uint8_t)s[0] < 128u) return (T *)(void *)&rc_bridge_ascii[(uint8_t)s[0]];
    if (len == 0u) return (T *)(void *)&rc_bridge_empty_str;
    return rc_atoms_bytes((uint16_t)rc_bridge_c_string, (const uint8_t *)s, len);
}

static inline T *rc_bridge_mk_cstr(const char *s) {
    return rc_bridge_mk_str(s, strlen(s));
}

static inline T *rc_bridge_mk_sym_id(SymbolId sym) {
    int c = rc_bridge_lookup(sym, 0u, 0u);
    if (c >= 0) return RC_NUL_symbolic(c);
    return rc_bridge_sym_term(sym);
}

static inline T *rc_bridge_mk_sym(const char *name) {
    return rc_bridge_mk_sym_id(symbol_intern_cstr(g_symbols, name));
}

static inline T *rc_bridge_mk_expr_id(SymbolId head, uint32_t arity, T *const *args) {
    int c = rc_bridge_lookup(head, arity, 1u);
    if (c >= 0) {
        if (arity == 0u || !args) return RC_NUL_symbolic(c);
        return rc_mkv((uint16_t)c, arity, args);
    }
    T *head_t = rc_bridge_mk_sym_id(head);
    T *stack_buf[16];
    T **buf = (arity + 1u <= 16u) ? stack_buf : (T **)malloc((size_t)(arity + 1u) * sizeof(T *));
    if (!buf) abort();
    buf[0] = head_t;
    if (arity && args) memcpy(buf + 1, args, (size_t)arity * sizeof(T *));
    T *res = rc_mkv((uint16_t)rc_bridge_c_expression, arity + 1u, buf);
    if (buf != stack_buf) free(buf);
    return res;
}

static inline T *rc_bridge_mk_expr0(SymbolId head) {
    return rc_bridge_mk_expr_id(head, 0u, NULL);
}

static inline T *rc_bridge_mk_expr1(SymbolId head, T *a0) {
    T *args[1] = {a0};
    return rc_bridge_mk_expr_id(head, 1u, args);
}

static inline T *rc_bridge_mk_expr2(SymbolId head, T *a0, T *a1) {
    T *args[2] = {a0, a1};
    return rc_bridge_mk_expr_id(head, 2u, args);
}

static inline T *rc_bridge_mk_expr3(SymbolId head, T *a0, T *a1, T *a2) {
    T *args[3] = {a0, a1, a2};
    return rc_bridge_mk_expr_id(head, 3u, args);
}

static inline T *rc_bridge_mk_expr4(SymbolId head, T *a0, T *a1, T *a2, T *a3) {
    T *args[4] = {a0, a1, a2, a3};
    return rc_bridge_mk_expr_id(head, 4u, args);
}

static inline T *rc_bridge_mk_flat_expr(uint32_t len, T *const *elems) {
    if (len > 0u && RC_IS_HEAP(elems[0])) {
        const T *h = elems[0];
        SymbolId sym = SYMBOL_ID_NONE;
        if (!(h->flags & RC_FLAG_BYTES) && h->n == 0u && !rc_bridge_ctor_is_expr[h->tag]) {
            sym = rc_bridge_ctor_symbol(h->tag);
        } else if ((h->flags & RC_FLAG_BYTES) && !(h->flags & RC_FLAG_ATOM_SUBTYPE) &&
                   h->tag == (uint16_t)rc_bridge_c_symbol) {
            sym = (h->flags & RC_FLAG_SYMBOL_ID) ? (SymbolId)rc_atoms_symbol_id(h)
                                                 : symbol_intern_bytes(g_symbols, rc_bytes(h), h->n);
        }
        if (sym != SYMBOL_ID_NONE) {
            int c = rc_bridge_lookup(sym, len - 1u, 1u);
            if (c >= 0) {
                if (len == 1u) return RC_NUL_symbolic(c);
                return rc_mkv((uint16_t)c, len - 1u, elems + 1);
            }
        }
    }
    return rc_mkv((uint16_t)rc_bridge_c_expression, len, elems);
}

static inline bool rc_bridge_str_of(const T *x, const char **out, size_t *len) {
    if (!RC_IS_HEAP(x) || !(x->flags & RC_FLAG_BYTES) || (x->flags & RC_FLAG_ATOM_SUBTYPE))
        return false;
    if (x->tag != (uint16_t)rc_bridge_c_string) return false;
    *out = (const char *)rc_bytes(x);
    *len = x->n;
    return true;
}

static inline bool rc_bridge_sym_of(const T *x, SymbolId *out) {
    if (!RC_IS_HEAP(x)) return false;
    if (x->flags & RC_FLAG_BYTES) {
        if ((x->flags & RC_FLAG_ATOM_SUBTYPE) || x->tag != (uint16_t)rc_bridge_c_symbol)
            return false;
        *out = (x->flags & RC_FLAG_SYMBOL_ID) ? (SymbolId)rc_atoms_symbol_id(x)
                                              : symbol_intern_bytes(g_symbols, rc_bytes(x), x->n);
        return true;
    }
    if (x->n == 0u && !rc_bridge_ctor_is_expr[x->tag] && rc_bridge_ctor_symbol(x->tag) != SYMBOL_ID_NONE) {
        *out = rc_bridge_ctor_symbol(x->tag);
        return true;
    }
    return false;
}

/* Unpacks a symbol-headed expression (whether a compiled constructor (OP N)
 * or an other-expression node).  Sets *head_sym, *arity, *args. */
static inline bool rc_bridge_is_expr(const T *x, SymbolId *head_sym, uint32_t *arity, T *const **args) {
    if (!RC_IS_HEAP(x) || (x->flags & RC_FLAG_BYTES)) return false;
    if (x->tag == (uint16_t)rc_bridge_c_expression) {
        T *const *k = x->k;
        uint32_t n = x->n;
        if (rc_seq_node(x)) {   /* a slice is its base's elements in place; a cons cell or a text is not read here */
            if (x->flags & (RC_FLAG_SEQ_CONS | RC_FLAG_SEQ_STR)) return false;
            k = x->k[0]->k + RC_ATOMS_INT(x->k[1]);
            n = (uint32_t)RC_ATOMS_INT(x->k[2]);
        }
        if (n == 0u) return false;
        SymbolId sym = SYMBOL_ID_NONE;
        if (!rc_bridge_sym_of(k[0], &sym)) return false;
        *head_sym = sym;
        *arity = n - 1u;
        *args = k + 1;
        return true;
    }
    if (rc_bridge_ctor_is_expr[x->tag]) {
        *head_sym = rc_bridge_ctor_symbol(x->tag);
        *arity = x->n;
        *args = x->k;
        return true;
    }
    return false;
}

/* Unpacks ANY expression (including empty () or non-symbol-headed lists) held as an array of its
 * elements: not a slice or a cons cell (rc_atoms.h's sequences). */
static inline bool rc_bridge_flat_elems(const T *x, T *const **elems_out, uint32_t *len_out, T **tmp_head_out) {
    *tmp_head_out = NULL;
    if (!RC_IS_HEAP(x) || (x->flags & RC_FLAG_BYTES)) return false;
    if (rc_seq_node(x)) {   /* a slice is its base's elements in place; a cons cell or a text is not read here */
        if (x->flags & (RC_FLAG_SEQ_CONS | RC_FLAG_SEQ_STR)) return false;
        *elems_out = x->k[0]->k + RC_ATOMS_INT(x->k[1]);
        *len_out = (uint32_t)RC_ATOMS_INT(x->k[2]);
        return true;
    }
    if (x->tag == (uint16_t)rc_bridge_c_expression) {
        *elems_out = x->k;
        *len_out = x->n;
        return true;
    }
    if (rc_bridge_ctor_is_expr[x->tag]) {
        *tmp_head_out = rc_bridge_mk_sym_id(rc_bridge_ctor_symbol(x->tag));
        *elems_out = x->k;
        *len_out = x->n;
        return true;
    }
    return false;
}

static inline T *rc_bridge_from_atom(const Atom *a) {
    if (!a) return NULL;
    switch (a->kind) {
    case ATOM_SYMBOL:
        return rc_bridge_mk_sym_id(atom_symbol_current_id(a));
    case ATOM_GROUNDED:
        switch (a->ground.gkind) {
        case GV_INT:
            return rc_bridge_mk_int(a->ground.ival);
        case GV_FLOAT:
            return rc_bridge_mk_float(a->ground.fval);
        case GV_BOOL:
            return rc_bridge_mk_bool(a->ground.bval);
        case GV_STRING:
            return rc_bridge_mk_str(a->ground.sval, a->ground.slen);
        case GV_BIGINT: {
            const char *cs = atom_bigint_cstr(a);
            return rc_bridge_mk_bigint_cstr(cs ? cs : "0");
        }
        default:
            return rc_bridge_mk_sym("?grounded");
        }
    case ATOM_EXPR: {
        uint32_t len = (uint32_t)a->expr.len;
        if (len > 0u && a->expr.elems[0]->kind == ATOM_SYMBOL) {
            SymbolId head = atom_symbol_current_id(a->expr.elems[0]);
            uint32_t arity = len - 1u;
            int c = rc_bridge_lookup(head, arity, 1u);
            if (c >= 0) {
                if (arity == 0u) return RC_NUL_symbolic(c);
                T *stack_k[16];
                T **k = arity <= 16u ? stack_k : (T **)malloc((size_t)arity * sizeof(T *));
                if (!k) abort();
                for (uint32_t i = 0u; i < arity; i++) k[i] = rc_bridge_from_atom(a->expr.elems[i + 1u]);
                T *res = rc_mkv((uint16_t)c, arity, k);
                if (k != stack_k) free(k);
                return res;
            }
        }
        if (len == 0u) return rc_bridge_empty_expr();
        T *stack_k[16];
        T **k = len <= 16u ? stack_k : (T **)malloc((size_t)len * sizeof(T *));
        if (!k) abort();
        for (uint32_t i = 0u; i < len; i++) k[i] = rc_bridge_from_atom(a->expr.elems[i]);
        T *res = rc_mkv((uint16_t)rc_bridge_c_expression, len, k);
        if (k != stack_k) free(k);
        return res;
    }
    case ATOM_VAR:
        return rc_bridge_mk_sym_id(atom_symbol_current_id(a));
    }
    return NULL;
}

static inline Atom *rc_bridge_to_atom(Arena *arena, const T *x) {
    if (!x) return NULL;
    int64_t iv;
    if (rc_atoms_int_of(x, (uint16_t)rc_bridge_c_int, &iv))
        return atom_int(arena, iv);
    double fv;
    if (rc_atoms_float_of(x, &fv))
        return atom_float(arena, fv);
    bool bv;
    if (rc_atoms_bool_of(x, &bv))
        return eval_current_language_id() == CETTA_LANGUAGE_PETTA && !rc_bridge_exact
            ? petta_semantics_boolean_value(arena, bv)
            : atom_bool(arena, bv);
    const uint8_t *bb;
    size_t bn;
    if (rc_atoms_bigint_of(x, &bb, &bn)) {
        char stack_s[128];
        char *buf = (bn + 1u <= sizeof stack_s) ? stack_s : (char *)malloc(bn + 1u);
        if (!buf) abort();
        memcpy(buf, bb, bn);
        buf[bn] = '\0';
        Atom *res = atom_bigint(arena, buf);
        if (buf != stack_s) free(buf);
        return res;
    }
    if (RC_IS_HEAP(x) && (x->flags & RC_FLAG_BYTES)) {
        if (x->tag == (uint16_t)rc_bridge_c_string)
            return atom_string_n(arena, (const char *)rc_bytes(x), x->n);
        SymbolId sym = (x->flags & RC_FLAG_SYMBOL_ID) ? (SymbolId)rc_atoms_symbol_id(x)
                                                       : symbol_intern_bytes(g_symbols, rc_bytes(x), x->n);
        return atom_symbol_id(arena, sym);
    }
    if (x->tag == (uint16_t)rc_bridge_c_expression) {
        uint32_t n = rc_seq_len(x);
        if (n == 0u) return atom_expr(arena, NULL, 0u);
        Atom *stack_e[16];
        Atom **elems = n <= 16u ? stack_e : (Atom **)malloc((size_t)n * sizeof(Atom *));
        if (!elems) abort();
        if (!(x->flags & RC_FLAG_SEQ)) {
            for (uint32_t i = 0u; i < n; i++) elems[i] = rc_bridge_to_atom(arena, x->k[i]);
        } else {
            RcSeqIt it;
            T *e;
            uint32_t i = 0u;
            rc_seq_it(&it, x);
            while (rc_seq_next(&it, &e)) elems[i++] = rc_bridge_to_atom(arena, e);
        }
        Atom *res = atom_expr(arena, elems, n);
        if (elems != stack_e) free(elems);
        return res;
    }
    if (rc_bridge_ctor_is_expr[x->tag]) {
        uint32_t len = x->n + 1u;
        Atom *stack_e[16];
        Atom **elems = len <= 16u ? stack_e : (Atom **)malloc((size_t)len * sizeof(Atom *));
        if (!elems) abort();
        elems[0] = atom_symbol_id(arena, rc_bridge_ctor_symbol(x->tag));
        for (uint32_t i = 0u; i < x->n; i++) elems[i + 1u] = rc_bridge_to_atom(arena, x->k[i]);
        Atom *res = atom_expr(arena, elems, len);
        if (elems != stack_e) free(elems);
        return res;
    }
    if (rc_bridge_ctor_symbol(x->tag) != SYMBOL_ID_NONE)
        return atom_symbol_id(arena, rc_bridge_ctor_symbol(x->tag));
    return atom_symbol(arena, rc_ctor_name(x->tag));
}

#endif /* RC_CETTA_BRIDGE_H */
