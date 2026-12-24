/* definition_run_v1.c - a program run on a language definition that rulec compiled to C.
 *
 *   cc -O2 -I TREE -I TREE/native/rule_runtime -I TREE/native/rule_components \
 *      -DDEFINITION='"definition.c"' definition_run_v1.c -lgmp -lpthread -o run
 *   run [--trace FILE | --receipt FILE] PROGRAM        (PROGRAM a file, or - for the standard input)
 *
 * PROGRAM is the program as cetta --print-syntax atoms prints it, one statement a line: an atom
 * (sym "f"), (var "x" 0), (str "text"), (gnd "1"), (A ..), or a query (run A).
 *
 * This file knows no language.  Of a definition it uses the judgments initial/0, load/2 and ask/2 and
 * the constructors of Programs.module: an atom of the program becomes symbol(N), variable(N),
 * grounded(int(I) | string(T) | bool(tt | ff) | opaque(T)) or expression([..]).  The variables of one
 * statement are named apart from every other statement's.  A statement is loaded, a query asked, in the
 * order of the program, up to the state ended(); each derivation of a reply is a reply.  Where the replies to a query
 * leave different states, no state is the one that a later statement meets, and the run stops before it.
 *
 * Printed: one event a line, in the form of cetta --run-observation.  A query's answers and output are
 * events of the query; its end carries "stop": 0 when it replied, 4 when it failed, "uncovered" when the
 * definition says that it does not state an operation the query needs (a failure with the reason
 * notStated(A)), and "no-rule" when no rule applies, with the judgment that had none.
 *
 * --trace writes, for each query, the rules of its derivation of ask/2 in the order of the derivation, 16 bits a rule
 * (rc_rt.h), as tools/rulec/rulec_tracecheck --many reads them.  --receipt writes those of initial/0 and load/2 as
 * well, in the order they were asked: from the program, the rules and this file alone a checker can compute every
 * term of the run again. */
#define _GNU_SOURCE
#include <ctype.h>
#include <limits.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <gmp.h>

#include "native/rule_runtime/rc_rt.c"
#include "native/rule_components/rc_atoms.c"

/* the judgment whose rules were tried last without one that applies */
static int without_rule = -1;
static inline T *definition_no_rule(int j) { without_rule = j; return rc_no_rule(j); }
#define rc_no_rule(j) definition_no_rule(j)
#include DEFINITION
#undef rc_no_rule

static _Noreturn void stop(const char *what) { fflush(stdout); fprintf(stderr, "definition run: %s\n", what); exit(3); }
static void *grow(void *p, size_t n) { p = realloc(p, n ? n : 1); if (!p) stop("out of memory"); return p; }

/* ---- the constructors a definition shares with this file ------------------------------------------- */

static int named(const char *name) {
    for (int c = 0; c < rc_nctors; c++) if (!strcmp(rc_ctor_name(c), name)) return c;
    fflush(stdout);
    fprintf(stderr, "definition run: the definition has no %s\n", name);
    exit(3);
}
static struct {
    int integer, text, name, other;                        /* the open constants of the atoms representation */
    int tt, ff, of_int, of_string, of_bool, of_opaque, symbol, variable, grounded, expression, nil, cons;
    int no_text, then_text, reply, failure, not_stated, ended, initial, load, ask, space, mark;
} k;
static void read_constructors(void) {
    k.integer = named("other integer"); k.text = named("other string"); k.name = named("other symbol");
    k.other = named("other expression");
    k.tt = named("tt"); k.ff = named("ff"); k.of_int = named("(int 1)"); k.of_string = named("(string 1)");
    k.of_bool = named("(bool 1)"); k.of_opaque = named("(opaque 1)"); k.space = named("(space 1)"); k.mark = named("(mark 1)");
    k.symbol = named("(symbol 1)"); k.variable = named("(variable 1)"); k.grounded = named("(grounded 1)");
    k.expression = named("(expression 1)"); k.nil = named("[]"); k.cons = named("(:: 2)");
    k.no_text = named("no-text"); k.then_text = named("(text 2)");
    k.reply = named("(reply 3)"); k.failure = named("(failure 3)"); k.not_stated = named("(notStated 1)"); k.ended = named("ended");
    k.initial = named("initial/0"); k.load = named("load/2"); k.ask = named("ask/2");
}
static T *one(int c, T *x) { T *a[1] = {x}; return rc_construct(c, a); }
static T *two(int c, T *x, T *y) { T *a[2] = {x, y}; return rc_construct(c, a); }
static T *constant(int c) { return rc_construct(c, NULL); }

/* a name: the constructor the rules mention, or the name itself.  Names the rules mention are found by
 * a table made once */
static int *name_table; static size_t name_slots;
static uint64_t hash_of(const char *s, size_t n) { uint64_t h = 1469598103934665603ull; for (size_t i = 0; i < n; i++) { h ^= (uint8_t)s[i]; h *= 1099511628211ull; } return h; }
static void index_names(void) {
    name_slots = 64;
    while (name_slots < 4u * (size_t)rc_nctors) name_slots *= 2;
    name_table = grow(NULL, name_slots * sizeof *name_table);
    memset(name_table, 0, name_slots * sizeof *name_table);
    for (int c = 0; c < rc_nctors; c++) {
        if (rc_ctor_judgment[c] || rc_ctor_arity[c]) continue;
        const char *s = rc_ctor_name(c);
        size_t i = hash_of(s, strlen(s)) & (name_slots - 1);
        while (name_table[i]) i = (i + 1) & (name_slots - 1);
        name_table[i] = c + 1;
    }
}
static T *name_term(const char *s, size_t n) {
    for (size_t i = hash_of(s, n) & (name_slots - 1); name_table[i]; i = (i + 1) & (name_slots - 1)) {
        const char *at = rc_ctor_name(name_table[i] - 1);
        if (strlen(at) == n && !memcmp(at, s, n)) return constant(name_table[i] - 1);
    }
    return rc_atoms_bytes((uint16_t)k.name, (const uint8_t *)s, n);
}

/* ---- integers of any size: a word, or the decimal digits ------------------------------------------- */

static T *integer_of(const mpz_t z) {
    if (mpz_fits_slong_p(z)) return rc_atoms_int((uint16_t)k.integer, mpz_get_si(z));
    char *s = mpz_get_str(NULL, 10, z);
    T *r = rc_atoms_bigint((uint16_t)k.integer, (const uint8_t *)s, strlen(s));
    free(s);
    return r;
}
static bool integer_into(T *x, mpz_t z) {
    int64_t v;
    const uint8_t *b;
    size_t n;
    if (rc_atoms_int_of(x, (uint16_t)k.integer, &v)) { mpz_init_set_si(z, v); return true; }
    if (!rc_atoms_bigint_of(x, &b, &n)) return false;
    char *s = grow(NULL, n + 1);
    memcpy(s, b, n);
    s[n] = 0;
    mpz_init_set_str(z, s, 10);
    free(s);
    return true;
}
static T *integer_with(T *a, T *b, void (*f)(mpz_ptr, mpz_srcptr, mpz_srcptr)) {
    mpz_t x, y, r;
    if (!integer_into(a, x) || !integer_into(b, y)) stop("a built-in relation on integers was asked of another value");
    mpz_init(r);
    f(r, x, y);
    T *v = integer_of(r);
    mpz_clears(x, y, r, NULL);
    return v;
}
#define WORDS(a, b, x, y) (rc_atoms_int_of(a, (uint16_t)k.integer, &(x)) && rc_atoms_int_of(b, (uint16_t)k.integer, &(y)))
T *definition_int_add(T *a, T *b) {
    int64_t x, y, r;
    if (WORDS(a, b, x, y) && !__builtin_add_overflow(x, y, &r)) return rc_atoms_int((uint16_t)k.integer, r);
    return integer_with(a, b, mpz_add);
}
T *definition_int_subtract(T *a, T *b) {
    int64_t x, y, r;
    if (WORDS(a, b, x, y) && !__builtin_sub_overflow(x, y, &r)) return rc_atoms_int((uint16_t)k.integer, r);
    return integer_with(a, b, mpz_sub);
}
T *definition_int_multiply(T *a, T *b) {
    int64_t x, y, r;
    if (WORDS(a, b, x, y) && !__builtin_mul_overflow(x, y, &r)) return rc_atoms_int((uint16_t)k.integer, r);
    return integer_with(a, b, mpz_mul);
}
T *definition_int_modulo(T *a, T *b) {
    int64_t x, y;
    if (WORDS(a, b, x, y)) {
        if (!y) stop("a built-in relation was asked for a remainder by 0");
        if (y == -1) return rc_atoms_int((uint16_t)k.integer, 0);
        int64_t r = x % y;
        return rc_atoms_int((uint16_t)k.integer, r && (r < 0) != (y < 0) ? r + y : r);
    }
    return integer_with(a, b, mpz_fdiv_r);
}
/* Every exact quotient comes with a nonzero divisor and a zero
 * remainder in the calling definition. Check the domain again at
 * the arithmetic boundary, including for other definitions. */
static void divide_exact(mpz_ptr r, mpz_srcptr x, mpz_srcptr y) {
    if (!mpz_sgn(y) || !mpz_divisible_p(x, y))
        stop("integer division requires a nonzero divisor and a multiple");
    mpz_divexact(r, x, y);
}
T *definition_int_exact_divide(T *a, T *b) {
    return integer_with(a, b, divide_exact);
}
T *definition_int_and(T *a, T *b) { return integer_with(a, b, mpz_and); }
T *definition_int_or(T *a, T *b) { return integer_with(a, b, mpz_ior); }
T *definition_int_xor(T *a, T *b) { return integer_with(a, b, mpz_xor); }

static void shift_left(mpz_ptr r, mpz_srcptr x, mpz_srcptr y) {
    if (mpz_sgn(y) < 0) stop("negative left shift count");
    if (!mpz_sgn(x)) { mpz_set_ui(r, 0); return; }
    if (!mpz_fits_ulong_p(y)) stop("left shift count out of range");
    mp_bitcnt_t amount = mpz_get_ui(y);
    /* A GMP integer stores its limb count in a signed int. Include
     * the input limbs and room for the carry in that range check. */
    if (amount / GMP_NUMB_BITS >= (mp_bitcnt_t)INT_MAX - mpz_size(x))
        stop("left shift result too large");
    mpz_mul_2exp(r, x, amount);
}
static void shift_right(mpz_ptr r, mpz_srcptr x, mpz_srcptr y) {
    if (mpz_sgn(y) < 0) stop("negative right shift count");
    if (!mpz_fits_ulong_p(y) || mpz_get_ui(y) >= mpz_sizeinbase(x, 2)) {
        mpz_set_si(r, mpz_sgn(x) < 0 ? -1 : 0);
        return;
    }
    mpz_fdiv_q_2exp(r, x, mpz_get_ui(y));
}
T *definition_int_shift_left(T *a, T *b) { return integer_with(a, b, shift_left); }
T *definition_int_shift_right(T *a, T *b) { return integer_with(a, b, shift_right); }
T *definition_int_bit_length(T *a) {
    mpz_t x;
    if (!integer_into(a, x)) stop("bit length requires an integer");
    size_t bits = mpz_sgn(x) ? mpz_sizeinbase(x, 2) : 0;
    mpz_clear(x);
    return rc_atoms_int((uint16_t)k.integer, (int64_t)bits);
}

T *definition_int_less(T *a, T *b) {
    int64_t x, y;
    if (WORDS(a, b, x, y)) return constant(x < y ? k.tt : k.ff);
    mpz_t u, v;
    if (!integer_into(a, u) || !integer_into(b, v)) stop("a built-in relation on integers was asked of another value");
    bool less = mpz_cmp(u, v) < 0;
    mpz_clears(u, v, NULL);
    return constant(less ? k.tt : k.ff);
}

/* ---- texts of names and numbers -------------------------------------------------------------------- */

static const uint8_t *bytes_of(T *x, size_t *n) {   /* a name or a text: a constant of the rules or its bytes */
    if (RC_IS_HEAP(x) && (x->flags & RC_FLAG_BYTES)) { *n = x->n; return rc_bytes(x); }
    const char *s = rc_ctor_name(x->tag);
    *n = strlen(s);
    if (s[0] == '"' && *n >= 2) { s++; *n -= 2; }       /* a text the rules mention is named with its quotes */
    return (const uint8_t *)s;
}
T *definition_text_of_name(T *name) { size_t n; const uint8_t *b = bytes_of(name, &n); return rc_atoms_bytes((uint16_t)k.text, b, n); }
T *definition_name_after(T *name) {
    size_t n;
    const uint8_t *b = bytes_of(name, &n);
    char *next = grow(NULL, n + 1);
    memcpy(next, b, n);
    next[n] = '\'';
    T *r = name_term(next, n + 1);
    free(next);
    return r;
}
T *definition_text_of_integer(T *x) {
    mpz_t z;
    if (!integer_into(x, z)) stop("a built-in relation on integers was asked of another value");
    char *s = mpz_get_str(NULL, 10, z);
    T *r = rc_atoms_bytes((uint16_t)k.text, (const uint8_t *)s, strlen(s));
    free(s);
    mpz_clear(z);
    return r;
}
T *definition_text_append(T *left, T *right) {
    size_t n, m;
    const uint8_t *a = bytes_of(left, &n), *b = bytes_of(right, &m);
    if (m > SIZE_MAX - n) stop("text too long");
    uint8_t *joined = grow(NULL, n + m);
    if (n) memcpy(joined, a, n);
    if (m) memcpy(joined + n, b, m);
    T *r = rc_atoms_bytes((uint16_t)k.text, joined, n + m);
    free(joined);
    return r;
}
T *definition_text_quoted(T *text) {
    size_t n, m = 0;
    const uint8_t *b = bytes_of(text, &n);
    uint8_t *q = grow(NULL, 2 * n + 2);
    q[m++] = '"';
    for (size_t i = 0; i < n; i++) { if (b[i] == '"' || b[i] == '\\') q[m++] = '\\'; q[m++] = b[i]; }
    q[m++] = '"';
    T *r = rc_atoms_bytes((uint16_t)k.text, q, m);
    free(q);
    return r;
}

/* ---- a statement read ------------------------------------------------------------------------------ */

typedef struct { const char *p, *end; unsigned long statement; char *buf; size_t cap; } In;
static void blanks(In *in) { while (in->p < in->end && isspace((unsigned char)*in->p)) in->p++; }
static void expect(In *in, char c) { blanks(in); if (in->p == in->end || *in->p != c) stop("the program is not in the form of --print-syntax atoms"); in->p++; }
static size_t quoted(In *in) {   /* a quoted text, unescaped into in->buf */
    size_t n = 0;
    expect(in, '"');
    for (;;) {
        if (in->p == in->end) stop("a quoted text does not end");
        char c = *in->p++;
        if (c == '"') break;
        if (c == '\\' && in->p < in->end) {
            c = *in->p++;
            c = c == 'n' ? '\n' : c == 't' ? '\t' : c == 'r' ? '\r' : c;
        }
        if (n + 64 > in->cap) in->buf = grow(in->buf, in->cap = 2 * in->cap + 256);
        in->buf[n++] = c;
    }
    in->buf[n] = 0;
    return n;
}
static bool word(In *in, const char *w) {
    size_t n = strlen(w);
    blanks(in);
    if ((size_t)(in->end - in->p) <= n || memcmp(in->p, w, n) || in->p[n] != ' ') return false;
    in->p += n;
    return true;
}
static T *integer_text(const char *s, size_t n) {
    size_t i = n && (s[0] == '-' || s[0] == '+');
    if (i == n) return NULL;
    for (size_t j = i; j < n; j++) if (!isdigit((unsigned char)s[j])) return NULL;
    mpz_t z;
    mpz_init_set_str(z, s[0] == '+' ? s + 1 : s, 10);
    T *r = integer_of(z);
    mpz_clear(z);
    return r;
}
static T *read_atom(In *in) {
    expect(in, '(');
    if (word(in, "sym")) { size_t n = quoted(in); expect(in, ')'); return one(k.symbol, name_term(in->buf, n)); }
    if (word(in, "str")) {
        size_t n = quoted(in);
        expect(in, ')');
        return one(k.grounded, one(k.of_string, rc_atoms_bytes((uint16_t)k.text, (const uint8_t *)in->buf, n)));
    }
    if (word(in, "var")) {
        size_t n = quoted(in);
        blanks(in);
        long occurrence = strtol(in->p, (char **)&in->p, 10);
        expect(in, ')');
        n += (size_t)sprintf(in->buf + n, "#%lu.%ld", in->statement, occurrence);   /* (quoted leaves room) */
        return one(k.variable, rc_atoms_bytes((uint16_t)k.name, (const uint8_t *)in->buf, n));
    }
    if (word(in, "gnd")) {
        size_t n = quoted(in);
        expect(in, ')');
        T *i = integer_text(in->buf, n);
        if (i) return one(k.grounded, one(k.of_int, i));
        if (!strcmp(in->buf, "True") || !strcmp(in->buf, "False"))
            return one(k.grounded, one(k.of_bool, constant(in->buf[0] == 'T' ? k.tt : k.ff)));
        return one(k.grounded, one(k.of_opaque, rc_atoms_bytes((uint16_t)k.text, (const uint8_t *)in->buf, n)));
    }
    size_t n = 0, cap = 0;
    T **items = NULL;
    for (;;) {
        blanks(in);
        if (in->p < in->end && *in->p == ')') { in->p++; break; }
        if (n == cap) items = grow(items, (cap = 2 * cap + 8) * sizeof *items);
        items[n] = read_atom(in);
        n++;
    }
    T *list = constant(k.nil);
    while (n) list = two(k.cons, items[--n], list);
    free(items);
    return one(k.expression, list);
}

/* ---- values written -------------------------------------------------------------------------------- */

static void hex_bytes(const uint8_t *b, size_t n) { putchar('"'); for (size_t i = 0; i < n; i++) printf("%02x", b[i]); putchar('"'); }
static void hex(T *x) { size_t n; const uint8_t *b = bytes_of(x, &n); hex_bytes(b, n); }
static void decimal(T *x) {
    mpz_t z;
    if (!integer_into(x, z)) { size_t n; const uint8_t *b = bytes_of(x, &n); printf("%.*s", (int)n, (const char *)b); return; }
    mpz_out_str(stdout, 10, z);
    mpz_clear(z);
}
static struct { struct { char *text; size_t n; } *names; size_t n, cap; } seen;   /* the variables met, numbered as they are met */
static size_t variable_number(T *name) {
    size_t n;
    const uint8_t *b = bytes_of(name, &n);
    for (size_t i = 0; i < seen.n; i++) if (seen.names[i].n == n && !memcmp(seen.names[i].text, b, n)) return i;
    if (seen.n == seen.cap) seen.names = grow(seen.names, (seen.cap = 2 * seen.cap + 8) * sizeof *seen.names);
    seen.names[seen.n].text = grow(NULL, n);
    memcpy(seen.names[seen.n].text, b, n);
    seen.names[seen.n].n = n;
    return seen.n++;
}
static void token(bool *first, const char *kind) { printf("%s[\"%s\",", *first ? "" : ",", kind); *first = false; }
static void write_value(T *x, bool *first) {
    if (x->tag == k.expression) {
        long n = 0;
        for (T *l = x->k[0]; l->tag == k.cons; l = l->k[1]) n++;
        token(first, "expression");
        printf("%ld]", n);
        for (T *l = x->k[0]; l->tag == k.cons; l = l->k[1]) write_value(l->k[0], first);
        return;
    }
    if (x->tag == k.symbol) { token(first, "symbol"); hex(x->k[0]); putchar(']'); return; }
    if (x->tag == k.variable) { token(first, "variable"); printf("%zu]", variable_number(x->k[0])); return; }
    if (x->tag == k.grounded) {
        T *v = x->k[0];
        if (v->tag == k.of_int) {
            const uint8_t *digits;
            size_t n;
            if (rc_atoms_bigint_of(v->k[0], &digits, &n)) { token(first, "big-integer"); hex_bytes(digits, n); putchar(']'); return; }
            token(first, "integer"); putchar('"'); decimal(v->k[0]); fputs("\"]", stdout);
            return;
        }
        if (v->tag == k.of_string) { token(first, "string"); hex(v->k[0]); putchar(']'); return; }
        if (v->tag == k.of_bool) { token(first, "boolean"); fputs(v->k[0]->tag == k.tt ? "true]" : "false]", stdout); return; }
        if (v->tag == k.of_opaque) {
            size_t n;
            const char *s = (const char *)bytes_of(v->k[0], &n);
            char text[64], *end = text;
            double d = 0;
            if (n && n < sizeof text) { memcpy(text, s, n); text[n] = 0; d = strtod(text, &end); }
            if (end != text && !*end) { uint64_t u; memcpy(&u, &d, 8); token(first, "float64"); printf("\"%016llx\"]", (unsigned long long)u); return; }
        }
        bool known = v->tag == k.space || v->tag == k.mark;     /* else a value of the definition's own: its name */
        token(first, v->tag == k.space ? "space" : v->tag == k.mark ? "internal-tag" : "value");
        if (known) decimal(v->k[0]); else printf("\"%s\"", rc_ctor_name(v->tag));
        putchar(']');
        return;
    }
    token(first, "unobserved");
    printf("\"%s\"]", rc_ctor_name(x->tag));
}
static void text_out(const uint8_t *b, size_t n) {   /* bytes within a JSON string */
    for (size_t i = 0; i < n; i++) {
        if (b[i] == '"' || b[i] == '\\') printf("\\%c", b[i]);
        else if (b[i] < 0x20) printf("\\u%04x", b[i]);
        else putchar(b[i]);
    }
}
static void write_term(T *x) {   /* a reason, any term of the definition, as a reader sees it */
    size_t n;
    if (RC_IS_IMM(x) || (RC_IS_HEAP(x) && (x->flags & RC_FLAG_BIGINT))) { decimal(x); return; }
    if (RC_IS_HEAP(x) && (x->flags & RC_FLAG_BYTES)) { const uint8_t *b = bytes_of(x, &n); text_out(b, n); return; }
    if (x->tag == k.symbol || x->tag == k.grounded || x->tag == k.of_int || x->tag == k.of_bool || x->tag == k.of_opaque) {
        write_term(x->k[0]);
        return;
    }
    if (x->tag == k.variable) { putchar('$'); write_term(x->k[0]); return; }
    if (x->tag == k.of_string) { fputs("\\\"", stdout); write_term(x->k[0]); fputs("\\\"", stdout); return; }
    if (x->tag == k.expression || x->tag == k.cons || x->tag == k.nil) {
        putchar('(');
        for (T *l = x->tag == k.expression ? x->k[0] : x; l->tag == k.cons; l = l->k[1]) {
            write_term(l->k[0]);
            if (l->k[1]->tag == k.cons) putchar(' ');
        }
        putchar(')');
        return;
    }
    const uint8_t *name = bytes_of(x, &n);
    if (name[0] != '(') { text_out(name, n); return; }
    putchar('(');
    text_out(name + 1, (size_t)(strrchr((const char *)name, ' ') - (const char *)name - 1));
    for (uint32_t i = 0; i < x->n; i++) { putchar(' '); write_term(x->k[i]); }
    putchar(')');
}

/* ---- a program run --------------------------------------------------------------------------------- */

typedef struct { RcK k; T **replies; size_t n, cap; } Replies;
static void one_reply(const RcK *at, T *r) {
    Replies *rs = (Replies *)(void *)at;
    if (rs->n == rs->cap) rs->replies = grow(rs->replies, (rs->cap = 2 * rs->cap + 64) * sizeof *rs->replies);
    rs->replies[rs->n++] = r;
}
static FILE *trace;
static bool receipt;
static void keep_trace(const uint16_t *events, size_t n, void *unused) {
    (void)unused;
    if (fwrite(events, sizeof *events, n, trace) != n) stop("the trace cannot be written");
}
static size_t solve(int judgment, T *a, T *b, T ***out) {   /* the values of a judgment, up to the next one asked */
    static Replies rs = {{one_reply}, NULL, 0, 0};
    T *args[2] = {a, b};
    rs.n = 0;
    without_rule = -1;
    bool traced = trace && (receipt || judgment == k.ask);
    if (traced) rc_trace_start(65536);
    rc_solve(judgment, args, &rs.k);
    if (traced) rc_trace_stop();
    *out = rs.replies;
    return rs.n;
}
static int run_program(const char *text, size_t length) {
    In in = {text, text + length, 0, grow(NULL, 256), 256};
    T **replies;
    long query = 0, queries = 0, ended = 0;
    const char *line_end;
    for (const char *p = text; p < in.end; p = line_end + 1) {
        line_end = memchr(p, '\n', (size_t)(in.end - p));
        if (!line_end) line_end = in.end;
        if (line_end - p > 5 && !memcmp(p, "(run ", 5)) queries++;
    }
    puts("{\"event\":\"header\",\"version\":1,\"answers\":\"definition\"}");
    if (solve(k.initial, NULL, NULL, &replies) != 1) stop("initial() has no value, or several");
    T *state = replies[0];
    int status = 0;
    for (; !status && state->tag != k.ended; in.statement++) {
        blanks(&in);
        if (in.p == in.end) break;
        bool asks = in.end - in.p > 5 && !memcmp(in.p, "(run ", 5);
        if (asks) in.p += 5;
        T *a = read_atom(&in);
        if (asks) expect(&in, ')');
        if (!asks) {
            size_t n = solve(k.load, state, a, &replies);
            if (n != 1) {
                printf("{\"event\":\"load\",\"statement\":%lu,\"stop\":\"no-rule\",\"judgment\":\"%s\"}\n", in.statement + 1, without_rule < 0 ? "load" : rc_ctor_name(without_rule));
                status = 5;
                break;
            }
            state = replies[0];
            continue;
        }
        query++;
        printf("{\"event\":\"begin\",\"query\":%ld}\n", query);
        size_t n = solve(k.ask, state, a, &replies);
        if (!n) {
            printf("{\"event\":\"end\",\"query\":%ld,\"stop\":\"no-rule\",\"judgment\":\"%s\"}\n", query, without_rule < 0 ? "?" : rc_ctor_name(without_rule));
            status = 5;
            break;
        }
        bool failed = false;
        for (size_t r = 0; r < n && !status; r++) {
            T *x = replies[r];
            if (x->k[1]->tag == k.then_text) {
                printf("{\"event\":\"effect\",\"query\":%ld,\"channel\":0,\"bytes\":\"", query);
                for (T *l = x->k[1]; l->tag == k.then_text; l = l->k[1]) {
                    size_t m;
                    const uint8_t *b = bytes_of(l->k[0], &m);
                    for (size_t i = 0; i < m; i++) printf("%02x", b[i]);
                }
                puts("\"}");
            }
            if (x->tag == k.reply)
                for (T *l = x->k[0]; l->tag == k.cons; l = l->k[1]) {
                    bool first = true;
                    printf("{\"event\":\"answer\",\"query\":%ld,\"value\":[", query);
                    write_value(l->k[0], &first);
                    puts("],\"complete\":true}");
                }
            else {
                bool uncovered = x->k[0]->tag == k.not_stated;
                printf("{\"event\":\"end\",\"query\":%ld,\"stop\":%s,\"reason\":\"", query, uncovered ? "\"uncovered\"" : "4");
                write_term(x->k[0]);
                puts("\"}");
                if (uncovered) status = 6; else failed = true;
            }
            state = x->k[2];
        }
        bool apart = false;
        for (size_t r = 1; r < n; r++) apart = apart || !rc_term_equal(replies[0]->k[2], replies[r]->k[2]);
        blanks(&in);
        if (apart && in.p < in.end) stop("the replies to a query leave different states, and the program goes on");
        if (!status && !failed) { printf("{\"event\":\"end\",\"query\":%ld,\"stop\":0}\n", query); ended++; }
    }
    if (!status && ended < query) status = 2;
    printf("{\"event\":\"final\",\"dialect_exit\":%d,\"queries_declared\":%ld,\"queries_unsettled\":%ld}\n", status, queries, queries - ended);
    free(in.buf);
    return status;
}

static char *program; static size_t program_length;
/* judgments that recurse keep their frames on the stack of the run, which ends somewhere */
static char below[65536];
static void too_deep(int number) {
    static const char what[] = "definition run: the derivation is deeper than the stack of the run\n";
    (void)number;
    if (write(2, what, sizeof what - 1) < 0) _exit(1);
    _exit(3);
}
static void *run_thread(void *status) {
    stack_t other = {.ss_sp = below, .ss_size = sizeof below};
    struct sigaction action = {.sa_handler = too_deep, .sa_flags = SA_ONSTACK};
    sigaltstack(&other, NULL);
    sigaction(SIGSEGV, &action, NULL);
    rc_runtime_init(0);
    rc_components_init();
    read_constructors();
    index_names();
    *(int *)status = run_program(program, program_length);
    fflush(stdout);
    return NULL;
}
int main(int argc, char **argv) {
    if (argc == 4 && (!strcmp(argv[1], "--trace") || !strcmp(argv[1], "--receipt"))) {
        receipt = !strcmp(argv[1], "--receipt");
        trace = fopen(argv[2], "wb");
        if (!trace) { perror(argv[2]); return 2; }
        rc_trace_set_sink(keep_trace, NULL);
        argv += 2;
        argc -= 2;
    }
    if (argc != 2) { fprintf(stderr, "usage: %s [--trace FILE | --receipt FILE] PROGRAM\n", argv[0]); return 2; }
    FILE *f = strcmp(argv[1], "-") ? fopen(argv[1], "rb") : stdin;
    if (!f) { perror(argv[1]); return 2; }
    size_t cap = 0, got;
    do {
        if (program_length + 65536 > cap) program = grow(program, cap = 2 * cap + 65536);
        got = fread(program + program_length, 1, 65536, f);
        program_length += got;
    } while (got);
    pthread_attr_t attr;
    pthread_t run;
    int status = 1;
    pthread_attr_init(&attr);
    pthread_attr_setstacksize(&attr, (size_t)1 << 30);
    if (pthread_create(&run, &attr, run_thread, &status)) stop("no stack for the run");
    pthread_join(run, NULL);
    if (trace && fclose(trace)) stop("the trace cannot be written");
    return status;
}
