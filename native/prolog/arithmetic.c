#include "activation.h"
#include <errno.h>
#include "exact_integer.h"
#include "grounded.h"
#include "numeric_bounds.h"

/* Evaluate to a register. Only an escaping result or an error culprit
 * needs storage in the caller's term representation. */
typedef CettaPlainScalar Number;
static bool whole(Number *out, int64_t i) {
    *out = (Number){.kind = CETTA_PLAIN_SCALAR_INT, .as.integer = i};
    return true;
}
static bool floating(Number *out, double f) {
    *out = (Number){.kind = CETTA_PLAIN_SCALAR_FLOAT, .as.floating = f};
    return true;
}
static bool integral(Number x) {
    return x.kind == CETTA_PLAIN_SCALAR_INT;
}
static double numeric(Number x) {
    return integral(x) ? (double)x.as.integer : x.as.floating;
}
static Term *as_cell(Pl *p, Number x) {
    return integral(x) ? integer(p, x.as.integer) : real(p, x.as.floating);
}
static bool eval_error(Pl *p, Name reason) {
    return pl_error(p, "evaluation_error", reason, NULL);
}
static bool overflow(Pl *p) {
    return eval_error(p, "int_overflow");
}
static bool checked_float(Pl *p, Number *out, double value) {
    if (isnan(value))
        return eval_error(p, "undefined");
    if (isinf(value))
        return eval_error(p, "float_overflow");
    if (errno == ERANGE && value == 0)
        return eval_error(p, "underflow");
    return floating(out, value);
}

/* Arithmetic comparisons and min/max compare values. Term order and
 * unification separately distinguish integers from floats. */
static int numeric_order(Number x, Number y) {
    if (integral(x)) {
        if (integral(y))
            return (x.as.integer > y.as.integer) - (x.as.integer < y.as.integer);
        return cetta_numeric_compare_int_with_double(x.as.integer, y.as.floating);
    }
    if (integral(y))
        return -cetta_numeric_compare_int_with_double(y.as.integer, x.as.floating);
    return (x.as.floating > y.as.floating) - (x.as.floating < y.as.floating);
}

/* The ISO bounded profile observes promotion as an evaluation error. */
static bool exact(Pl *p, Number *out, CettaExactIntegerV1Operation op, int64_t a, int64_t b) {
    int64_t result;
    switch (cetta_exact_integer_small(op, a, b, &result)) {
    case CETTA_EXACT_INTEGER_VALUE: return whole(out, result);
    case CETTA_EXACT_INTEGER_UNDEFINED: return eval_error(p, "zero_divisor");
    case CETTA_EXACT_INTEGER_PROMOTE: return overflow(p);
    }
    abort();
}
static bool int_power(Pl *p, Number *out, int64_t base, int64_t n) {
    int64_t result = 1;
    if (n < 0) {
        if (!base)
            return eval_error(p, "undefined");
        if (base == 1 || base == -1)
            return whole(out, n % 2 ? base : 1);
        return pl_type(p, "float", integer(p, base));
    }
    while (n) {
        if ((n & 1) && cetta_exact_integer_small(CETTA_EXACT_INTEGER_V1_MUL, result, base,
                                                 &result) != CETTA_EXACT_INTEGER_VALUE)
            return overflow(p);
        n >>= 1;
        if (n && cetta_exact_integer_small(CETTA_EXACT_INTEGER_V1_MUL, base, base, &base) !=
                     CETTA_EXACT_INTEGER_VALUE)
            return overflow(p);
    }
    return whole(out, result);
}
static bool int_op(Pl *p, Name op, Number x, Number y, Number *out) {
    if (!integral(x) || !integral(y))
        return pl_type(p, "integer", as_cell(p, integral(x) ? y : x));
    int64_t a = x.as.integer, b = y.as.integer;
    if (!strcmp(op, "/\\"))
        return whole(out, a & b);
    if (!strcmp(op, "\\/"))
        return whole(out, a | b);
    if (!strcmp(op, "xor"))
        return whole(out, a ^ b);
    if (!strcmp(op, "<<") || !strcmp(op, ">>")) {
        bool left = (op[0] == '<') != (b < 0);
        uint64_t shift = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
        if (!left)
            return whole(out, shift >= 64 ? (a < 0 ? -1 : 0) : a >> shift);
        if (!a)
            return whole(out, 0);
        if (shift >= 64)
            return overflow(p);
        __int128 z = (__int128)a * ((__int128)1 << shift);
        return z < INT64_MIN || z > INT64_MAX ? overflow(p) : whole(out, (int64_t)z);
    }
    if (!strcmp(op, "//"))
        return exact(p, out, CETTA_EXACT_INTEGER_V1_TQUOT, a, b);
    if (!strcmp(op, "div"))
        return exact(p, out, CETTA_EXACT_INTEGER_V1_FQUOT, a, b);
    if (!strcmp(op, "rem"))
        return exact(p, out, CETTA_EXACT_INTEGER_V1_TREM, a, b);
    return exact(p, out, CETTA_EXACT_INTEGER_V1_FREM, a, b);
}

/* ISO 9.1.6.1 rounds half-way cases toward positive infinity.
 * Adding 0.5 before floor would lose the low bit near 2^52. */
static double round_integer(double x) {
    double below = floor(x);
    return x - below >= 0.5 ? below + 1.0 : below;
}
static bool unary_value(Pl *p, Name op, Number x, Number *out) {
    double a = numeric(x);
    errno = 0;
    if (!strcmp(op, "+")) {
        *out = x;
        return true;
    }
    if (!strcmp(op, "-") || !strcmp(op, "abs")) {
        if (!integral(x))
            return floating(out, op[0] == '-' ? -a : fabs(a));
        if (x.as.integer == INT64_MIN)
            return overflow(p);
        return whole(out, op[0] == '-' ? -x.as.integer : llabs(x.as.integer));
    }
    if (!strcmp(op, "sign"))
        return integral(x) ? whole(out, (a > 0) - (a < 0)) : floating(out, (a > 0) - (a < 0));
    if (!strcmp(op, "\\")) {
        if (!integral(x))
            return pl_type(p, "integer", as_cell(p, x));
        return whole(out, ~x.as.integer);
    }
    if (!strcmp(op, "float"))
        return floating(out, a);
    if (!strcmp(op, "sin"))
        return checked_float(p, out, sin(a));
    if (!strcmp(op, "cos"))
        return checked_float(p, out, cos(a));
    if (!strcmp(op, "tan"))
        return checked_float(p, out, tan(a));
    if (!strcmp(op, "atan"))
        return checked_float(p, out, atan(a));
    if (!strcmp(op, "asin"))
        return checked_float(p, out, asin(a));
    if (!strcmp(op, "acos"))
        return checked_float(p, out, acos(a));
    if (!strcmp(op, "exp"))
        return checked_float(p, out, exp(a));
    if (!strcmp(op, "log"))
        return a <= 0 ? eval_error(p, "undefined") : checked_float(p, out, log(a));
    if (!strcmp(op, "sqrt"))
        return a < 0 ? eval_error(p, "undefined") : checked_float(p, out, sqrt(a));
    if (integral(x))
        return pl_type(p, "float", as_cell(p, x));
    if (!strcmp(op, "float_integer_part"))
        return floating(out, trunc(a));
    if (!strcmp(op, "float_fractional_part"))
        return floating(out, a - trunc(a));
    double r = !strcmp(op, "ceiling") ? ceil(a)
               : !strcmp(op, "floor") ? floor(a)
               : !strcmp(op, "round") ? round_integer(a)
                                      : trunc(a);
    if (r >= 0x1p63 || r < -0x1p63)
        return overflow(p);
    return whole(out, (int64_t)r);
}
static bool sum_product(Pl *p, char op, Number x, Number y, Number *out) {
    if (integral(x) && integral(y)) {
        CettaExactIntegerV1Operation code = op == '+'   ? CETTA_EXACT_INTEGER_V1_ADD
                                            : op == '-' ? CETTA_EXACT_INTEGER_V1_SUB
                                                        : CETTA_EXACT_INTEGER_V1_MUL;
        return exact(p, out, code, x.as.integer, y.as.integer);
    }
    double a = numeric(x), b = numeric(y);
    errno = 0;
    return checked_float(p, out, op == '+' ? a + b : op == '-' ? a - b : a * b);
}
static bool binary_value(Pl *p, Name op, Number x, Number y, Number *out) {
    double a = numeric(x), b = numeric(y);
    errno = 0;
    if (!strcmp(op, "/"))
        return b == 0 ? eval_error(p, "zero_divisor") : checked_float(p, out, a / b);
    if (!strcmp(op, "^") && integral(x) && integral(y))
        return int_power(p, out, x.as.integer, y.as.integer);
    if (!strcmp(op, "**") || !strcmp(op, "^")) {
        if (a == 0 && b < 0)
            return eval_error(p, "undefined");
        /* Rounding an odd integer exponent to a double can change the
         * sign of the answer. Preserve its parity even beyond 2^53. */
        if (integral(y) && (y.as.integer > INT64_C(9007199254740992) ||
                            y.as.integer < -INT64_C(9007199254740992))) {
            long double magnitude = powl(fabsl((long double)a), (long double)y.as.integer);
            double result = (double)magnitude;
            if (magnitude != 0 && result == 0)
                return eval_error(p, "underflow");
            if (signbit(a) && y.as.integer % 2)
                result = -result;
            return checked_float(p, out, result);
        }
        return checked_float(p, out, pow(a, b));
    }
    if (!strcmp(op, "atan2"))
        return !a && !b ? eval_error(p, "undefined") : checked_float(p, out, atan2(a, b));
    bool maximum = !strcmp(op, "max");
    if (maximum || !strcmp(op, "min")) {
        int order = numeric_order(x, y);
        *out = (maximum ? order >= 0 : order <= 0) ? x : y;
        return true;
    }
    return int_op(p, op, x, y, out);
}

/* A template slot refers to its activation exactly once. An expression
 * supplied through that slot is live and has its own variable identities. */
typedef struct {
    enum { LIVE, TEMPLATE_SLOT, SHARED } kind;
    union {
        Term *cell;
        Atom *atom;
    };
} Expression;
typedef struct {
    Pl *p;
    Term **slots;
    PlFrame *frame;
    PlMap values;
    ArenaMark mark;
    bool scratch;
} Evaluation;

static Expression child(Expression parent, unsigned n) {
    if (parent.kind == SHARED)
        parent.atom = parent.atom->expr.elems[1 + n];
    else
        parent.cell = raw_arg(parent.cell, n);
    return parent;
}

static void scratch(Evaluation *state) {
    if (!state->scratch) {
        state->mark = arena_mark(&state->p->scratch);
        state->scratch = true;
    }
}

static bool eval(Evaluation *, Expression, unsigned, Number *);
static bool compute(Evaluation *state, Expression t, Name op, unsigned arity, unsigned depth,
                    Number *out) {
    Pl *p = state->p;
    if (!arity && !strcmp(op, "pi"))
        return floating(out, acos(-1.0));
    bool simple = arity == 2 && (*op == '+' || *op == '-' || *op == '*') && !op[1];
    if (!simple) {
        static const char *const unary_ops[] = {"+",
                                                "-",
                                                "abs",
                                                "sign",
                                                "\\",
                                                "float",
                                                "float_integer_part",
                                                "float_fractional_part",
                                                "ceiling",
                                                "round",
                                                "floor",
                                                "truncate",
                                                "sin",
                                                "cos",
                                                "exp",
                                                "log",
                                                "atan",
                                                "asin",
                                                "acos",
                                                "sqrt",
                                                "tan",
                                                NULL};
        static const char *const binary_ops[] = {"/",   "//",  "rem", "mod",   "div", "**",
                                                 "^",   "max", "min", "atan2", "<<",  ">>",
                                                 "/\\", "\\/", "xor", NULL};
        const char *const *known = arity == 1 ? unary_ops : arity == 2 ? binary_ops : NULL;
        while (known && *known && strcmp(op, *known))
            ++known;
        if (!known || !*known)
            return pl_type(p, "evaluable", pl_indicator(p, op, arity));
    }
    Number x, y;
    if (!eval(state, child(t, 0), depth + 1, &x))
        return false;
    if (arity == 1)
        return unary_value(p, op, x, out);
    if (!eval(state, child(t, 1), depth + 1, &y))
        return false;
    return simple ? sum_product(p, *op, x, y, out) : binary_value(p, op, x, y, out);
}
static bool eval(Evaluation *state, Expression t, unsigned depth, Number *out) {
    Pl *p = state->p;
    if (depth > 1024)
        return pl_error(p, "resource_error", "evaluation_depth", NULL);
    if (t.kind == TEMPLATE_SLOT && pl_tag(t.cell) == VARIABLE) {
        uint64_t slot = pl_variable_id(t.cell);
        if (state->frame) {
            t.kind = SHARED;
            t.atom = state->frame->slots[slot];
            if (!t.atom)
                return pl_instantiation(p);
        } else {
            t.kind = LIVE;
            t.cell = state->slots[slot];
        }
    }
    Name name;
    unsigned arity;
    const void *key;
    if (t.kind == SHARED) {
        Atom *a = t.atom;
        for (;;) {
            if (a->kind == ATOM_VAR)
                a = (Atom *)pl_scan_resolve(p, a);
            key = a;
            if (!atom_is_rational_value(a))
                break;
            /* A reopened graph node may have a new carrier address.
             * Its actual parameters are part of the memoization key. */
            scratch(state);
            key = term_graph_assumption_key(&p->run.scan->numbers, a, 0);
            if (!key)
                pl_exhausted();
            a = term_graph_open_compound(&p->scratch, a, p->lists);
            if (!a)
                pl_exhausted();
            if (a->kind != ATOM_VAR)
                break;
        }
        if (a->kind == ATOM_VAR)
            return pl_instantiation(p);
        if (a->kind == ATOM_GROUNDED) {
            if (grounded_plain_scalar_from_atom(a, out) && out->kind != CETTA_PLAIN_SCALAR_BOOL)
                return true;
            return pl_type(p, "evaluable", pl_observe_term(p, p->run.scan->projection, a));
        }
        t.atom = a;
        bool symbol = a->kind == ATOM_SYMBOL;
        SymbolId id = symbol ? a->sym_id : a->expr.elems[0]->sym_id;
        name = pl_symbol_spelling(p, id);
        arity = symbol ? 0 : a->expr.len - 1;
    } else {
        Term *a = deref(t.cell);
        switch (pl_tag(a)) {
        case VARIABLE: return pl_instantiation(p);
        case INTEGER: return whole(out, pl_i64(a));
        case REAL: return floating(out, pl_f64(a));
        case PL_TEXT_STRING: return pl_type(p, "evaluable", a);
        case FUNCTOR: break;
        case FORWARDED: abort();
        }
        t.cell = a;
        key = a;
        name = pl_name(a);
        arity = pl_arity(a);
    }
    if (depth < 4)
        return compute(state, t, name, arity, depth, out);
    Number *value = pl_lookup(&state->values, key);
    if (value) {
        *out = *value;
        return true;
    }
    if (!compute(state, t, name, arity, depth, out))
        return false;
    scratch(state);
    value = pl_raw(&p->scratch, sizeof(*value));
    *value = *out;
    pl_remember(p, &state->values, key, value);
    return true;
}

/* A null slot is a local whose first assignment precedes every
 * possible choice in this clause. A read before that assignment is
 * an instantiation error. All other targets require unification. */
static bool result(Pl *p, Term **slots, PlFrame *frame, Expression lhs, Number value) {
    Atom **dest = NULL;
    if (lhs.kind == TEMPLATE_SLOT) {
        Term *t = lhs.cell;
        if (pl_tag(t) != VARIABLE) {
            if (pl_tag(t) == INTEGER)
                return integral(value) && value.as.integer == pl_i64(t);
            return pl_tag(t) == REAL && !integral(value) && value.as.floating == pl_f64(t);
        }
        uint64_t slot = pl_variable_id(t);
        if (!frame)
            return unify(p, slots[slot], as_cell(p, value));
        dest = &frame->slots[slot];
    } else if (lhs.kind == LIVE)
        return unify(p, lhs.cell, as_cell(p, value));
    Atom *a = grounded_plain_scalar_materialize(&p->run.scan->terms, &value);
    if (!a)
        pl_exhausted();
    if (dest && !*dest) {
        *dest = a;
        return true;
    }
    return meet(p->run.scan, dest ? *dest : lhs.atom, a, CETTA_CYCLE_CLOSE);
}

static bool relation(Name name, Number x, Number y) {
    int order = numeric_order(x, y);
    switch (*name) {
    case '<': return order < 0;
    case '>': return name[1] ? order >= 0 : order > 0;
    case '=': return name[1] == ':' ? order == 0 : name[1] == '<' ? order <= 0 : order != 0;
    default: abort();
    }
}
/* Observe only scalar operands here. Expressions carried by a slot
 * need the general evaluator and its graph identity map. */
static bool number_operand(Term *t, Term **slots, PlFrame *frame, Number *out) {
    if (pl_tag(t) == VARIABLE) {
        if (frame) {
            Atom *value = frame->slots[pl_variable_id(t)];
            return grounded_plain_scalar_from_atom(value, out) &&
                   out->kind != CETTA_PLAIN_SCALAR_BOOL;
        }
        t = deref(slots ? slots[pl_variable_id(t)] : t);
    }
    if (pl_tag(t) == INTEGER)
        return whole(out, pl_i64(t));
    if (pl_tag(t) == REAL)
        return floating(out, pl_f64(t));
    return false;
}
static bool calculate(Evaluation *state, Name name, Expression left, Expression right) {
    Pl *p = state->p;
    bool is = *name == 'i';
    Number a, b;
    bool ok = (is || eval(state, left, 0, &a)) && eval(state, right, 0, &b);
    if (state->scratch) {
        if (p->run.scan)
            term_graph_assumptions_free(&p->run.scan->numbers);
        arena_reset(&p->scratch, state->mark);
    }
    if (!ok)
        return false;
    if (is)
        return result(p, state->slots, state->frame, left, b);
    return relation(name, a, b);
}

static inline bool execute_math(Pl *p, Term *t, Term **slots, PlFrame *frame) {
    Name op = pl_name(t);
    p->context = op;
    p->context_arity = 2;
    Term *left = raw_arg(t, 0), *right = raw_arg(t, 1);
    Number a, b, z;
    Expression root = {.kind = (slots || frame) ? TEMPLATE_SLOT : LIVE, .cell = t};
    if (*op != 'i') {
        if (number_operand(left, slots, frame, &a) && number_operand(right, slots, frame, &b))
            return relation(op, a, b);
    } else if (pl_arity(right) == 2) {
        Name name = pl_name(right);
        if ((*name == '+' || *name == '-' || *name == '*') && !name[1] &&
            number_operand(raw_arg(right, 0), slots, frame, &a) &&
            number_operand(raw_arg(right, 1), slots, frame, &b)) {
            if (!sum_product(p, *name, a, b, &z))
                return false;
            return result(p, slots, frame, child(root, 0), z);
        }
    }
    Evaluation state = {.p = p, .frame = frame, .slots = slots};
    return calculate(&state, op, child(root, 0), child(root, 1));
}
bool pl_arithmetic(Pl *p, Term *t, Term **slots) {
    return execute_math(p, t, slots, NULL);
}
bool pl_frame_arithmetic(Pl *p, Term *t, PlFrame *frame) {
    return execute_math(p, t, NULL, frame);
}
bool pl_atom_arithmetic(Pl *p, Name name, Atom *const *args) {
    Evaluation state = {.p = p};
    return calculate(&state, name, (Expression){.kind = SHARED, .atom = args[0]},
                     (Expression){.kind = SHARED, .atom = args[1]});
}
