#include "relay_type.h"
#include "tmetta_internal.h"
#include "eval.h"
#include "native/mam/cetta_mam_read_memo.h"
#include <limits.h>
#include <stdlib.h>

/* Bidirectional typing over the same ABTs the Transform machine activates.
 * Types are checked before conversion. There is no call to the evaluator
 * or to a user equation during definitional reduction. */

typedef struct Local {
    Atom *domain; /* in the context before this binder */
    const struct Local *outer;
} Local;

typedef struct Defined {
    Atom *name, *annotated;
    bool opaque;
    struct Defined *older;
} Defined;

typedef enum { READ_NORMAL, READ_ELABORATE, READ_INFER, READ_CHECK, READ_COUNT } ReadOp;

typedef struct {
    const AbtSignature *signature;
    struct Family *families;
    Defined *constants;
    bool expand;
    Arena *arena;
    Arena *retained;
    CettaEvalEpisode *episode;
    CettaEvalCStackBoundary stack;
    RelayJudgment result;
    CettaMamReadClock locals;
    CettaMamReadMemo *memo;
} Typing;

static bool is(Atom *x, const char *name) {
    return x && x->kind == ATOM_SYMBOL && atom_is_symbol(x, name);
}

static bool form(Atom *x, const char *name, CettaExprLen arity) {
    return x && x->kind == ATOM_EXPR && x->expr.len == arity + 1 &&
        is(x->expr.elems[0], name);
}

static Atom *arg(Atom *x, unsigned i) { return x->expr.elems[i]; }

static Atom *sym(Typing *c, const char *name) { return atom_symbol(c->arena, name); }

static Atom *one(Typing *c, const char *name, Atom *a) {
    return a ? atom_expr2(c->arena, sym(c, name), a) : NULL;
}

static Atom *two(Typing *c, const char *name, Atom *a, Atom *b) {
    return a && b ? atom_expr3(c->arena, sym(c, name), a, b) : NULL;
}

static Atom *three(Typing *c, const char *name, Atom *a, Atom *b, Atom *d) {
    Atom *xs[] = {sym(c, name), a, b, d};
    return xs[0] && a && b && d ? atom_expr(c->arena, xs, 4) : NULL;
}

static Atom *stop(Typing *c, CettaNikOutcomeV1 status, const char *reason) {
    if (!c->result.reason) {
        c->result.outcome = status;
        c->result.reason = reason;
    }
    return NULL;
}

static Atom *outside(Typing *c, const char *reason) {
    return stop(c, CETTA_NIK_OUTCOME_OUTSIDE_FRAGMENT, reason);
}

static Atom *reject(Typing *c, const char *reason) {
    return stop(c, CETTA_NIK_OUTCOME_REFUTED, reason);
}

static bool spend(Typing *c) {
    if (c->result.reason) return false;
    uintptr_t here = (uintptr_t)__builtin_frame_address(0);
    uint64_t used = here > c->stack.anchor ? here - c->stack.anchor : c->stack.anchor - here;
    if (used >= c->stack.budget_bytes)
        cetta_eval_completion_record(&c->episode->completion, CETTA_EVAL_INCOMPLETE_STACK);
    if (eval_native_interrupted())
        cetta_eval_completion_record(&c->episode->completion, CETTA_EVAL_INCOMPLETE_CANCELLED);
    if (c->episode->completion != CETTA_EVAL_COMPLETE || !cetta_eval_episode_step(c->episode, 1)) {
        stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "bounded");
        return false;
    }
    if (c->result.steps < UINT64_MAX) ++c->result.steps;
    return true;
}

/* When only a prefix is affordable, running that prefix preserves
 * both its interruption point and the exact remaining allowance. */
static bool replay(Typing *c, uint64_t debit) {
    if (c->result.reason || c->episode->completion != CETTA_EVAL_COMPLETE ||
        (c->episode->budget_limited && debit > c->episode->budget_remaining) ||
        eval_native_interrupted() || !cetta_eval_episode_step(c->episode, debit))
        return false;
    c->result.steps = c->result.steps > UINT64_MAX - debit ?
        UINT64_MAX : c->result.steps + debit;
    return true;
}

/* A Local lives on a recursive call's stack. Its address can denote two
 * different binders successively. Every observation of it, including a
 * test for the empty context, goes through this function. */
static const Local *read_context(Typing *c, const Local *ctx) {
    cetta_mam_observe(&c->locals);
    return ctx;
}

static int64_t natural(Atom *x) {
    return x && x->kind == ATOM_GROUNDED && x->ground.gkind == GV_INT &&
        x->ground.ival >= 0 ? x->ground.ival : -1;
}

static Atom *sort(Typing *c, int64_t i) {
    return one(c, "Sort", atom_int(c->arena, i));
}

static Atom *weaken(Typing *c, Atom *term, int64_t count) {
    return term ? abt_shift(c->signature, c->arena, count, 0, term) : NULL;
}

static Atom *open_body(Typing *c, Atom *body, Atom *value) {
    return body && value ? abt_subst(c->signature, c->arena, 0, value, body) : NULL;
}

static Atom *infer(Typing *, const Local *, Atom *);
static Atom *elaborate(Typing *, Atom *);

static Defined *definition(Typing *c, Atom *name) {
    for (Defined *it = c->constants; it; it = it->older)
        if (atom_eq(it->name, name)) return it;
    return NULL;
}
static bool check(Typing *, const Local *, Atom *, Atom *);
static Atom *normal(Typing *, Atom *);
static Atom *iota(Typing *, Atom *, Atom *, bool);

static bool variable(Atom *x) { return form(x, "idx", 1); }

/* Canonical application and its unambiguous computed-head spelling. */
static bool application(Atom *x, Atom **f, Atom **v) {
    if (form(x, "App", 2)) {
        *f = arg(x, 1);
        *v = arg(x, 2);
        return true;
    }
    if (x->kind == ATOM_EXPR && x->expr.len == 2 && arg(x, 0)->kind == ATOM_EXPR) {
        *f = arg(x, 0);
        *v = arg(x, 1);
        return true;
    }
    return false;
}

typedef struct {
    Typing *typing;
    Atom *term;
} Operand;

static Atom *demand(void *raw) {
    Operand *operand = raw;
    return normal(operand->typing, operand->term);
}

/* Head reduction decides which arguments the checked eliminator actually
 * demands. Never enter an unselected method or an unused argument. The
 * checker has nevertheless verified their formation and types. */
static Atom *weak_head(Typing *c, Atom *x) {
    while (x && spend(c)) {
        if (x->kind != ATOM_EXPR || !x->expr.len) return x;
        Atom *f, *v;
        if (form(x, "Ref", 1)) {
            Defined *d = definition(c, arg(x, 1));
            if (!d) return outside(c, "unknown-definition");
            if (d->opaque) return x;
            x = arg(d->annotated, 2);
        } else if (form(x, "Ann", 2)) {
            x = arg(x, 2);
        } else if (application(x, &f, &v)) {
            /* Normalize under the operator's binders once, before
             * substituting into all occurrences of its argument. */
            Atom *op = normal(c, f);
            if (!op) return NULL;
            if (!form(op, "Lam", 1) && !form(op, "Lam", 2))
                return form(x, "App", 2) && f == op ? x : two(c, "App", op, v);
            x = abt_subst_demand(c->signature, c->arena, 0, demand, &(Operand){c,v},
                                 arg(op, (unsigned)op->expr.len - 1));
        } else if (form(x, "Fst", 1) || form(x, "Snd", 1)) {
            Atom *pair = weak_head(c, arg(x, 1));
            if (!pair) return NULL;
            if (!form(pair, "Pair", 2)) return x;
            x = arg(pair, form(x, "Fst", 1) ? 1 : 2);
        } else if (form(x, "J", 6)) {
            Atom *path = weak_head(c, arg(x, 6));
            if (!path) return NULL;
            if (!form(path, "Refl", 1)) return x;
            x = arg(x, 4);
        } else if (form(x, "IndG", 6)) {
            Atom *scrutinee = weak_head(c, arg(x, 6));
            if (!scrutinee) return NULL;
            Atom *step = iota(c, x, scrutinee, false);
            if (step == x) return x;
            x = step;
        } else if (form(x, "Unquote", 1)) {
            Atom *code = weak_head(c, arg(x, 1));
            if (!code) return NULL;
            if (form(code, "CodeApp", 2)) {
                x = two(c, "App", one(c, "Unquote", arg(code, 1)),
                                   one(c, "Unquote", arg(code, 2)));
                continue;
            }
            if (!form(code, "quote", 1)) return x;
            x = elaborate(c, arg(code, 1));
        } else if (form(x, "CodeApp", 2)) {
            Atom *op = weak_head(c, arg(x, 1));
            if (!op) return NULL;
            if (!form(op, "quote", 1)) return x;
            Atom *input = weak_head(c, arg(x, 2));
            if (!input) return NULL;
            if (!form(input, "quote", 1)) return x;
            /* Build syntax. This application belongs to the next stage. */
            return one(c, "quote", two(c, "App", arg(op, 1), arg(input, 1)));
        } else return x;
    }
    return NULL;
}

static Atom *normal_body(Typing *c, Atom *input) {
    Atom *x = weak_head(c, input);
    if (!x || x->kind != ATOM_EXPR || !x->expr.len || variable(x) || form(x, "quote", 1))
        return x;
    if (x->expr.len > SIZE_MAX / sizeof(Atom *)) return NULL;
    Atom **fields = NULL;
    for (CettaExprIndex i = 1; i < x->expr.len; ++i) {
        Atom *y = normal(c, x->expr.elems[i]);
        if (!y) return NULL;
        if (y != x->expr.elems[i] && !fields) {
            fields = arena_alloc(c->arena, x->expr.len * sizeof *fields);
            if (!fields) return NULL;
            for (CettaExprIndex j = 0; j < i; ++j) fields[j] = x->expr.elems[j];
        }
        if (fields) fields[i] = y;
    }
    return fields ? atom_expr(c->arena, fields, x->expr.len) : x;
}

static bool same(Typing *, const Local *, Atom *, Atom *);
static bool equal_at(Typing *, const Local *, Atom *, Atom *, Atom *);

static int64_t level(Typing *c, const Local *ctx, Atom *a) {
    Atom *type = infer(c, ctx, a);
    if (!type) return -1;
    Atom *u = normal(c, type);
    if (!u) return -1;
    if (!form(u, "Sort", 1) || natural(arg(u, 1)) < 0) {
        reject(c, "expected-type");
        return -1;
    }
    return natural(arg(u, 1));
}

/* Motive domains are determined by the family, including its indices,
 * or by the endpoint and path of J. A normalized motive may have lost
 * its surrounding annotation. Check lambda introductions from this
 * telescope; a neutral motive must synthesize the same telescope. */
static bool motive_ok(Typing *c, const Local *ctx, unsigned n, Atom *indices,
                      Atom *last, Atom *motive, const char *index_error) {
    if (!last || !motive || !spend(c)) return false;
    Atom *types = NULL;
    for (;;) {
        if (n && !form(indices, "Pi", 2)) return false;
        Atom *domain = n ? arg(indices, 1) : last;
        Atom *written = NULL;
        if (motive && (form(motive, "Lam", 1) || form(motive, "Lam", 2))) {
            if (form(motive, "Lam", 2)) {
                written = arg(motive, 1);
                if (level(c, ctx, written) < 0) return false;
            }
            motive = arg(motive, (unsigned)motive->expr.len - 1);
        } else {
            if (!types) types = normal(c, infer(c, ctx, motive));
            if (!form(types, "Pi", 2)) {
                reject(c, n ? index_error : "motive");
                return false;
            }
            written = arg(types, 1);
            types = arg(types, 2);
            motive = NULL;
        }
        if (written && !same(c, ctx, written, domain)) {
            reject(c, n ? index_error : "motive");
            return false;
        }
        Local *bound = arena_alloc(c->arena, sizeof *bound);
        if (!bound) return false;
        *bound = (Local){domain, ctx};
        ctx = bound;
        if (!n) break;
        --n;
        indices = arg(indices, 2);
    }
    if (!types) types = normal(c, infer(c, ctx, motive));
    if (form(types, "Sort", 1)) return true;
    reject(c, "motive");
    return false;
}

#include "relay_family.inc"
#include "relay_conversion.inc"

/* J A x P d y p, with P indexed by endpoint AND path. Its codomain
 * is inspected under the two binders. No inference of p = refl, and no
 * deletion of the intensional motive. */
static Atom *identity_elimination(Typing *c, const Local *ctx, Atom *x) {
    Atom *a = arg(x, 1), *base = arg(x, 2), *motive = arg(x, 3);
    Atom *endpoint = arg(x, 5), *path = arg(x, 6);
    if (level(c, ctx, a) < 0 || !check(c, ctx, base, a)) return NULL;
    Atom *id = three(c, "Id", weaken(c, a, 1), weaken(c, base, 1), local_index(c, 0));
    if (!motive_ok(c, ctx, 1, two(c, "Pi", a, id), id, motive, "motive")) return NULL;
    Atom *reflexive = two(c, "App", two(c, "App", motive, base), one(c, "Refl", base));
    if (!check(c, ctx, arg(x, 4), reflexive) || !check(c, ctx, endpoint, a) ||
        !check(c, ctx, path, three(c, "Id", a, base, endpoint))) return NULL;
    return two(c, "App", two(c, "App", motive, endpoint), path);
}

/* Fill missing domains on a *written* lambda spine only from
 * independently synthesizable arguments. Check the body with those
 * domains in scope. Never beta-reduce a raw application to guess its
 * result type: the erased argument may itself be ill-typed. */
typedef struct { Atom *term; bool inferred; } Applied;

static Atom *infer_applied_head(Typing *c, const Local *ctx, const Local *outer,
                                Atom *head, Applied *args, size_t count, size_t depth) {
    if (depth == count || !lambda(head)) return infer(c, ctx, head);
    if (!spend(c)) return NULL;
    Atom *domain;
    if (form(head, "Lam", 1)) {
        domain = infer(c, outer, args[depth].term);
        if (!domain) return NULL;
        if (depth) domain = weaken(c, domain, (int64_t)depth);
        args[depth].inferred = true;
    } else domain = arg(head, 1);
    if (level(c, ctx, domain) < 0) return NULL;
    Local inner = {domain, ctx};
    return two(c, "Pi", domain, infer_applied_head(c, &inner, outer,
        arg(head, (unsigned)head->expr.len - 1), args, count, depth + 1));
}

static Atom *infer_application(Typing *c, const Local *ctx, Atom *term) {
    size_t count = 0;
    Atom *head = term, *fn, *v;
    while (application(head, &fn, &v)) {
        if (!spend(c) || count == SIZE_MAX / sizeof(Applied)) return NULL;
        ++count;
        head = fn;
    }
    Applied local[4];
    Applied *args = count <= 4 ? local : arena_alloc(c->arena, count * sizeof *args);
    if (!args) return NULL;
    for (size_t i = count; i; --i) {
        if (!application(term, &fn, &v)) return NULL;
        args[i - 1] = (Applied){v, false};
        term = fn;
    }
    Atom *result = infer_applied_head(c, ctx, ctx, head, args, count, 0);
    for (size_t i = 0; i < count; ++i) {
        Atom *pi = weak_head(c, result);
        if (!pi) return NULL;
        if (!form(pi, "Pi", 2)) return reject(c, "not-function");
        if (!args[i].inferred && !check(c, ctx, args[i].term, arg(pi, 1))) return NULL;
        result = open_body(c, arg(pi, 2), args[i].term);
    }
    return result;
}

static Atom *infer_body(Typing *c, const Local *ctx, Atom *x) {
    if (!x || !spend(c)) return NULL;
    if (x->kind == ATOM_VAR) return outside(c, "unknown");
    if (x->kind == ATOM_GROUNDED) {
        switch (x->ground.gkind) {
        case GV_INT: case GV_BIGINT: case GV_RATIONAL: case GV_FLOAT: return sym(c, "Number");
        case GV_BOOL: return sym(c, "Bool");
        case GV_STRING: return sym(c, "String");
        default: return outside(c, "opaque-value");
        }
    }
    if (is(x, "Number") || is(x, "String") || is(x, "Bool") || is(x, "Unit"))
        return sort(c, 0);
    if (x->kind == ATOM_EXPR && !x->expr.len) return sym(c, "Unit");
    if (variable(x)) {
        int64_t i = natural(arg(x, 1));
        if (i < 0 || i == INT64_MAX) return reject(c, "bad-index");
        const Local *it = read_context(c, ctx);
        for (int64_t n = 0; n < i && it; ++n) it = it->outer;
        return it ? weaken(c, it->domain, i + 1) : reject(c, "unbound-index");
    }
    if (form(x, "Sort", 1)) {
        int64_t n = natural(arg(x, 1));
        return n < 0 || n == INT64_MAX ? outside(c, "level") : sort(c, n + 1);
    }
    if (form(x, "Pi", 2) || form(x, "Sigma", 2)) {
        Local inner = {arg(x, 1), ctx};
        int64_t u = level(c, ctx, inner.domain);
        if (u < 0) return NULL;
        int64_t v = level(c, &inner, arg(x, 2));
        if (v < 0) return NULL;
        return sort(c, u > v ? u : v);
    }

    if (form(x, "Ref", 1)) {
        Defined *d = definition(c, arg(x, 1));
        return d ? arg(d->annotated, 1) : outside(c, "unknown-definition");
    }
    if (form(x, "Ann", 2)) {
        Atom *t = arg(x, 1);
        return level(c, ctx, t) >= 0 && check(c, ctx, arg(x, 2), t) ? t : NULL;
    }
    if (form(x, "Lam", 1)) return outside(c, "domain-required");
    if (form(x, "Lam", 2)) {
        Local inner = {arg(x, 1), ctx};
        if (level(c, ctx, inner.domain) < 0) return NULL;
        return two(c, "Pi", inner.domain, infer(c, &inner, arg(x, 2)));
    }
    Atom *f, *v;
    if (application(x, &f, &v)) return infer_application(c, ctx, x);
    if (form(x, "Pair", 2)) {
        Atom *a = infer(c, ctx, arg(x, 1));
        if (!a) return NULL;
        Atom *b = infer(c, ctx, arg(x, 2));
        /* In the empty context a checked type has no outer index
         * to lift. Both fields are checked even for Fst. */
        return two(c, "Sigma", a, read_context(c, ctx) ? weaken(c, b, 1) : b);
    }
    if (form(x, "Fst", 1) || form(x, "Snd", 1)) {
        Atom *sigma = weak_head(c, infer(c, ctx, arg(x, 1)));
        if (!sigma) return NULL;
        if (!form(sigma, "Sigma", 2)) return reject(c, "not-pair");
        if (form(x, "Fst", 1)) return arg(sigma, 1);
        return open_body(c, arg(sigma, 2), one(c, "Fst", arg(x, 1)));
    }
    if (form(x, "Id", 3)) {
        int64_t u = level(c, ctx, arg(x, 1));
        if (u < 0 || !check(c, ctx, arg(x, 2), arg(x, 1)) ||
            !check(c, ctx, arg(x, 3), arg(x, 1))) return NULL;
        return sort(c, u);
    }
    if (form(x, "Refl", 1)) {
        Atom *a = infer(c, ctx, arg(x, 1));
        return three(c, "Id", a, arg(x, 1), arg(x, 1));
    }
    if (form(x, "J", 6)) return identity_elimination(c, ctx, x);
    if (form(x, "IndG", 6)) return elimination_type(c, ctx, x);
    if (form(x, "quote", 1)) {
        /* Conversion respects substitution of *values*, not inspection
         * of their source. A quoted program may bind its own variables
         * but must not capture an ordinary proof variable. */
        Atom *body = arg(x, 1);
        if (!abt_scope_check(c->signature, 0, body)) return reject(c, "stage-capture");
        return one(c, "Code", infer(c, NULL, elaborate(c, body)));
    }
    if (form(x, "Unquote", 1) || form(x, "CodeApp", 2)) {
        Atom *code = normal(c, infer(c, ctx, arg(x, 1)));
        if (!code) return NULL;
        if (!form(code, "Code", 1)) return reject(c, "expected-code");
        Atom *payload = arg(code, 1);
        if (form(x, "Unquote", 1)) return payload;
        if (!form(payload, "Pi", 2)) return reject(c, "not-function-code");
        Atom *input = arg(x, 2);
        if (!check(c, ctx, input, one(c, "Code", arg(payload, 1)))) return NULL;
        return one(c, "Code", open_body(c, arg(payload, 2), one(c, "Unquote", input)));
    }
    if (form(x, "Code", 1)) {
        int64_t u = level(c, ctx, arg(x, 1));
        return u < 0 ? NULL : sort(c, u);
    }
    return declared_type(c, ctx, x);
}

/* Cumulative use is directional. Both sides must already be formed.
 * A consumer of a larger universe can accept a smaller result; the
 * reverse is not an equality, and an arbitrary family is invariant. */
static bool subsumes(Typing *c, const Local *ctx, Atom *actual, Atom *expected) {
    if (same(c, ctx, actual, expected)) return true;
    Atom *u = weak_head(c, actual), *v = weak_head(c, expected);
    if (!u || !v) return false;
    if (form(u, "Sort", 1) && form(v, "Sort", 1))
        return natural(arg(u, 1)) <= natural(arg(v, 1));
    if (form(u, "Pi", 2) && form(v, "Pi", 2)) {
        Local inner = {arg(u, 1), ctx};
        return same(c, ctx, inner.domain, arg(v, 1)) &&
            subsumes(c, &inner, arg(u, 2), arg(v, 2));
    }
    if (form(u, "Sigma", 2) && form(v, "Sigma", 2)) {
        Local inner = {arg(u, 1), ctx};
        return subsumes(c, ctx, inner.domain, arg(v, 1)) &&
            subsumes(c, &inner, arg(u, 2), arg(v, 2));
    }
    if (form(u, "Id", 3) && form(v, "Id", 3))
        return subsumes(c, ctx, arg(u, 1), arg(v, 1)) &&
            equal_at(c, ctx, arg(v, 1), arg(u, 2), arg(v, 2)) &&
            equal_at(c, ctx, arg(v, 1), arg(u, 3), arg(v, 3));
    return false;
}

/* Check against a type already formed in this context. */
static bool check_body(Typing *c, const Local *ctx, Atom *x, Atom *expected) {
    if (!x || !expected || !spend(c)) return false;
    Atom *t = normal(c, expected);
    if (!t) return false;
    if (form(t, "Pi", 2) && (form(x, "Lam", 1) || form(x, "Lam", 2))) {
        Local inner = {arg(t, 1), ctx};
        if (form(x, "Lam", 2)) {
            if (level(c, ctx, arg(x, 1)) < 0) return false;
            if (!same(c, ctx, arg(x, 1), inner.domain)) {
                reject(c, "domain");
                return false;
            }
        }
        return check(c, &inner, arg(x, (unsigned)x->expr.len - 1), arg(t, 2));
    }
    if (form(t, "Sigma", 2) && form(x, "Pair", 2))
        return check(c, ctx, arg(x, 1), arg(t, 1)) &&
            check(c, ctx, arg(x, 2), open_body(c, arg(t, 2), arg(x, 1)));
    if (form(t, "Id", 3) && form(x, "Refl", 1)) {
        Atom *z = arg(x, 1);
        if (!check(c, ctx, z, arg(t, 1))) return false;
        if (equal_at(c, ctx, arg(t, 1), z, arg(t, 2)) &&
            equal_at(c, ctx, arg(t, 1), z, arg(t, 3))) return true;
        reject(c, "endpoints");
        return false;
    }
    Atom *actual = infer(c, ctx, x);
    if (!actual) return false;
    if (subsumes(c, ctx, actual, t)) return true;
    reject(c, "type-mismatch");
    return false;
}

/* A reference has a small head in the current, already checked
 * signature. Bare names are never equations. Keep the written syntax
 * of code; check it in the same signature when entering the modality. */
static Atom *elaborate_body(Typing *c, Atom *term) {
    if (!term || term->kind != ATOM_EXPR || !term->expr.len || form(term, "quote", 1))
        return term;
    if (!spend(c)) return NULL;
    /* A runtime closure binds its captured values outside the
     * parameter. Open those binders in lexical order, exactly as
     * application does. This gives no typing privilege to Closure:
     * the resulting term still has to check at the requested type. */
    if (form(term, "Closure", 2) || form(term, "Closure", 3)) {
        Atom *env = arg(term, 1), *body = arg(term, 2);
        if (env->kind != ATOM_EXPR || !env->expr.len || !is(arg(env, 0), "Env") ||
            env->expr.len >= UINT32_MAX) return reject(c, "malformed-closure");
        for (CettaExprIndex i = 1; i < env->expr.len; ++i) {
            if (!form(body, "Lam", 1)) return reject(c, "malformed-closure");
            if (!spend(c)) return NULL;
            body = open_body(c, arg(body, 1), env->expr.elems[i]);
            if (!body) return NULL;
        }
        if (!form(body, "Lam", 1) && !form(body, "Lam", 2))
            return reject(c, "malformed-closure");
        return elaborate(c, body);
    }
    if (term->expr.len >= 2 && is(arg(term, 0), "Ref")) {
        Atom *name = arg(term, 1);
        Defined *it = definition(c, name);
        if (!it) return outside(c, "unknown-definition");
        Atom *result = c->expand && !it->opaque ? it->annotated :
                       term->expr.len == 2 ? term : one(c, "Ref", name);
        for (CettaExprIndex i = 2; result && i < term->expr.len; ++i)
            result = two(c, "App", result, elaborate(c, term->expr.elems[i]));
        return result;
    }
    Atom **fields = NULL;
    for (CettaExprIndex i = 0; i < term->expr.len; ++i) {
        Atom *child = term->expr.elems[i];
        Atom *expanded = elaborate(c, child);
        if (!expanded) return NULL;
        if (expanded != child && !fields) {
            if (term->expr.len > SIZE_MAX / sizeof *fields) return NULL;
            fields = arena_alloc(c->arena, term->expr.len * sizeof *fields);
            if (!fields) return NULL;
            memcpy(fields, term->expr.elems, i * sizeof *fields);
        }
        if (fields) fields[i] = expanded;
    }
    return fields ? atom_expr(c->arena, fields, term->expr.len) : term;
}

/* Each table belongs to exactly one operation in one established
 * theory. A successful check is recorded by its input. A failure still
 * runs the diagnostic path at the occurrence where it is observed. */
static inline Atom *read_term(Typing *c, ReadOp op, const Local *ctx,
                             Atom *input, Atom *parameter) {
    CettaMamRead *slot = NULL;
    if (c->memo && atom_is_exact_data(input) && input->kind == ATOM_EXPR &&
        (!parameter || atom_is_exact_data(parameter))) {
        slot = cetta_mam_read_slot(&c->memo[op], input, parameter);
        if (cetta_mam_read_matches(slot, input, parameter) && replay(c, slot->debit))
            return slot->result;
    }
    CettaMamReadClock initial = c->locals;
    uint64_t steps = c->result.steps;
    Atom *result;
    switch (op) {
    case READ_NORMAL: result = normal_body(c, input); break;
    case READ_ELABORATE: result = elaborate_body(c, input); break;
    case READ_INFER: result = infer_body(c, ctx, input); break;
    case READ_CHECK: result = check_body(c, ctx, input, parameter) ? input : NULL; break;
    default: return NULL;
    }
    if (slot && !c->result.reason && c->episode->completion == CETTA_EVAL_COMPLETE) {
        uint64_t cost = c->result.steps == UINT64_MAX ? UINT64_MAX : c->result.steps - steps;
        cetta_mam_read_save(slot, initial, c->locals, input, parameter, result, cost);
    }
    return result;
}

static Atom *normal(Typing *c, Atom *input) {
    return read_term(c, READ_NORMAL, NULL, input, NULL);
}

static Atom *elaborate(Typing *c, Atom *term) {
    return read_term(c, READ_ELABORATE, NULL, term, NULL);
}

static Atom *infer(Typing *c, const Local *ctx, Atom *term) {
    return read_term(c, READ_INFER, ctx, term, NULL);
}

static bool check(Typing *c, const Local *ctx, Atom *term, Atom *expected) {
    return read_term(c, READ_CHECK, ctx, term, expected) != NULL;
}

static bool admit_math(Typing *c, const RelayDeclaration *d) {
    Arena *work = c->arena;
    c->arena = c->retained;
    Atom *spec = elaborate(c, d->spec);
    c->arena = work;
    if (!spec) return false;
    bool opaque = spec->kind == ATOM_EXPR && spec->expr.len && is(arg(spec, 0), "Opaque");
    if (!opaque && (spec->kind != ATOM_EXPR || !spec->expr.len || !is(arg(spec, 0), "Definition"))) {
        RelayDeclaration expanded = {.name = d->name, .spec = spec};
        return admit(c, &expanded);
    }
    if (!available(c, d->name) || spec->expr.len != 3) {
        reject(c, "definition");
        return false;
    }
    if (atom_has_vars(spec)) {
        outside(c, "open-definition");
        return false;
    }
    Atom *type = arg(spec, 1), *body = arg(spec, 2);
    if (level(c, NULL, type) < 0 || !check(c, NULL, body, type)) return false;
    Defined *link = arena_alloc(c->retained, sizeof *link);
    Atom *ann = atom_symbol(c->retained, "Ann");
    Atom *checked = ann ? atom_expr3(c->retained, ann, type, body) : NULL;
    if (!link || !checked) return false;
    *link = (Defined){d->name, checked, opaque, c->constants};
    c->constants = link;
    return true;
}

/* What the declarations of one text were admitted as, after those of the
 * texts BEFORE it. Families, constants and steps include theirs. */
struct RelayAdmission {
    struct RelayAdmission *before;
    Arena retained;
    Family *families;
    Defined *constants;
    uint64_t steps;
    _Atomic size_t refs;
};

static struct RelayAdmission *relay_admission_retain(struct RelayAdmission *a) {
    if (a) atomic_fetch_add_explicit(&a->refs, 1, memory_order_relaxed);
    return a;
}

void relay_admission_release(struct RelayAdmission *a) {
    while (a && atomic_fetch_sub_explicit(&a->refs, 1, memory_order_acq_rel) == 1) {
        struct RelayAdmission *before = a->before;
        arena_free(&a->retained);
        free(a);
        a = before;
    }
}

/* Take up an admission where this one stands, at its original cost. If the
 * budget cannot cover it, do the original work instead, so the exact
 * interrupted prefix has the same cost and status. */
static bool resume(Typing *c, const struct RelayAdmission *saved) {
    if (!saved || saved->steps < c->result.steps ||
        !replay(c, saved->steps - c->result.steps)) return false;
    c->families = saved->families;
    c->constants = saved->constants;
    return true;
}

/* No answer or live capability is memoized. Only the elaborated
 * telescopes, field plans and annotated definitions survive. */
static struct RelayAdmission *admit_text(Typing *c, const TmText *text,
                                         struct RelayAdmission *before) {
    if (c->result.reason) return NULL;
    struct RelayAdmission *fresh = calloc(1, sizeof *fresh);
    if (fresh && !arena_try_init_detached(&fresh->retained)) {
        free(fresh);
        fresh = NULL;
    }
    if (fresh) {
        arena_set_block_growth(&fresh->retained, 1024);
        atomic_init(&fresh->refs, 1);
        fresh->before = relay_admission_retain(before);
        c->retained = &fresh->retained;
        for (const RelayDeclaration *d = text->math_declarations; d; d = d->next) {
            ArenaMark boundary = arena_mark(c->arena);
            bool ok = admit_math(c, d) && !c->result.reason && !tm_capacity_failed();
            arena_reset(c->arena, boundary);
            if (ok) continue;
            c->result.declaration = d->name;
            relay_admission_release(fresh);
            fresh = NULL;
            break;
        }
        c->retained = NULL;
    }
    if (fresh) {
        fresh->families = c->families;
        fresh->constants = c->constants;
        fresh->steps = c->result.steps;
    } else if (!c->result.reason) {
        cetta_eval_completion_record(&c->episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
        stop(c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
    }
    return fresh;
}

/* The declarations of a text are admitted once after those of the same
 * earlier texts. The program retains what its judgments may refer to. */
static bool establish(Typing *c, TmProgram *program) {
    if (resume(c, program->admission)) return true;
    struct RelayAdmission *last = NULL;
    for (uint32_t i = 0; i < program->text_count; ++i) {
        TmText *text = program->texts[i];
        if (!text->math_declarations) continue;
        if (!text->admission || text->admission->before != last || !resume(c, text->admission)) {
            struct RelayAdmission *fresh = admit_text(c, text, last);
            if (!fresh) return false;
            relay_admission_release(text->admission);
            text->admission = fresh;
        }
        last = text->admission;
    }
    if (!last) return true;
    if (!program->admission) program->admission = relay_admission_retain(last);
    c->families = program->admission->families;
    c->constants = program->admission->constants;
    return true;
}

/* A pure function crossing into the equation evaluator keeps its
 * domain and result family. Ann is ordinary, inspectable syntax, never
 * an authorization token. Applying it checks it again. Keep the same
 * contract when the function travels inside a dependent pair. */
static Atom *export_value(Typing *c, Atom *type, Atom *value) {
    if (!type || !value || !spend(c)) return NULL;
    if (form(type, "Pi", 2))
        return form(value, "Ann", 2) && atom_eq(type, arg(value, 1)) ?
            value : two(c, "Ann", type, value);
    if (form(type, "Sigma", 2) && form(value, "Pair", 2)) {
        Atom *left = export_value(c, arg(type, 1), arg(value, 1));
        if (!left) return NULL;
        Atom *right_type = normal(c, open_body(c, arg(type, 2), arg(value, 1)));
        Atom *right = export_value(c, right_type, arg(value, 2));
        if (left != arg(value, 1) || right != arg(value, 2))
            return two(c, "Pair", left, right);
    }
    return value;
}

RelayJudgment relay_judge(TmProgram *program, Arena *arena,
                          CettaEvalEpisode *episode, Atom *term, Atom *expected,
                          Atom *other, RelayRequest request) {
    bool normalize = request == RELAY_NORMALIZE || request == RELAY_EXECUTE;
    Typing c = {.signature = &program->binders, .arena = arena, .episode = episode};
    eval_c_stack_boundary_capture(&c.stack);
    if (!establish(&c, program)) return c.result;
    if (request == RELAY_INDUCTION) {
        Family *f = family(&c, term);
        if (!f) outside(&c, "unknown-family");
        else if ((c.result.residual = describe_family(&c, f))) c.result.type = f->type;
        else if (!c.result.reason) {
            cetta_eval_completion_record(&episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
            stop(&c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
        }
        return c.result;
    }
    /* Admission can reset arenas and extend the signature. Only the
     * following judgment borrows stable syntax and a fixed signature. */
    CettaMamReadMemo memos[READ_COUNT] = {0};
    c.memo = memos;
    c.expand = request == RELAY_ELABORATE;
    term = elaborate(&c, term);
    if (!term || (expected && !(expected = elaborate(&c, expected))) ||
        (other && !(other = elaborate(&c, other)))) {
        if (!c.result.reason) {
            cetta_eval_completion_record(&episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
            stop(&c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
        }
        return c.result;
    }
    Atom *type = NULL;
    if (expected) {
        if (level(&c, NULL, expected) >= 0 && check(&c, NULL, term, expected)) type = expected;
    } else type = infer(&c, NULL, term);
    if (type && other) {
        if (!check(&c, NULL, other, type)) type = NULL;
        else if (!equal_at(&c, NULL, type, term, other)) type = reject(&c, "not-convertible");
    }
    if (type) c.result.type = normal(&c, type);
    if (c.result.type && request == RELAY_ELABORATE) c.result.residual = term;
    if (c.result.type && normalize) c.result.normal = normal(&c, term);
    if (c.result.type && (request == RELAY_CONTRACT || request == RELAY_EXECUTE))
        c.result.normal = export_value(&c, c.result.type, normalize ? c.result.normal : term);
    if (c.result.type && request == RELAY_SPECIALIZE) {
        Atom *residual = unroll(&c, term);
        if (residual && check(&c, NULL, residual, type)) {
            if (equal_at(&c, NULL, type, term, residual)) c.result.residual = residual;
            else outside(&c, "specialization-conversion");
        }
        if (!c.result.residual) c.result.type = NULL;
    }
    if (!c.result.reason && (!c.result.type ||
            ((normalize || request == RELAY_CONTRACT) && !c.result.normal))) {
        cetta_eval_completion_record(&episode->completion, CETTA_EVAL_INCOMPLETE_CAPACITY);
        stop(&c, CETTA_NIK_OUTCOME_INCOMPLETE, "capacity");
    }
    return c.result;
}
