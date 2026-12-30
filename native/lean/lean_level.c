/* A level is a maximum of guarded summands, following the normal forms of
 * Géran and Lean4Lean.Level. The summand (S,x,n) contributes x+n when all
 * parameters in S are positive, and zero otherwise. For a variable x,
 * S includes x. With nil for x, which is no name, the summand is the
 * constant n. This handles imax without enumerating assignments to all
 * universe variables. */
#include "lean_operations.h"
#include <string.h>

static LeanTerm join_guards(LeanKernel *k, LeanTerm x, LeanTerm y) {
    if (x == y || y == k->nil) return x;
    if (x == k->nil) return y;
    uint32_t m = width(k, x), n = width(k, y);
    if (m > UINT32_MAX - n || (uint64_t)(m+n) * sizeof(LeanTerm) > SIZE_MAX) {
        lean_fail(k, LEAN_RESOURCE, "universe guard");
        return 0;
    }
    LeanTerm local[8];
    LeanTerm *a = m+n <= 8 ? local : malloc((m+n)*sizeof(*a));
    if (!a) { lean_fail(k, LEAN_RESOURCE, "universe guard"); return 0; }
    uint32_t i = 0, j = 0, num = 0;
    while (i < m || j < n) {
        LeanTerm l = part(k, x, i), r = part(k, y, j);
        if (!r || (l && l < r)) a[num++] = l, ++i;
        else {
            a[num++] = r;
            ++j;
            if (l == r) ++i;
        }
    }
    LeanTerm res = num ? lean_vector(k, a, num) : k->nil;
    if (a != local) free(a);
    return res;
}

static bool subset(const LeanKernel *k, LeanTerm x, LeanTerm y) {
    if (x == y || x == k->nil) return true;
    uint32_t j = 0;
    for (uint32_t i = 0; i < width(k, x); ++i) {
        LeanTerm v = part(k, x, i);
        while (j < width(k, y) && part(k, y, j) < v) ++j;
        if (part(k, y, j++) != v) return false;
    }
    return true;
}

static bool dominates(const LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (a == b) return true;
    TcLeadingItems x = tc_leading_items(k->terms, a), y = tc_leading_items(k->terms, b);
    if (y.first != k->nil && x.first != y.first) return false;
    int64_t i = tc_scalar_at(k->terms, x.second), j = tc_scalar_at(k->terms, y.second);
    /* A variable is at least one when active. Only a summand
     * on that same variable can cover its unbounded contribution. */
    return i + (y.first == k->nil && x.first != k->nil) >= j && subset(k, x.label, y.label);
}

typedef struct {
    LeanTerm *summands;
    size_t size, cap;
} LevelMax;

/* Summands are ordered by decreasing parameter number, constants
 * last. A summand can cover a variable only in its own group. A
 * constant can also be covered by an earlier variable, but can never
 * displace one. Both cases thus reduce a suffix in place.
 * See LevelFrontier.skip_other_parameters and KeyedFrontier.run_lookup. */
static inline LeanTerm base(const LeanKernel *k, LeanTerm a) {
    LeanTerm x = first(k, a);
    return x == k->nil ? 0 : x;
}

static bool include(LeanKernel *k, LevelMax *m, size_t start, LeanTerm a) {
    if (!a || !lean_tick(k)) return false;
    for (size_t i = start; i < m->size;) {
        if (!lean_tick(k)) return false;
        if (dominates(k, m->summands[i], a)) return true;
        if (dominates(k, a, m->summands[i]))
            m->summands[i] = m->summands[--m->size];
        else ++i;
    }
    if (m->size == m->cap &&
        !lean_reserve(k, (void **)&m->summands, &m->cap, m->size+1, sizeof(LeanTerm))) return false;
    m->summands[m->size++] = a;
    return true;
}

static bool positive(const LeanKernel *k, LeanTerm x) {
    for (uint32_t i = width(k, x); i; ) {
        LeanTerm a = part(k, x, --i);
        if (base(k, a)) break;
        if (part(k, a, 0) == k->nil) return true;
    }
    return false;
}

/* Merge two already reduced maxima. For imax with a possibly zero
 * right side, restriction changes the guard and preserves the base.
 * Distinct variable groups of either input need no comparisons. */
static bool merge(LeanKernel *k, LevelMax *sum, LeanTerm x, LeanTerm y, bool guarded) {
    TcChildren left = tc_children(k->terms, x), right = tc_children(k->terms, y);
    uint32_t m = left.count, n = right.count, i = 0, j = 0;
    LeanTerm u = base(k, tc_child(left, 0)), v = base(k, tc_child(right, 0));
    while (i < m || j < n) {
        LeanTerm key = u > v ? u : v;
        size_t start = key ? sum->size : 0;
        bool separate = key && u != v;
        while (j < n && v == key) {
            if (!include(k, sum, key ? sum->size : 0, tc_child(right, j))) return false;
            v = ++j < n ? base(k, tc_child(right, j)) : 0;
        }
        while (i < m && u == key) {
            LeanTerm a = tc_child(left, i);
            if (!guarded) {
                if (!include(k, sum, separate ? sum->size : start, a)) return false;
            } else {
                for (uint32_t b = 0; b < n; ++b) {
                    LeanTerm guard = join_guards(k, part(k, a, 0), part(k, tc_child(right, b), 0));
                    if (!guard || !include(k, sum, start, LEAN_TUPLE(k, guard, first(k, a), second(k, a))))
                        return false;
                }
            }
            u = ++i < m ? base(k, tc_child(left, i)) : 0;
        }
    }
    return true;
}

static LeanTerm normal(LeanKernel *k, LeanTerm u);

typedef struct {
    LeanKernel *k;
    LeanTerm u;
    LeanTerm out;
} LevelNormalHop;

static void level_normal_hop_run(void *ctx) {
    LevelNormalHop *a = (LevelNormalHop *)ctx;
    a->out = normal(a->k, a->u);
}

static LeanTerm normal(LeanKernel *k, LeanTerm u) {
    if (!u || k->status) return 0;
    if (lean_stack_low(k)) {
        LevelNormalHop hop = {k, u, 0};
        return lean_stack_hop(k, level_normal_hop_run, &hop) ? hop.out : 0;
    }
    if (u == k->zero) return k->nil;
    LeanTerm v = tc_memo_get(&k->levels, u);
    if (v) return v;
    if (!lean_tick(k)) return 0;
    LevelMax sum = {0};
    LeanTerm x = first(k, u), y = second(k, u);
    LeanTag op = tag(k, u);
    if (op == L_PARAM) {
        v = LEAN_TUPLE(k, LEAN_TUPLE(k, LEAN_TUPLE(k, x), x, small(k, 0)));
    } else if (op == L_SUCC) {
        x = normal(k, x);
        if (!x) goto done;
        /* Raising all offsets preserves every dominance comparison.
         * The extra one matters exactly when x can vanish. */
        for (uint32_t i = 0; i < width(k, x); ++i) {
            LeanTerm a = part(k, x, i);
            LeanTerm inc = tc_integer(k->terms, tc_value(k->terms, second(k, a)) + 1);
            if (!include(k, &sum, sum.size, LEAN_TUPLE(k, part(k, a, 0), first(k, a), inc))) goto done;
        }
        if (!positive(k, x) && !include(k, &sum, sum.size,
                LEAN_TUPLE(k, k->nil, k->nil, small(k, 1)))) goto done;
    } else if (op == L_MAX || op == L_IMAX) {
        y = normal(k, y);
        if (!y) goto done;
        if (op == L_IMAX && y == k->nil) { v = k->nil; goto done; }
        x = normal(k, x);
        if (!x) goto done;
        if (x == y || x == k->nil) { v = y; goto done; }
        if (y == k->nil) { v = x; goto done; }
        if (!merge(k, &sum, x, y, op == L_IMAX && !positive(k, y))) goto done;
    } else {
        lean_fail(k, LEAN_FAULT, "expected universe");
        goto done;
    }
    if (!v) v = lean_vector(k, sum.summands, (uint32_t)sum.size);
done:
    free(sum.summands);
    if (v) lean_put(k, &k->levels, u, v);
    return v;
}

/* Evaluate exactly the two sign questions. A parameter vanishes at
 * the all-zero assignment and is positive somewhere. Maximum joins
 * these three cases and imax has precisely the sign of its right
 * operand. A different memo key keeps this answer apart from the
 * guarded summands of the same term. */
typedef enum { LEVEL_ZERO_ONLY = 1, LEVEL_VARIES, LEVEL_POSITIVE } LevelSign;

static LevelSign level_sign(LeanKernel *k, LeanTerm u);

typedef struct {
    LeanKernel *k;
    LeanTerm u;
    LevelSign out;
} LevelSignHop;

static void level_sign_hop_run(void *ctx) {
    LevelSignHop *a = (LevelSignHop *)ctx;
    a->out = level_sign(a->k, a->u);
}

static LevelSign level_sign(LeanKernel *k, LeanTerm u) {
    if (!u || k->status || u == k->zero) return LEVEL_ZERO_ONLY;
    if (lean_stack_low(k)) {
        LevelSignHop hop = {k, u, LEVEL_ZERO_ONLY};
        return lean_stack_hop(k, level_sign_hop_run, &hop) ? hop.out : LEVEL_ZERO_ONLY;
    }
    LeanTag op = tag(k, u);
    if (op == L_SUCC) return LEVEL_POSITIVE;
    if (op == L_PARAM) return LEVEL_VARIES;
    uint64_t key = lean_key(1, u);
    uint32_t cached = tc_memo_get(&k->levels, key);
    if (cached) return (LevelSign)cached;
    if (!lean_tick(k)) return LEVEL_ZERO_ONLY;
    if (op != L_MAX && op != L_IMAX) {
        lean_fail(k, LEAN_FAULT, "expected universe");
        return LEVEL_ZERO_ONLY;
    }
    LevelSign s = level_sign(k, second(k, u));
    if (op == L_MAX && s != LEVEL_POSITIVE) {
        LevelSign other = level_sign(k, first(k, u));
        if (other > s) s = other;
    }
    if (!k->status) lean_put(k, &k->levels, key, s);
    return s;
}

bool lean_level_positive(LeanKernel *k, LeanTerm u) {
    return level_sign(k, u) == LEVEL_POSITIVE && !k->status;
}

bool lean_level_nonzero(LeanKernel *k, LeanTerm u) {
    return level_sign(k, u) != LEVEL_ZERO_ONLY && !k->status;
}

bool lean_level_le(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (!a || !b) return false;
    if (a == b || a == k->zero) return true;
    if (b == k->zero) return level_sign(k, a) == LEVEL_ZERO_ONLY && !k->status;
    LeanTerm x = normal(k, a), y = normal(k, b);
    if (!x || !y) return false;
    if (x == y) return true;
    TcChildren left = tc_children(k->terms, x), right = tc_children(k->terms, y);
    uint32_t j = 0, n = right.count;
    for (uint32_t i = 0; i < left.count; ++i) {
        LeanTerm need = tc_child(left, i), key = base(k, need);
        while (key && j < n && base(k, tc_child(right, j)) > key) {
            if (!lean_tick(k)) return false;
            ++j;
        }
        bool found = false;
        for (uint32_t q = key ? j : 0; q < n; ++q) {
            if (!lean_tick(k)) return false;
            LeanTerm have = tc_child(right, q);
            if (key && base(k, have) != key) return false;
            if (dominates(k, have, need)) { found = true; break; }
        }
        if (!found) return false;
    }
    return true;
}

bool lean_level_eq(LeanKernel *k, LeanTerm a, LeanTerm b) {
    return lean_level_le(k, a, b) && lean_level_le(k, b, a);
}

bool lean_levels_eq(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (a == b) return a != 0;
    if (!a || !b || width(k, a) != width(k, b)) return false;
    for (uint32_t i = 0; i < width(k, a); ++i)
        if (!lean_level_eq(k, part(k, a, i), part(k, b, i))) return false;
    return true;
}

/* Reproduce the local simplifications of Lean's level constructors
 * during declaration specialization. A stronger algebraic simplifier
 * could change the syntax of a recomputed recursor. */
LeanTerm lean_rebuild_max(LeanKernel *k, LeanTag op, LeanTerm a, LeanTerm b) {
    if (a == b || a == k->zero) return b;
    if (op == L_IMAX && !lean_level_positive(k, b)) {
        if (b == k->zero || (tag(k, a) == L_SUCC && first(k, a) == k->zero)) return b;
        return LEAN_NODE(k, L_IMAX, a, b);
    }
    if (b == k->zero) return a;
    if (tag(k, b) == L_MAX && (first(k, b) == a || second(k, b) == a)) return b;
    if (tag(k, a) == L_MAX && (first(k, a) == b || second(k, a) == b)) return a;
    LeanTerm x = a, y = b;
    while (tag(k, x) == L_SUCC && tag(k, y) == L_SUCC) {
        x = first(k, x);
        y = first(k, y);
    }
    if (tag(k, x) == L_SUCC) {
        do x = first(k, x); while (tag(k, x) == L_SUCC);
        if (x == y) return a;
    } else if (tag(k, y) == L_SUCC) {
        do y = first(k, y); while (tag(k, y) == L_SUCC);
        if (x == y) return b;
    }
    return LEAN_NODE(k, L_MAX, a, b);
}

LeanTerm lean_product_level(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (a == b || b == k->zero || a == k->zero) return b;
    if (tag(k, a) == L_SUCC && first(k, a) == k->zero) return b;
    if (lean_level_le(k, a, b)) return b;
    if (!lean_level_positive(k, b)) return LEAN_NODE(k, L_IMAX, a, b);
    if (lean_level_le(k, b, a)) return a;
    return LEAN_NODE(k, L_MAX, a, b);
}
