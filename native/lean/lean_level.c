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
    if (m > UINT32_MAX - n) { lean_fail(k, LEAN_RESOURCE, "universe guard"); return 0; }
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
    LeanTerm x = first(k, a), y = first(k, b);
    int64_t i = tc_value(k->terms, second(k, a)), j = tc_value(k->terms, second(k, b));
    /* With precisely b's guard positive, a variable can witness a
     * constant up to i+1. A variable itself is unbounded. */
    bool tall = y == k->nil ? i + (x != k->nil) >= j : x == y && i >= j;
    return tall && subset(k, part(k, a, 0), part(k, b, 0));
}

typedef struct {
    LeanTerm *summands;
    size_t size, cap;
} LevelMax;

static bool include(LeanKernel *k, LevelMax *m, LeanTerm a) {
    if (!a) return false;
    for (size_t i = 0; i < m->size;) {
        if (!lean_tick(k)) return false;
        if (dominates(k, m->summands[i], a)) return true;
        if (dominates(k, a, m->summands[i]))
            m->summands[i] = m->summands[--m->size];
        else ++i;
    }
    if (!lean_reserve(k, (void **)&m->summands, &m->cap, m->size+1, sizeof(LeanTerm))) return false;
    m->summands[m->size++] = a;
    return true;
}

static LeanTerm normal(LeanKernel *k, LeanTerm u) {
    if (!u || k->status) return 0;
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
        if (!x || !include(k, &sum, LEAN_TUPLE(k, k->nil, k->nil, small(k, 1)))) goto done;
        for (uint32_t i = 0; i < width(k, x); ++i) {
            LeanTerm a = part(k, x, i);
            LeanTerm inc = tc_integer(k->terms, tc_value(k->terms, second(k, a)) + 1);
            if (!include(k, &sum, LEAN_TUPLE(k, part(k, a, 0), first(k, a), inc))) goto done;
        }
    } else if (op == L_MAX || op == L_IMAX) {
        y = normal(k, y);
        if (!y) goto done;
        if (op == L_IMAX && y == k->nil) { v = k->nil; goto done; }
        x = normal(k, x);
        if (!x) goto done;
        bool positive = op == L_MAX;
        for (uint32_t i = 0; i < width(k, y); ++i) {
            LeanTerm b = part(k, y, i);
            positive |= part(k, b, 0) == k->nil;
            if (!include(k, &sum, b)) goto done;
        }
        for (uint32_t i = 0; i < width(k, x); ++i) {
            LeanTerm a = part(k, x, i);
            if (positive) {
                if (!include(k, &sum, a)) goto done;
            } else {
                for (uint32_t j = 0; j < width(k, y); ++j) {
                    LeanTerm b = part(k, y, j);
                    LeanTerm guard = join_guards(k, part(k, a, 0), part(k, b, 0));
                    if (!include(k, &sum, LEAN_TUPLE(k, guard, first(k, a), second(k, a)))) goto done;
                }
            }
        }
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

bool lean_level_le(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (!a || !b) return false;
    if (a == b || a == k->zero) return true;
    LeanTerm x = normal(k, a), y = normal(k, b);
    if (!x || !y) return false;
    for (uint32_t i = 0; i < width(k, x); ++i) {
        bool found = false;
        for (uint32_t j = 0; !found && j < width(k, y); ++j) {
            if (!lean_tick(k)) return false;
            found = dominates(k, part(k, y, j), part(k, x, i));
        }
        if (!found) return false;
    }
    return true;
}

bool lean_level_eq(LeanKernel *k, LeanTerm a, LeanTerm b) {
    return lean_level_le(k, a, b) && lean_level_le(k, b, a);
}

bool lean_levels_eq(LeanKernel *k, LeanTerm a, LeanTerm b) {
    if (!a || !b || width(k, a) != width(k, b)) return false;
    for (uint32_t i = 0; i < width(k, a); ++i)
        if (!lean_level_eq(k, part(k, a, i), part(k, b, i))) return false;
    return true;
}

bool lean_level_positive(LeanKernel *k, LeanTerm u) {
    if (tag(k, u) == L_SUCC) return true;
    LeanTerm x = normal(k, u);
    for (uint32_t i = 0; i < width(k, x); ++i)
        if (part(k, part(k, x, i), 0) == k->nil) return true;
    return false;
}

/* Is the level above zero under some assignment, if not under all? The
 * fields of a family in such a sort need no guard. Its declared level is
 * not always zero either, so it bounds the level of every field, and
 * wherever the family is a proposition the fields are proofs. */
bool lean_level_nonzero(LeanKernel *k, LeanTerm u) {
    return lean_level_positive(k, u) || (!lean_level_eq(k, u, k->zero) && !k->status);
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
