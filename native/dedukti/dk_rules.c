/* When a rewrite rule fires. */
#include "native/dedukti/dk_kernel.h"

#include <stdlib.h>
#include <string.h>

/* ---- Patterns ---- */

static void free_pattern(DkPattern *p) {
    if (!p) return;
    for (uint32_t i = 0; p->arguments && i < p->count + p->more; ++i) free_pattern(p->arguments[i]);
    free(p->arguments);
    free(p->bound);
    free(p);
}

void dk_free_rules(DkRule *rule) {
    while (rule) {
        DkRule *next = rule->next;
        free_pattern(rule->left);
        free(rule->guards);
        free(rule);
        rule = next;
    }
}

DkTerm dk_rule_variable(DkKernel *k, uint32_t slot) {
    return dk_const(k, k->rule_module, tc_integer(k->terms, slot));
}

DkTerm dk_function_of(DkKernel *k, DkTerm t, uint32_t depth, const uint32_t *bound, uint32_t count) {
    uint32_t range = UINT32_MAX, slots = 0;
    if (!depth && !count) return t;
    if (!tc_loose_indices(k->terms, t, &range, &slots)) return 0;
    if (range) {
        uint32_t outside = range > depth ? range - depth : 0, n = 0;
        TcBinderImage few[32], *images = count + outside <= 32 ? few : malloc((count + outside) * sizeof *images);
        if (!images) { dk_fail(k, DK_LIMIT, "memory"); return 0; }
        for (uint32_t i = 0; i < count; ++i) images[n++] = (TcBinderImage){bound[i], dk_var(k, count-1-i)};
        for (uint32_t i = 0; i < outside; ++i) images[n++] = (TcBinderImage){depth + i, dk_var(k, count + i)};
        DkTerm result = 0;
        bool good = tc_binder_substitute_scope(k->binder, t, images, n, &result) == TC_DECIDED_ADMITTED;
        if (images != few) free(images);
        if (!good) return 0;
        t = result;
    }
    for (uint32_t i = 0; t && i < count; ++i) t = dk_lam(k, 0, t);
    return t;
}

DkTerm dk_value_of(DkKernel *k, DkTerm t, uint32_t depth, const uint32_t *bound, uint32_t count) {
    DkTerm f = dk_function_of(k, t, depth, bound, count);
    return f || k->status != DK_ACCEPTED ? f : dk_function_of(k, dk_normal(k, t), depth, bound, count);
}

/* ---- Sums ----
 *
 * For a symbol c that is associative and commutative, c a b is a sum. Its
 * parts are those of a and those of b, in any order, and the unit is none. */

static bool is_call_of(const DkKernel *k, const DkSymbol *c, DkTerm t) {
    uint32_t n;
    DkTerm head = dk_head(k, t, &n);
    return n == 2 && dk_tag(k, head) == DK_CONST && dk_part(k, head, 1) == c->module && dk_part(k, head, 2) == c->name;
}

/* The rules for a sum find what they rewrite anywhere in it. So what stands
 * BELOW another sum does not have to be computed as a sum of its own. It may
 * be, unless the rules contradict each other. */
static bool parts(DkKernel *k, const DkSymbol *c, DkTerm t, bool below) {
    if (!t || !dk_tick(k) || !(t = dk_weak_part(k, t, below && k->every_way && k->strict ? c : NULL))) return false;
    if (is_call_of(k, c, t)) return parts(k, c, dk_part(k, dk_part(k, t, 1), 2), true) && parts(k, c, dk_part(k, t, 2), true);
    if (c->unit && dk_same(k, t, c->unit) &&
        (!k->every_way || dk_alike(k, t, c->unit) || !dk_choose(k, 2))) return true;
    return k->status == DK_ACCEPTED && dk_push(k, t);
}

/* The place on the stack, from FROM up to TO, of a term that is the same as
 * T, or TO if there is none. Those with a mark are left out: MARKS says where
 * the marks stand, or NONE. Where rules contradict each other, two terms can
 * be the same as T and not the same as each other. So each of them is a way. */
#define NONE SIZE_MAX
static size_t partner(DkKernel *k, DkTerm t, size_t from, size_t to, size_t marks) {
    const size_t base = k->top;
    for (int other = 0; other < 2 && (k->every_way || k->top == base); ++other)
        for (size_t j = from; j < to && k->status == DK_ACCEPTED && (k->every_way || k->top == base); ++j) {
            const DkTerm x = k->stack[j];
            if ((x != t) != other || (marks != NONE && k->stack[marks+j-from]) || !dk_same(k, x, t)) continue;
            size_t i = base;
            while (i < k->top && !dk_alike(k, k->stack[from + k->stack[i]], x)) ++i;
            if (i == k->top) (void)dk_push(k, (DkTerm)(j - from));
        }
    const uint32_t many = (uint32_t)(k->top - base);
    const size_t place = many ? from + k->stack[base + (many > 1 ? dk_choose(k, many) : 0)] : to;
    k->top = base;
    return k->status == DK_ACCEPTED ? place : to;
}

/* Those on the stack, or the unit where there is none. Zero if c has no unit. */
static DkTerm sum_of(DkKernel *k, const DkSymbol *c, size_t from, size_t to) {
    if (from == to) return c->unit;
    DkTerm head = dk_const(k, c->module, c->name), t = k->stack[to-1];
    for (size_t i = to-1; i > from; --i) t = dk_app(k, dk_app(k, head, k->stack[i-1]), t);
    return t;
}

bool dk_same_sum(DkKernel *k, const DkSymbol *c, DkTerm a, DkTerm b) {
    size_t base = k->top;
    bool yes = parts(k, c, a, true);
    size_t middle = k->top;
    yes = yes && parts(k, c, b, true) && k->top - middle == middle - base;
    for (size_t i = base; yes && i < middle; ++i) {
        size_t j = partner(k, k->stack[i], middle, k->top, NONE);
        if ((yes = j < k->top)) k->stack[j] = k->stack[--k->top];
    }
    k->top = base;
    return yes && k->status == DK_ACCEPTED;
}

static int by_number(const void *a, const void *b) {
    DkTerm x = *(const DkTerm *)a, y = *(const DkTerm *)b;
    return (x > y) - (x < y);
}
/* One order for all sums with these parts. */
DkTerm dk_normal_sum(DkKernel *k, const DkSymbol *c, DkTerm a, DkTerm b) {
    size_t base = k->top;
    DkTerm t = 0;
    if (parts(k, c, a, true) && parts(k, c, b, true)) {
        bool good = true;
        for (size_t i = base; good && i < k->top; ++i) {
            DkTerm n = dk_normal(k, k->stack[i]);
            if ((good = n)) k->stack[i] = n;
        }
        if (good) {
            qsort(k->stack + base, k->top - base, sizeof *k->stack, by_number);
            t = sum_of(k, c, base, k->top);
        }
    }
    k->top = base;
    return t;
}

/* ---- Matching ----
 *
 * The values of the variables stand on the stack, a zero for one that has
 * none yet. A sum gives its parts to its patterns in any way that fits. So
 * what is still to match is kept, and each choice goes on with it. */

typedef struct { DkTerm term; uint32_t arity; const DkRule *rule; } Result;
typedef struct {
    DkKernel *k;
    const DkSymbol *symbol;
    const DkRule *rule;
    size_t values;
    Result *results;                /* those that differ, if all of them are asked for */
    uint32_t count, room;
} Match;

/* The binders that the pattern has opened, the innermost first. */
typedef struct Binders {
    const struct Binders *next;
    DkTerm domain;
    uint32_t depth;                 /* how many there are */
} Binders;
static uint32_t depth_of(const Binders *b) { return b ? b->depth : 0; }

/* COUNT more patterns for terms on the stack, the first one at AT, the next
 * ones below it. */
typedef struct Arguments {
    const struct Arguments *next;
    DkPattern *const *patterns;
    size_t at;
    uint32_t count;
    const Binders *binders;
} Arguments;

/* The parts on the stack from FROM up to TO are for those patterns of a sum
 * that have no mark. The marks stand on the stack from DONE on. */
typedef struct Sum {
    const struct Sum *next;
    const DkPattern *p;
    size_t from, to, done;
    const Binders *binders;
    bool whole;                     /* the rule rewrites this very sum, and nothing is taken yet */
} Sum;

static bool match(Match *m, const Arguments *a, const Sum *s);
static bool fits(Match *m);

static bool no_marks(DkKernel *k, uint32_t count) {
    while (count && dk_push(k, 0)) --count;
    return !count;
}

static DkTerm *value_at(const Match *m, uint32_t slot) { return m->k->stack + m->values + slot; }

/* What stands at a place, as a function of the variables that are bound
 * around it. Where the variable of the rule stands twice, the check of the
 * rule took both types of these for the same. So they have to be: a constant
 * function would fit any types. */
static DkTerm value_at_place(Match *m, const DkPattern *p, DkTerm t, const Binders *binders) {
    DkKernel *k = m->k;
    uint32_t depth = depth_of(binders), count = p->kind == DK_P_PLACE ? p->count : 0;
    DkTerm value = dk_value_of(k, t, depth, p->bound, count), body = value;
    if (!value || !count || !p->typed || !(p->twice || p->bare)) return value;
    for (uint32_t i = 0; i < count; ++i) body = dk_body(k, body);
    for (uint32_t i = count; body && i; --i) {
        const Binders *b = binders;
        for (uint32_t j = p->bound[i-1]; j; --j) b = b->next;
        DkTerm domain = b->domain == k->nil ? b->domain :
            dk_value_of(k, dk_shift(k, b->domain, p->bound[i-1] + 1), depth, p->bound, i-1);
        for (uint32_t j = 0; domain && domain != k->nil && j < i-1; ++j) domain = dk_body(k, domain);
        if (!domain) {
            dk_fail(k, DK_UNDECIDED, "the type of a bound variable depends on another one than the rule says");
            return 0;
        }
        body = dk_lam(k, domain, body);
    }
    return body;
}

static bool given(Match *m, const DkPattern *p, DkTerm t, const Binders *binders, const Arguments *a, const Sum *s) {
    DkTerm value = value_at_place(m, p, t, binders);
    if (!value) return false;
    DkTerm before = *value_at(m, p->slot);
    if (before && !dk_same(m->k, before, value)) return false;
    /* Of two values the one that has the types of its arguments stays. */
    if (!before || p->typed) *value_at(m, p->slot) = value;
    if (match(m, a, s)) return true;
    *value_at(m, p->slot) = before;
    return false;
}

static bool matches(Match *m, const DkPattern *p, DkTerm t, const Binders *binders, const Arguments *a, const Sum *s) {
    DkKernel *k = m->k;
    size_t base = k->top;
    uint32_t n;
    bool yes = false;
    if (!t || !dk_tick(k)) return false;
    switch (p->kind) {
    case DK_P_PLACE: case DK_P_GUARD: return given(m, p, t, binders, a, s);
    case DK_P_FUNCTION:
        t = dk_weak(k, t);
        return dk_tag(k, t) == DK_LAM &&
               matches(m, p->arguments[0], dk_body(k, t), &(Binders){binders, dk_part(k, t, 1), depth_of(binders) + 1}, a, s);
    case DK_P_CALL:
        if (!(t = dk_weak(k, t)) || dk_head(k, t, &n) != p->head || n != p->count) return false;
        for (; n; --n, t = dk_part(k, t, 1)) if (!dk_push(k, dk_part(k, t, 2))) return false;
        yes = match(m, &(Arguments){a, p->arguments, k->top - 1, p->count, binders}, s);
        break;
    case DK_P_SUM: {
        const DkSymbol *c = dk_find(k, dk_part(k, p->head, 1), dk_part(k, p->head, 2));
        if (p->more) {
            if (!(t = dk_weak(k, t)) || dk_head(k, t, &n) != p->head || n != p->more + 2) return false;
            for (; n > 2; --n, t = dk_part(k, t, 1)) if (!dk_push(k, dk_part(k, t, 2))) return false;
        }
        Arguments rest = {a, p->arguments + p->count, k->top - 1, p->more, binders};
        size_t done = k->top, from = done + p->count;
        yes = no_marks(k, p->count) && parts(k, c, t, false) &&
              match(m, &rest, &(Sum){s, p, from, k->top, done, binders, false});
    }
    }
    k->top = base;
    return yes;
}

/* What the pattern stands for, if that is decided already. */
static DkTerm decided(Match *m, const DkPattern *p, uint32_t depth) {
    DkKernel *k = m->k;
    DkTerm value = *value_at(m, p->slot);
    if (p->kind == DK_P_GUARD) {
        value = m->rule->guards[p->slot];
        for (uint32_t i = 0; i < m->rule->slots; ++i)
            if (!*value_at(m, m->rule->slots - 1 - i) && dk_has_index(k, value, i)) return 0;
        value = dk_fill(k, m->rule, value, m->values);
    } else if (value) {
        DkTerm few[32], *arguments = p->count <= 32 ? few : malloc(p->count * sizeof *arguments);
        if (!arguments) { dk_fail(k, DK_LIMIT, "memory"); return 0; }
        if (depth) value = dk_shift(k, value, depth);
        for (uint32_t i = 0; value && i < p->count; ++i) {
            arguments[i] = dk_var(k, p->bound[i]);
            value = dk_body(k, value);
        }
        value = dk_instantiate(k, value, arguments, p->count);
        if (arguments != few) free(arguments);
        return value;
    }
    return value && depth ? dk_shift(k, value, depth) : value;
}

static bool same_place(const DkPattern *p, const DkPattern *q) {
    return p->kind == DK_P_PLACE && q->kind == DK_P_PLACE && p->slot == q->slot && p->count == q->count &&
           (!p->count || !memcmp(p->bound, q->bound, p->count * sizeof *p->bound));
}

/* The order in which the patterns of the sums get their parts. */
enum {
    EMPTY,          /* no pattern is left */
    RIGID,          /* a constant, a bound variable or a function decides which part fits */
    DECIDED,        /* it is known what the variable stands for */
    LAST,           /* a variable, and nothing else */
    ONE_PART,       /* a variable for which one part is enough */
    MANY_PARTS,
    ANY_REST,       /* a variable that can take what is left */
    LATER           /* a place {t}, where t is not known yet */
};

static unsigned next_part(Match *m, const Sum *s, uint32_t *which) {
    unsigned least = EMPTY;
    for (uint32_t i = 0; i < s->p->count; ++i) {
        if (m->k->stack[s->done+i]) continue;
        const DkPattern *q = s->p->arguments[i];
        unsigned rank = q->kind == DK_P_PLACE || q->kind == DK_P_GUARD ? LATER : RIGID;
        if (rank == LATER && decided(m, q, depth_of(s->binders))) rank = DECIDED;
        else if (q->kind == DK_P_PLACE) {
            bool others = false;
            for (uint32_t j = 0; !others && j < s->p->count; ++j)
                others = !m->k->stack[s->done+j] && !same_place(q, s->p->arguments[j]);
            rank = !others ? LAST : !q->one ? MANY_PARTS : q->free ? ANY_REST : ONE_PART;
        }
        if (least == EMPTY || rank < least) { least = rank; *which = i; }
    }
    return least;
}

/* A variable takes parts, each as often as it stands in the sum. */
typedef struct {
    Match *m;
    const Sum *s, *others;
    const DkPattern *q;
    const DkSymbol *symbol;
    uint32_t times;
    size_t done;
    size_t marks;                   /* one for each part, on the stack */
} Choice;

/* COPIES more parts that are the same as T get the mark. */
static bool copied(DkKernel *k, DkTerm t, uint32_t copies, size_t from, size_t to, size_t marks, uint32_t mark) {
    for (; copies; --copies) {
        size_t j = partner(k, t, from, to, marks);
        if (j == to) return false;
        k->stack[marks+j-from] = mark;
    }
    return true;
}

static bool choose(Choice *c, uint32_t from, uint32_t more, uint32_t level) {
    DkKernel *k = c->m->k;
    const size_t at = c->s->from, base = k->top;
    const uint32_t n = (uint32_t)(c->s->to - at);
    if (!more) {
        Sum left = *c->s;
        left.next = c->others;
        left.done = c->done;
        left.whole = false;
        for (uint32_t i = 0; i < n; ++i) if (k->stack[c->marks+i] % 2 && !dk_push(k, k->stack[at+i])) return false;
        DkTerm x = sum_of(k, c->symbol, base, k->top);
        k->top = left.from = base;
        for (uint32_t i = 0; i < n; ++i) if (!k->stack[c->marks+i] && !dk_push(k, k->stack[at+i])) return false;
        left.to = k->top;
        bool yes = x && given(c->m, c->q, x, c->s->binders, NULL, &left);
        k->top = base;
        return yes;
    }
    for (uint32_t i = from; i < n && k->status == DK_ACCEPTED; ++i) {
        bool again = k->stack[c->marks+i] != 0;
        for (uint32_t j = from; j < i && !again; ++j) again = !k->stack[c->marks+j] && k->stack[at+j] == k->stack[at+i];
        if (again) continue;
        k->stack[c->marks+i] = 2*level + 1;
        if (copied(k, k->stack[at+i], c->times - 1, at, c->s->to, c->marks, 2*level + 2) &&
            choose(c, i + 1, more - 1, level + 1)) return true;
        for (uint32_t j = 0; j < n; ++j)
            if (k->stack[c->marks+j] == 2*level + 1 || k->stack[c->marks+j] == 2*level + 2) k->stack[c->marks+j] = 0;
    }
    return false;
}

/* The I-th pattern of the sum takes its part, and the OTHERS wait. */
static bool take(Match *m, const Sum *s, const Sum *others, uint32_t i, unsigned rank) {
    DkKernel *k = m->k;
    const size_t base = k->top;
    const uint32_t n = (uint32_t)(s->to - s->from);
    bool yes = false;
    if (rank == EMPTY) return !n && match(m, NULL, others);
    const DkPattern *q = s->p->arguments[i];
    const DkSymbol *c = dk_find(k, dk_part(k, s->p->head, 1), dk_part(k, s->p->head, 2));
    Sum left = *s;
    left.next = others;
    left.done = base;
    left.whole = false;
    for (uint32_t j = 0; j < s->p->count; ++j) if (!dk_push(k, j == i || k->stack[s->done+j])) return false;
    const size_t behind = k->top;
    if (rank == RIGID) {
        for (uint32_t j = 0; !yes && j < n && k->status == DK_ACCEPTED; ++j) {
            left.from = behind;
            for (uint32_t l = 0; l < n; ++l) if (l != j && !dk_push(k, k->stack[s->from+l])) return false;
            left.to = k->top;
            yes = matches(m, q, k->stack[s->from+j], s->binders, NULL, &left);
            k->top = behind;
        }
        left.from = s->from;
        left.to = s->to;
        yes = yes || (c->unit && matches(m, q, c->unit, s->binders, NULL, &left));
        k->top = base;
        return yes;
    }
    if (rank == DECIDED) {
        DkTerm value = decided(m, q, depth_of(s->binders)), before = *value_at(m, q->slot);
        for (uint32_t j = 0; j < n; ++j) if (!dk_push(k, k->stack[s->from+j])) return false;
        left.from = behind;
        left.to = k->top;
        yes = parts(k, c, value, false);
        for (size_t w = behind + n; yes && w < k->top; ++w) {
            size_t j = partner(k, k->stack[w], left.from, left.to, NONE);
            if ((yes = j < left.to)) k->stack[j] = k->stack[--left.to];
        }
        if (yes) {
            k->top = left.to;
            if (q->kind == DK_P_GUARD) *value_at(m, q->slot) = dk_value_of(k, value, depth_of(s->binders), NULL, 0);
            /* The same body, but the types of the bound variables can differ. */
            else if (q->count && (yes = (value = value_at_place(m, q, value, s->binders)) && dk_same(k, before, value)) && q->typed)
                *value_at(m, q->slot) = value;
            yes = yes && match(m, NULL, &left);
            if (!yes) *value_at(m, q->slot) = before;
        }
        k->top = base;
        return yes;
    }
    Choice choice = {.m = m, .s = s, .others = others, .q = q, .symbol = c, .times = 1, .done = base, .marks = behind};
    for (uint32_t j = 0; j < s->p->count; ++j)
        if (!k->stack[base+j] && same_place(q, s->p->arguments[j])) k->stack[base+j] = 1, ++choice.times;
    if (rank == LAST && !n && q->optional) {
        yes = match(m, NULL, &left);
        k->top = base;
        return yes;
    }
    if (!no_marks(k, n)) return false;
    if (rank == LAST) {
        /* All that is left. Each part of the variable stands there as often as the variable. */
        yes = n % choice.times == 0;
        for (uint32_t j = 0; yes && j < n; ++j) {
            if (k->stack[choice.marks+j]) continue;
            k->stack[choice.marks+j] = 1;
            yes = copied(k, k->stack[s->from+j], choice.times - 1, s->from, s->to, choice.marks, 2);
        }
        yes = yes && (n || c->unit) && choose(&choice, 0, 0, 0);
    } else {
        for (uint32_t size = 1; !yes && size <= (q->one ? 1 : n / choice.times) && k->status == DK_ACCEPTED; ++size)
            yes = choose(&choice, 0, size, 0);
        /* With the unit for the first variable c x y --> y would fire without end. */
        if (!yes && c->unit && !s->whole) yes = choose(&choice, 0, 0, 0);
    }
    k->top = base;
    return yes;
}

/* The sums before BEST wait with those behind it. */
static bool without(Match *m, const Sum *s, const Sum *best, const Sum *others, uint32_t i, unsigned rank) {
    if (s == best) return take(m, best, others, i, rank);
    Sum copy = *s;
    copy.next = others;
    return without(m, s->next, best, &copy, i, rank);
}

static bool match(Match *m, const Arguments *a, const Sum *s) {
    DkKernel *k = m->k;
    while (a && !a->count) a = a->next;
    if (a) return matches(m, a->patterns[0], k->stack[a->at], a->binders,
                          &(Arguments){a->next, a->patterns + 1, a->at - 1, a->count - 1, a->binders}, s);
    if (k->status != DK_ACCEPTED) return false;
    if (s) {
        const Sum *best = NULL;
        uint32_t which = 0;
        unsigned least = 0;
        for (const Sum *at = s; at; at = at->next) {
            uint32_t i = 0;
            unsigned rank = next_part(m, at, &i);
            if (!best || rank < least) { best = at; least = rank; which = i; }
        }
        return without(m, s, best, best->next, which, least);
    }
    /* A place {t} fits if t is there. */
    for (uint32_t i = 0; i < m->rule->slots; ++i) {
        if (!m->rule->guards[i]) continue;
        DkTerm asked = dk_fill(k, m->rule, m->rule->guards[i], m->values);
        if (!asked || !dk_same(k, *value_at(m, i), asked)) {
            if (asked && k->profile.checked_guards) dk_fail(k, DK_REFUSED, "a rule fits, and a place {t} has something else than t");
            return false;
        }
    }
    return fits(m);
}

/* ---- Firing ---- */

/* The term with the values of the variables of the rule. */
DkTerm dk_fill(DkKernel *k, const DkRule *rule, DkTerm t, size_t values) {
    for (uint32_t i = 0; i < rule->slots; ++i) if (!k->stack[values+i]) {
        /* One without a value is not mentioned in the term. */
        DkTerm few[64], *all = rule->slots <= 64 ? few : malloc(rule->slots * sizeof *all);
        if (!all) { dk_fail(k, DK_LIMIT, "memory"); return 0; }
        for (uint32_t j = 0; j < rule->slots; ++j) all[j] = k->stack[values+j] ? k->stack[values+j] : k->type;
        t = dk_instantiate(k, t, all, rule->slots);
        if (all != few) free(all);
        return t;
    }
    return dk_instantiate(k, t, k->stack + values, rule->slots);
}

static DkTerm result_of(Match *m) {
    DkKernel *k = m->k;
    DkTerm t = dk_fill(k, m->rule, m->rule->right, m->values), more = *value_at(m, m->rule->slots);
    if (more && m->rule->rest == DK_SUM_AROUND) t = dk_app(k, dk_const(k, m->symbol->module, m->symbol->name), t);
    return more ? dk_app(k, t, more) : t;
}

/* The rule fits with these values. The search goes on if all results are
 * asked for, and this one is kept if it differs from the others. Two rules
 * COMPETE if they fit one term. The ways of one rule to fit a sum do not. */
static bool keep_result(Match *m, DkTerm t, uint32_t arity) {
    DkKernel *k = m->k;
    for (uint32_t i = 0; t && i < m->count; ++i) {
        const Result *one = &m->results[i];
        if (one->term == t && one->arity == arity) return false;
        if (one->arity == arity && dk_alike(k, one->term, t)) {
            k->compete |= one->rule != m->rule && !m->symbol->ac;
            return false;
        }
        k->compete = true;
    }
    if (!t || k->status != DK_ACCEPTED) return false;
    if (m->count == m->room) {
        uint32_t room = m->room ? 2 * m->room : 8;
        Result *grown = realloc(m->results, room * sizeof *grown);
        if (!grown) { dk_fail(k, DK_LIMIT, "memory"); return false; }
        m->results = grown;
        m->room = room;
    }
    m->results[m->count++] = (Result){t, arity, m->rule};
    return false;
}
static bool fits(Match *m) { return !m->k->every_way || keep_result(m, result_of(m), m->rule->arity); }

/* What a term must have at its head to fit, or zero if this is not decided
 * there. A function has no constant at its head, and gets a tag. */
static DkTerm asked_head(const DkPattern *p) {
    return p->kind == DK_P_CALL ? p->head : p->kind == DK_P_FUNCTION ? DK_LAM : 0;
}
static uint64_t rule_key(const DkKernel *k, const DkSymbol *symbol, DkTerm head) {
    return (uint64_t)(symbol - k->symbols + 1) << 32 | head;
}
/* The first rule that can fit the arguments, down to BASE on the stack. */
static const DkRule *first_rule(DkKernel *k, const DkSymbol *symbol, size_t base) {
    if (symbol->mixed || !symbol->rules) return symbol->rules;
    if (k->top - base < symbol->column) return NULL;
    uint32_t n;
    DkTerm t = dk_weak(k, k->stack[k->top - symbol->column]);
    DkTerm head = !t ? 0 : dk_tag(k, t) == DK_LAM ? DK_LAM : dk_head(k, t, &n);
    n = head ? tc_memo_get(&k->first_rule, rule_key(k, symbol, head)) : 0;
    return n ? k->numbered[n-1] : NULL;
}

DkTerm dk_fire(DkKernel *k, const DkSymbol *symbol, size_t base) {
    const size_t top = k->top;
    const bool perhaps = k->perhaps;
    Match m = {.k = k, .symbol = symbol};
    k->perhaps = false;
    if (symbol->unit && top - base >= 2)
        for (size_t i = 1; i <= 2; ++i)
            if (dk_same(k, k->stack[top-i], symbol->unit)) {
                DkTerm other = k->stack[top-3+i];
                if (k->every_way) { keep_result(&m, other, 2); continue; }
                k->top = top - 2;
                return other;
            }
    /* The parts of a sum are computed once, for all of its rules. */
    size_t to = top;
    bool split = false;
    const DkRule *rule = first_rule(k, symbol, base);
    for (; rule && k->status == DK_ACCEPTED; rule = symbol->mixed ? rule->next : rule->alike) {
        const DkPattern *p = rule->left;
        const bool sum = p->kind == DK_P_SUM;
        if (rule->arity > top - base) continue;
        if (sum && !split) {
            if (!parts(k, symbol, k->stack[top-1], true) || !parts(k, symbol, k->stack[top-2], true)) break;
            split = true;
            to = k->top;
        }
        m.rule = rule;
        m.values = to;
        const size_t done = to + rule->slots + 1;
        Arguments rest = {NULL, p->arguments + (sum ? p->count : 0), top - (sum ? 3 : 1), sum ? p->more : p->count, NULL};
        Sum all = {NULL, p, top, to, done, NULL, true};
        const bool room = no_marks(k, rule->slots + 1 + (sum ? p->count : 0));
        DkTerm result = room && match(&m, &rest, sum ? &all : NULL) ? result_of(&m) : 0;
        k->top = to;
        if (result) { k->top = top - rule->arity; return result; }
    }
    DkTerm result = 0;
    size_t left = top;
    if (k->status == DK_ACCEPTED) {
        if (split && k->every_way && to - top < 2) keep_result(&m, sum_of(k, symbol, top, to), 2);
        /* A rule that fits by a choice only does not have to fire. */
        const uint32_t ways = m.count + (m.count && k->perhaps), which = ways > 1 ? dk_choose(k, ways) : 0;
        if (which < m.count) {
            left = top - m.results[which].arity;
            result = m.results[which].term;
        } else if (split && k->every_way) {
            /* The parts stay as they were chosen, in one order. */
            qsort(k->stack + top, to - top, sizeof *k->stack, by_number);
            DkTerm others = sum_of(k, symbol, top + 1, to);
            k->stack[top-1] = k->stack[top];
            k->stack[top-2] = others;
        }
    }
    k->top = left;
    k->perhaps = perhaps;
    free(m.results);
    return result;
}

/* No term fits both patterns, since they ask for different heads. */
static bool apart(const DkPattern *p, const DkPattern *q) {
    if (p->kind == DK_P_FUNCTION && q->kind == DK_P_FUNCTION) return apart(p->arguments[0], q->arguments[0]);
    if ((p->kind == DK_P_FUNCTION && q->kind == DK_P_CALL) || (p->kind == DK_P_CALL && q->kind == DK_P_FUNCTION)) return true;
    if (p->kind != DK_P_CALL || q->kind != DK_P_CALL) return false;
    if (p->head != q->head || p->count != q->count) return true;
    for (uint32_t i = 0; i < p->count; ++i) if (apart(p->arguments[i], q->arguments[i])) return true;
    return false;
}
static bool has_sum(const DkPattern *p) {
    if (p->kind == DK_P_SUM) return true;
    for (uint32_t i = 0; p->arguments && i < p->count; ++i) if (has_sum(p->arguments[i])) return true;
    return false;
}

bool dk_rules_overlap(DkKernel *k) {
    if (k->overlap) return k->overlap == DK_OVERLAP;
    k->overlap = DK_NO_OVERLAP;
    for (uint32_t i = 0; i < k->count; ++i)
        for (const DkRule *r = k->symbols[i].rules; r; r = r->next) {
            bool both = has_sum(r->left);
            for (const DkRule *s = r->next; s && !both; s = s->next) {
                both = has_sum(s->left);
                uint32_t n = r->arity < s->arity ? r->arity : s->arity;
                bool differ = false;
                for (uint32_t j = 0; !both && !differ && j < n; ++j) differ = apart(r->left->arguments[j], s->left->arguments[j]);
                both |= !differ;
            }
            if (both) { k->overlap = DK_OVERLAP; return true; }
        }
    return false;
}

/* ---- From the file's pattern to the one that is matched ---- */

static DkPattern *with_room(DkKernel *k, const DkPattern *p, size_t parts) {
    DkPattern *q = malloc(sizeof *q);
    if (q) {
        *q = *p;
        q->arguments = NULL;
        q->bound = NULL;
        if (parts && !(q->arguments = calloc(parts, sizeof *q->arguments))) { free(q); q = NULL; }
    }
    if (!q) dk_fail(k, DK_LIMIT, "memory");
    return q;
}

static bool is_sum(const DkKernel *k, const DkPattern *p, DkTerm head) {
    if (p->kind != DK_P_CALL || p->count < 2 || dk_tag(k, p->head) != DK_CONST || (head && p->head != head)) return false;
    return head || dk_find(k, dk_part(k, p->head, 1), dk_part(k, p->head, 2))->ac;
}
static size_t count_parts(const DkKernel *k, const DkPattern *p, DkTerm head) {
    if (!is_sum(k, p, head) || p->count != 2) return 1;
    return count_parts(k, p->arguments[0], head) + count_parts(k, p->arguments[1], head);
}

static DkPattern *prepared(DkKernel *k, const DkPattern *p);

static bool add_parts(DkKernel *k, DkPattern *sum, const DkPattern *p) {
    if (is_sum(k, p, sum->head) && p->count == 2)
        return add_parts(k, sum, p->arguments[0]) && add_parts(k, sum, p->arguments[1]);
    return (sum->arguments[sum->count++] = prepared(k, p));
}

static DkPattern *prepared(DkKernel *k, const DkPattern *p) {
    if (is_sum(k, p, 0)) {
        size_t n = count_parts(k, p->arguments[0], p->head) + count_parts(k, p->arguments[1], p->head);
        DkPattern *q = with_room(k, p, n + p->count - 2);
        if (!q) return NULL;
        q->kind = DK_P_SUM;
        q->count = q->more = 0;
        bool good = add_parts(k, q, p->arguments[0]) && add_parts(k, q, p->arguments[1]);
        for (uint32_t i = 2; good && i < p->count; ++i) good = (q->arguments[q->count + q->more++] = prepared(k, p->arguments[i]));
        if (good) return q;
        free_pattern(q);
        return NULL;
    }
    uint32_t n = p->kind == DK_P_CALL || p->kind == DK_P_FUNCTION ? p->count : 0;
    DkPattern *q = with_room(k, p, n);
    for (uint32_t i = 0; q && i < n; ++i)
        if (!(q->arguments[i] = prepared(k, p->arguments[i]))) { free_pattern(q); return NULL; }
    if (q && p->kind == DK_P_PLACE && p->count) {
        if (!(q->bound = malloc(p->count * sizeof *q->bound))) { free(q); dk_fail(k, DK_LIMIT, "memory"); return NULL; }
        memcpy(q->bound, p->bound, p->count * sizeof *q->bound);
    }
    return q;
}

/* How often each variable stands in the pattern. */
static void count_places(const DkPattern *p, uint32_t *times) {
    if (p->kind == DK_P_PLACE) ++times[p->slot];
    else for (uint32_t i = 0; p->arguments && i < p->count + p->more; ++i) count_places(p->arguments[i], times);
}

/* One part is enough for a variable that stands in sums of one symbol only,
 * if in each of them another one can take what is left. For if the rule
 * fires with several parts for it, then also with one of them. ENOUGH counts
 * the places of this kind, and SYMBOLS has the symbol. */
static bool takes_rest(const DkPattern *p, uint32_t depth, const uint32_t *times, const bool *asked) {
    return p->kind == DK_P_PLACE && p->count == depth && times[p->slot] == 1 && !asked[p->slot];
}
static void count_enough(const DkPattern *p, uint32_t depth, const uint32_t *times, const bool *asked,
                         uint32_t *enough, DkTerm *symbols) {
    for (uint32_t i = 0; p->kind == DK_P_SUM && i < p->count; ++i) {
        const DkPattern *q = p->arguments[i];
        if (q->kind != DK_P_PLACE) continue;
        bool rest = false;
        for (uint32_t j = 0; !rest && j < p->count; ++j)
            rest = p->arguments[j]->slot != q->slot && takes_rest(p->arguments[j], depth, times, asked);
        if (!symbols[q->slot]) symbols[q->slot] = p->head;
        if (rest && symbols[q->slot] == p->head) ++enough[q->slot];
    }
    for (uint32_t i = 0; p->arguments && i < p->count + p->more; ++i)
        count_enough(p->arguments[i], depth + (p->kind == DK_P_FUNCTION), times, asked, enough, symbols);
}
static void mark_places(DkPattern *p, uint32_t depth, const uint32_t *times, const bool *asked, const uint32_t *enough,
                        const uint32_t *least) {
    if (p->kind == DK_P_PLACE) {
        p->twice = times[p->slot] > 1;
        p->bare = least[p->slot] < p->count;
        p->one = enough[p->slot] == times[p->slot] && !asked[p->slot];
        p->free = takes_rest(p, depth, times, asked);
    }
    for (uint32_t i = 0; p->arguments && i < p->count + p->more; ++i)
        mark_places(p->arguments[i], depth + (p->kind == DK_P_FUNCTION), times, asked, enough, least);
}

/* Next to c p q --> r there is c p q x --> c r x for a longer sum, unless a
 * variable of the pattern can take what is left. Next to c p --> r there is
 * c p x --> r x. The variable x has the place behind the others. */
static DkPattern *with_rest(DkKernel *k, DkPattern *p, uint32_t slot, bool optional) {
    DkPattern **grown = realloc(p->arguments, (p->count + p->more + 1u) * sizeof *grown);
    DkPattern *x = calloc(1, sizeof *x);
    if (grown) p->arguments = grown;
    if (!grown || !x) { free(x); free_pattern(p); dk_fail(k, DK_LIMIT, "memory"); return NULL; }
    x->kind = DK_P_PLACE;
    x->slot = slot;
    x->optional = optional;
    memmove(grown + p->count + 1, grown + p->count, p->more * sizeof *grown);
    grown[p->count++] = x;
    return p;
}

/* A term over the variables of the rule, below one binder for each. */
static DkTerm over_slots(DkKernel *k, DkTerm t, uint32_t slots) {
    for (uint32_t i = slots; t && i; --i) t = tc_binder_abstract(k->terms, dk_rule_variable(k, i-1), t);
    for (uint32_t i = 0; t && i < slots; ++i) t = dk_part(k, t, 1);
    if (!t) dk_fail(k, DK_LIMIT, "memory");
    return t;
}

static bool count_fewest(DkKernel *k, DkTerm t, uint32_t given, uint32_t *least, TcTermMemo *seen) {
    DkTag op = dk_tag(k, t);
    if (op == DK_CONST) {
        if (dk_part(k, t, 1) != k->rule_module) return true;
        uint32_t i = (uint32_t)tc_value(k->terms, dk_part(k, t, 2));
        if (given < least[i]) least[i] = given;
        return true;
    }
    if (op != DK_APP && op != DK_LAM && op != DK_PI) return true;
    uint64_t key = (uint64_t)t << 32 | given;
    if (tc_memo_get(seen, key)) return true;
    if (!tc_memo_put(seen, key, 1)) return dk_fail(k, DK_LIMIT, "memory");
    if (op == DK_APP)
        return count_fewest(k, dk_part(k, t, 1), given + 1, least, seen) && count_fewest(k, dk_part(k, t, 2), 0, least, seen);
    return (dk_part(k, t, 1) == k->nil || count_fewest(k, dk_part(k, t, 1), 0, least, seen)) &&
           count_fewest(k, dk_body(k, t), 0, least, seen);
}
bool dk_fewest(DkKernel *k, DkTerm t, uint32_t *least) {
    TcTermMemo seen = {0};
    bool good = count_fewest(k, t, 0, least, &seen);
    free(seen.slots);
    return good;
}

static bool mark(DkKernel *k, DkRule *rule, const DkTerm *values, DkTerm right) {
    uint32_t n = rule->slots + 1u, *times = calloc(n, 2 * sizeof *times), *least = malloc(n * sizeof *least);
    DkTerm *symbols = calloc(n, sizeof *symbols);
    bool *asked = calloc(n, sizeof *asked), good = times && least && symbols && asked;
    if (!good) dk_fail(k, DK_LIMIT, "memory");
    else {
        for (uint32_t i = 0; i < rule->slots; ++i) {
            for (uint32_t j = 0; rule->guards[i] && j < rule->slots; ++j)
                if (dk_has_index(k, rule->guards[i], j)) asked[rule->slots - 1 - j] = true;
        }
        for (uint32_t i = 0; i < n; ++i) least[i] = UINT32_MAX;
        good = dk_fewest(k, right, least);
        for (uint32_t i = 0; good && i < rule->slots; ++i) if (values[i]) good = dk_fewest(k, values[i], least);
        count_places(rule->left, times);
        if (rule->rest == DK_SUM_AROUND) {
            for (uint32_t i = 0; i < rule->left->count; ++i)
                if (takes_rest(rule->left->arguments[i], 0, times, asked)) rule->rest = DK_NO_REST;
            if (good && rule->rest) good = (rule->left = with_rest(k, rule->left, rule->slots, true));
            if (good && rule->rest) times[rule->slots] = 1;
        }
        if (good) {
            count_enough(rule->left, 0, times, asked, times + n, symbols);
            mark_places(rule->left, 0, times, asked, times + n, least);
        }
    }
    free(times);
    free(least);
    free(symbols);
    free(asked);
    return good;
}

/* A rule  c p --> r  for sums is there as it stands (PLAIN), and next to it
 * as the one with one more part. */
static DkRule *one_rule(DkKernel *k, const DkSymbol *s, const DkPattern *left, uint32_t slots,
                        const DkTerm *values, DkTerm right, bool plain) {
    DkRule *rule = calloc(1, sizeof *rule);
    if (!rule || !(rule->guards = calloc(slots + 1u, sizeof *rule->guards))) dk_fail(k, DK_LIMIT, "memory");
    else {
        rule->module = s->module;
        rule->name = s->name;
        rule->slots = slots;
        rule->arity = left->count;
        rule->right = over_slots(k, right, slots);
        for (uint32_t i = 0; i < slots; ++i) rule->guards[i] = values[i] ? over_slots(k, values[i], slots) : 0;
        if (s->ac && left->count == 1 && !plain) {
            DkPattern x = {.kind = DK_P_PLACE, .slot = slots}, *both[2] = {left->arguments[0], &x};
            rule->arity = 2;
            rule->rest = DK_ONE_MORE;
            rule->left = prepared(k, &(DkPattern){.kind = DK_P_CALL, .head = left->head, .count = 2, .arguments = both});
        } else {
            if (s->ac && left->count == 2) rule->rest = DK_SUM_AROUND;
            rule->left = prepared(k, left);
        }
        if (k->status == DK_ACCEPTED && mark(k, rule, values, right)) return rule;
    }
    dk_free_rules(rule);
    return NULL;
}

DkRule *dk_make_rule(DkKernel *k, const DkSymbol *s, const DkPattern *left, uint32_t slots,
                     const DkTerm *values, DkTerm right) {
    if (s->ac && !left->count) {
        dk_fail(k, DK_REFUSED, "a rule for a sum without its parts");
        return NULL;
    }
    DkRule *rule = one_rule(k, s, left, slots, values, right, true);
    if (rule && s->ac && left->count == 1 && !(rule->next = one_rule(k, s, left, slots, values, right, false))) {
        dk_free_rules(rule);
        return NULL;
    }
    return rule;
}

void dk_compute_anew(DkKernel *k) {
    DkKnown *both[] = {&k->known, &k->other};
    for (int i = 0; i < 2; ++i) {
        tc_stamped_memo_clear(&both[i]->weak);
        tc_stamped_memo_clear(&both[i]->normal);
        tc_stamped_memo_clear(&both[i]->compared);
    }
    dk_forget_results(k);
    k->strict = k->compete = false;
}

/* What was computed before may compute further now. The types stay right. */
bool dk_add_rule(DkKernel *k, DkRule *rule) {
    uint32_t i = tc_memo_get(&k->named, (uint64_t)rule->module << 32 | rule->name), column = 0;
    if (!i) return dk_fail(k, DK_REFUSED, "an unknown name");
    DkSymbol *s = &k->symbols[i-1];
    if (k->profile.first_root && !rule->arity && s->rules && !s->rules->arity) { dk_free_rules(rule); return true; }
    if (k->rule_count == k->rule_room) {
        uint32_t room = k->rule_room ? 2 * k->rule_room : 256;
        DkRule **grown = realloc(k->numbered, room * sizeof *grown);
        if (!grown) return dk_fail(k, DK_LIMIT, "memory");
        k->numbered = grown;
        k->rule_room = room;
    }
    while (rule->left->kind == DK_P_CALL && column < rule->arity && !asked_head(rule->left->arguments[column])) ++column;
    if (rule->left->kind != DK_P_CALL || column == rule->arity || (s->rules && s->column != column + 1)) s->mixed = true;
    if (!s->mixed) {
        uint64_t key = rule_key(k, s, asked_head(rule->left->arguments[column]));
        uint32_t last = tc_memo_get(&k->last_rule, key), number = k->rule_count + 1;
        if ((!last && !tc_memo_put(&k->first_rule, key, number)) || !tc_memo_put(&k->last_rule, key, number))
            return dk_fail(k, DK_LIMIT, "memory");
        if (last) k->numbered[last-1]->alike = rule;
        s->column = column + 1;
    }
    k->numbered[k->rule_count++] = rule;
    if (s->last) s->last->next = rule;
    else s->rules = rule;
    s->last = rule;
    if (k->overlap == DK_NO_OVERLAP) k->overlap = DK_NOT_ASKED;
    dk_compute_anew(k);
    return true;
}
