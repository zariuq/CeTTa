/* Whether a rewrite rule keeps types.
 *
 * A rule [x, y] l --> r may be used only if r has the type of l wherever l
 * has a type at all. The left side is read first. Its variables get the
 * types that their places ask for, and where two types meet they are the
 * same. These are facts, and each is taken apart as far as it goes: an
 * injective constant has equal arguments where its calls are equal, and a
 * variable is what it equals. Then r is checked like any other term. */
#include "native/dedukti/dk_kernel.h"

#include <stdlib.h>
#include <string.h>

typedef struct {
    DkPattern *place;               /* a stands at this place and has the type b. Otherwise they are the same */
    DkTerm context, a, b;
    uint32_t depth;
} Fact;

typedef struct {
    DkKernel *k;
    Fact *facts, *waiting;
    size_t count, room, waits, wait_room;
} Check;

/* No term of this form has a type, so the rule never fires. */
static bool never(Check *c) {
    return !c->k->profile.typed_left || dk_fail(c->k, DK_REFUSED, "the left side of a rule can have no type");
}

static bool keep(Check *c, Fact **list, size_t *count, size_t *room, Fact fact) {
    if (*count == *room) {
        size_t n = *room ? 2 * *room : 32;
        Fact *grown = realloc(*list, n * sizeof *grown);
        if (!grown) return dk_fail(c->k, DK_LIMIT, "memory");
        *list = grown;
        *room = n;
    }
    (*list)[(*count)++] = fact;
    return true;
}
static bool fact(Check *c, DkPattern *place, DkTerm context, uint32_t depth, DkTerm a, DkTerm b) {
    return a && b && keep(c, &c->facts, &c->count, &c->room, (Fact){place, context, a, b, depth});
}

static bool occurs(DkKernel *k, DkTerm t, DkTerm constant, TcTermMemo *seen) {
    DkTag op = dk_tag(k, t);
    if (t == constant) return true;
    if (op != DK_APP && op != DK_LAM && op != DK_PI) return false;
    if (tc_memo_get(seen, t)) return false;
    if (!tc_memo_put(seen, t, 1)) return !dk_fail(k, DK_LIMIT, "memory");
    return (dk_part(k, t, 1) != k->nil && occurs(k, dk_part(k, t, 1), constant, seen)) ||
           occurs(k, op == DK_APP ? dk_part(k, t, 2) : dk_body(k, t), constant, seen);
}
static bool mentions(DkKernel *k, DkTerm t, DkTerm constant) {
    TcTermMemo seen = {0};
    bool yes = occurs(k, t, constant, &seen);
    free(seen.slots);
    return yes;
}

/* The type mentions a place {t}, and t mentions the variable. */
static bool in_circle(DkKernel *k, DkTerm type, DkTerm variable) {
    for (uint32_t i = 0; i < k->variable_count; ++i)
        if (k->guards[i] && mentions(k, k->guards[i], variable) && mentions(k, type, dk_rule_variable(k, i))) return true;
    return false;
}

static bool closed(DkKernel *k, DkTerm t) {
    uint32_t range = 0, slots = 0;
    return tc_loose_indices(k->terms, t, &range, &slots) && !range;
}

static DkTerm typed(Check *c, DkPattern *p, DkTerm context, uint32_t depth, DkTerm *type);

/* The pattern as a term, for a type that is wanted. */
static DkTerm suited(Check *c, DkPattern *p, DkTerm context, uint32_t depth, DkTerm wanted) {
    DkKernel *k = c->k;
    if (!wanted || !dk_tick(k)) return 0;
    if (p->kind == DK_P_CALL) {
        DkTerm type, t = typed(c, p, context, depth, &type);
        return t && fact(c, NULL, context, depth, type, wanted) ? t : 0;
    }
    if (p->kind == DK_P_FUNCTION) {
        DkTerm product = dk_product(k, wanted);
        if (!product) {
            dk_fail(k, DK_REFUSED, "a function stands in a pattern where none is expected");
            return 0;
        }
        DkTerm domain = dk_part(k, product, 1);
        DkTerm body = suited(c, p->arguments[0], dk_extend(k, context, domain), depth + 1, dk_body(k, product));
        return body ? dk_lam(k, domain, body) : 0;
    }
    DkTerm t = dk_rule_variable(k, p->slot);
    if (k->profile.checked_guards && p->kind == DK_P_PLACE && in_circle(k, wanted, t)) {
        dk_fail(k, DK_REFUSED, "the type of a variable depends on a place {t}, where t has the variable");
        return 0;
    }
    for (uint32_t i = 0; t && i < p->count; ++i) t = dk_app(k, t, dk_var(k, p->bound[i]));
    return t && fact(c, p, context, depth, t, wanted) ? t : 0;
}

static DkTerm typed(Check *c, DkPattern *p, DkTerm context, uint32_t depth, DkTerm *type) {
    DkKernel *k = c->k;
    DkTerm t = p->head;
    *type = dk_tag(k, t) == DK_VAR ? dk_type_of_variable(k, context, dk_index(k, t)) : dk_infer(k, k->nil, &t);
    for (uint32_t i = 0; *type && t && i < p->count; ++i) {
        DkTerm product = dk_product(k, *type);
        if (!product) {
            dk_fail(k, DK_REFUSED, "something that is no function gets an argument in a pattern");
            return 0;
        }
        DkTerm a = suited(c, p->arguments[i], context, depth, dk_part(k, product, 1));
        if (!a) return 0;
        t = dk_app(k, t, a);
        *type = dk_instantiate(k, dk_body(k, product), &a, 1);
    }
    return *type ? t : 0;
}

/* Room for the indices of bound variables. */
typedef struct { uint32_t few[32], *at; size_t room; } Bound;

static bool make_room(DkKernel *k, Bound *b, size_t n) {
    if (!b->at) { b->at = b->few; b->room = sizeof b->few / sizeof *b->few; }
    if (n <= b->room) return true;
    uint32_t *more = malloc(n * sizeof *more);
    if (!more) return dk_fail(k, DK_LIMIT, "memory");
    if (b->at != b->few) free(b->at);
    b->at = more;
    b->room = n;
    return true;
}

static void leave_room(Bound *b) { if (b->at != b->few) free(b->at); }

static int by_index(const void *a, const void *b) {
    uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b;
    return (x > y) - (x < y);
}

/* A variable of the rule at different bound variables, where it has no value
 * yet. It can have one for more arguments. */
static DkSymbol *place(DkKernel *k, DkTerm t, uint32_t depth, Bound *bound, uint32_t *count) {
    DkTerm head = dk_head(k, t, count);
    if (dk_tag(k, head) != DK_CONST || dk_part(k, head, 1) != k->rule_module) return NULL;
    DkSymbol *s = &k->variables[tc_value(k->terms, dk_part(k, head, 2))];
    if ((s->value && *count >= s->needs) || *count > depth || !make_room(k, bound, *count)) return NULL;
    for (uint32_t i = *count; i; --i, t = dk_part(k, t, 1)) {
        DkTerm x = dk_part(k, t, 2);
        if (dk_tag(k, x) != DK_VAR || (bound->at[i-1] = dk_index(k, x)) >= depth) return NULL;
    }
    Bound sorted = {0};
    bool different = make_room(k, &sorted, *count);
    if (different && *count) {
        memcpy(sorted.at, bound->at, *count * sizeof *sorted.at);
        qsort(sorted.at, *count, sizeof *sorted.at, by_index);
        for (uint32_t i = 1; different && i < *count; ++i) different = sorted.at[i-1] != sorted.at[i];
    }
    if (sorted.at) leave_room(&sorted);
    return different ? s : NULL;
}

/* The product over the bound variables, in the order of the arguments. */
static DkTerm type_over(DkKernel *k, DkTerm context, DkTerm type, uint32_t depth, const uint32_t *bound, uint32_t count) {
    DkTerm body = type;
    for (uint32_t round = 0; round < 2; ++round, body = dk_normal(k, type)) {
        DkTerm f = dk_function_of(k, body, depth, bound, count);
        for (uint32_t i = 0; f && i < count; ++i) f = dk_body(k, f);
        for (uint32_t i = count; f && i; --i) {
            DkTerm domain = dk_type_of_variable(k, context, bound[i-1]);
            DkTerm g = domain ? dk_value_of(k, domain, depth, bound, i-1) : 0;
            for (uint32_t j = 0; g && j < i-1; ++j) g = dk_body(k, g);
            f = g ? dk_pi(k, g, f) : 0;
        }
        if (f || k->status != DK_ACCEPTED) return f;
    }
    return 0;
}

static bool rigid(DkKernel *k, DkTerm t) {
    uint32_t n;
    DkTerm head = dk_head(k, t, &n);
    if (dk_tag(k, head) == DK_VAR) return true;
    if (dk_tag(k, head) != DK_CONST) return false;
    const DkSymbol *s = dk_find(k, dk_part(k, head, 1), dk_part(k, head, 2));
    return s && s->standing != DK_DEFINABLE;
}
static bool computes(DkKernel *k, DkTerm t) {
    uint32_t n;
    return dk_tag(k, dk_head(k, t, &n)) == DK_CONST && !rigid(k, t);
}

/* Whether a term in normal form keeps a part that cannot stand in the value
 * of a variable, however the other variables are chosen: the VARIABLE
 * itself, or one of the DEPTH bound ones that it is not applied to. */
static bool keeps(DkKernel *k, DkTerm t, DkTerm variable, uint32_t inner, uint32_t depth, const uint32_t *bound, uint32_t count) {
    DkTag op = dk_tag(k, t);
    if (t == variable) return true;
    if (!dk_tick(k)) return false;
    if (op == DK_VAR) {
        uint32_t i = dk_index(k, t);
        if (i < inner || i - inner >= depth) return false;
        for (uint32_t j = 0; j < count; ++j) if (bound[j] == i - inner) return false;
        return true;
    }
    if (op == DK_LAM || op == DK_PI)
        return keeps(k, dk_part(k, t, 1), variable, inner, depth, bound, count) ||
               keeps(k, dk_body(k, t), variable, inner + 1, depth, bound, count);
    if (op != DK_APP || !rigid(k, t)) return false;
    for (; dk_tag(k, t) == DK_APP; t = dk_part(k, t, 1))
        if (keeps(k, dk_part(k, t, 2), variable, inner, depth, bound, count)) return true;
    return keeps(k, t, variable, inner, depth, bound, count);
}

/* One of the bound variables cannot disappear from B, and A does not have it. */
static bool misses(DkKernel *k, DkTerm a, DkTerm b, uint32_t depth) {
    Bound others = {0};
    bool missing = false;
    if (!make_room(k, &others, depth)) return false;
    for (uint32_t i = 0; !missing && i < depth; ++i) {
        if (dk_has_index(k, a, i)) continue;
        uint32_t n = 0;
        for (uint32_t j = 0; j < depth; ++j) if (j != i) others.at[n++] = j;
        missing = keeps(k, b, 0, 0, depth, others.at, n);
    }
    leave_room(&others);
    return missing;
}

/* If V is a variable of the rule that can have W for its value, it gets it.
 * Says 1 then, 0 if V is none, and -1 if the equation cannot hold. */
static int give_value(Check *c, const Fact *f, DkTerm v, DkTerm w, Bound *bound) {
    DkKernel *k = c->k;
    uint32_t m, n;
    DkSymbol *s = place(k, v, f->depth, bound, &n);
    if (!s) return k->status == DK_ACCEPTED ? 0 : -1;
    /* The normal form has the values of the other variables in it. So no
     * variable gets a value that leads back to itself. */
    DkTerm normal = dk_normal(k, w), head = dk_head(k, v, &m);
    DkTerm value = normal && !mentions(k, normal, head) ? dk_function_of(k, normal, f->depth, bound->at, n) : 0;
    if (k->status != DK_ACCEPTED) return -1;
    if (!value && dk_head(k, normal, &m) != head && keeps(k, normal, head, 0, f->depth, bound->at, n) && !never(c)) return -1;
    if (!value) return 0;
    /* Without eta the equation says nothing of the variable with fewer
     * arguments. What was known of it with more of them has to agree. */
    DkTerm known = s->value, before = known;
    uint32_t more = s->needs;
    s->value = value;
    s->needs = k->profile.eta ? 0 : n;
    dk_compute_anew(k);
    if (known) {
        DkTerm call = value, inner = k->nil;
        for (uint32_t i = 0; known && i < more; ++i) known = dk_body(k, known);
        for (uint32_t i = more; call && i; --i) call = dk_app(k, call, dk_var(k, i-1));
        for (uint32_t i = 0; inner && i < more; ++i) inner = dk_extend(k, inner, k->type);
        if (!before || !fact(c, NULL, inner, more, call, known)) return -1;
    }
    /* What waited can go on now. */
    while (c->waits) if (!keep(c, &c->facts, &c->count, &c->room, c->waiting[--c->waits])) return -1;
    return 1;
}

/* Takes one equation apart. New facts go behind the others and come next. */
static bool split(Check *c, Fact f) {
    DkKernel *k = c->k;
    DkTerm x = dk_weak(k, f.a), y = dk_weak(k, f.b);
    if (!x || !y) return false;
    if (x == y) return true;
    Bound bound = {0};
    int given = give_value(c, &f, x, y, &bound);
    if (!given) given = give_value(c, &f, y, x, &bound);
    leave_room(&bound);
    if (given) return given > 0;
    uint32_t m, n;
    DkTag op = dk_tag(k, x), other = dk_tag(k, y);
    if (op == DK_TYPE || op == DK_KIND || other == DK_TYPE || other == DK_KIND) return never(c);
    if (op == other && (op == DK_PI || op == DK_LAM)) {
        DkTerm inner = dk_extend(k, f.context, dk_part(k, x, 1));
        return inner && fact(c, NULL, inner, f.depth + 1, dk_body(k, x), dk_body(k, y)) &&
               (op == DK_LAM || fact(c, NULL, f.context, f.depth, dk_part(k, x, 1), dk_part(k, y, 1)));
    }
    if (rigid(k, x) && rigid(k, y)) {
        if (dk_head(k, x, &m) != dk_head(k, y, &n) || m != n) return never(c);
        for (; m; --m, x = dk_part(k, x, 1), y = dk_part(k, y, 1))
            if (!fact(c, NULL, f.context, f.depth, dk_part(k, x, 2), dk_part(k, y, 2))) return false;
        return true;
    }
    if (!computes(k, x) && !computes(k, y)) return never(c);
    if (k->profile.typed_left && f.depth) {
        DkTerm a = dk_normal(k, x), b = dk_normal(k, y);
        if (!a || !b) return false;
        if (misses(k, a, b, f.depth) || misses(k, b, a, f.depth)) return never(c);
    }
    f.a = computes(k, x) ? x : y;
    f.b = f.a == x ? y : x;
    return keep(c, &c->waiting, &c->waits, &c->wait_room, f);
}

static bool solve(Check *c) {
    DkKernel *k = c->k;
    /* They are used in the order of the pattern, so the first one goes last. */
    for (size_t i = 0, j = c->count; i + 1 < j; ++i) { Fact f = c->facts[i]; c->facts[i] = c->facts[--j]; c->facts[j] = f; }
    while (c->count) {
        Fact f = c->facts[--c->count];
        if (!f.place) { if (!split(c, f)) return false; continue; }
        uint32_t n;
        DkTerm head = dk_head(k, f.a, &n), t = f.a;
        Bound bound = {0};
        if (!make_room(k, &bound, n)) return false;
        for (uint32_t i = n; i; --i, t = dk_part(k, t, 1)) bound.at[i-1] = dk_index(k, dk_part(k, t, 2));
        DkTerm type = type_over(k, f.context, f.b, f.depth, bound.at, n);
        leave_room(&bound);
        if (k->status != DK_ACCEPTED) return false;
        if (!type) continue;
        f.place->typed = true;
        DkSymbol *s = &k->variables[tc_value(k->terms, dk_part(k, head, 2))];
        if (!s->type) s->type = type;
        else if (!fact(c, NULL, k->nil, 0, s->type, type)) return false;
    }
    /* What still waits is taken as it stands: the call becomes the other side.
     * Both are what the facts before have made of them. So no fact leads back. */
    dk_compute_anew(k);
    for (size_t i = 0; i < c->waits; ++i) {
        DkTerm a = dk_normal(k, c->waiting[i].a), b = dk_normal(k, c->waiting[i].b);
        if (!a || !b) return false;
        if (dk_same(k, a, b)) continue;
        if (!computes(k, a) || mentions(k, b, a)) { DkTerm other = a; a = b; b = other; }
        if (!computes(k, a) || mentions(k, b, a) || !closed(k, a) || !closed(k, b)) continue;
        if (!tc_memo_put(&k->facts, a, b)) return dk_fail(k, DK_LIMIT, "memory");
        dk_compute_anew(k);
    }
    return k->status == DK_ACCEPTED;
}

static void places(const DkPattern *p, bool *seen) {
    if (p->kind == DK_P_PLACE || p->kind == DK_P_GUARD) seen[p->slot] = true;
    for (uint32_t i = 0; p->arguments && i < p->count; ++i) places(p->arguments[i], seen);
}

static bool keeps_types(Check *c, DkPattern *left, uint32_t slots, const DkTerm *types, DkTerm *right) {
    DkKernel *k = c->k;
    DkTerm type;
    if (!typed(c, left, k->nil, 0, &type) || !solve(c)) return false;
    for (uint32_t i = 0; i < slots; ++i) {
        if (!types[i]) continue;
        if (!k->variables[i].type) return dk_fail(k, DK_REFUSED, "the type of a variable of the rule stays open");
        if (!dk_equal(k, k->variables[i].type, types[i]))
            return dk_fail(k, DK_REFUSED, "a variable of the rule has another type than the file says");
    }
    return dk_has_type(k, k->nil, right, type);
}

DkRule *dk_check_rule(DkKernel *k, DkPattern *left, uint32_t slots, const DkTerm *types,
                      const DkTerm *values, DkTerm right) {
    const DkSymbol *s = dk_find(k, dk_part(k, left->head, 1), dk_part(k, left->head, 2));
    if (!s || s->standing == DK_STATIC) {
        dk_fail(k, DK_REFUSED, "a rule for a constant that is not declared to compute");
        return NULL;
    }
    DkSymbol *variables = calloc(slots + 1u, sizeof *variables);
    bool *seen = calloc(slots + 1u, sizeof *seen);
    DkRule *rule = NULL;
    if (!variables || !seen) dk_fail(k, DK_LIMIT, "memory");
    else {
        k->guards = values;
        /* Nothing that holds only for these variables may stay known. */
        DkKnown before = k->known, other = k->other;
        k->known = k->other = (DkKnown){0};
        k->variables = variables;
        k->variable_count = slots;
        for (uint32_t i = 0; i < slots; ++i)
            variables[i] = (DkSymbol){.module = k->rule_module, .standing = DK_DEFINABLE, .value = values[i]};
        Check c = {.k = k};
        places(left, seen);
        for (uint32_t i = 0; i < slots; ++i) {
            if (seen[i]) continue;
            bool used = mentions(k, right, dk_rule_variable(k, i));
            for (uint32_t j = 0; !used && j < slots; ++j) used = values[j] && mentions(k, values[j], dk_rule_variable(k, i));
            if (used) dk_fail(k, DK_REFUSED, "a variable of the rule does not stand on its left side");
        }
        if (k->status == DK_ACCEPTED && !keeps_types(&c, left, slots, types, &right))
            dk_fail(k, DK_REFUSED, "a rule that does not keep types");
        free(c.facts);
        free(c.waiting);
        free(k->facts.slots);
        k->facts = (TcTermMemo){0};
        k->variables = NULL;
        k->guards = NULL;
        k->variable_count = 0;
        dk_forget(&k->known);
        dk_forget(&k->other);
        k->known = before;
        k->other = other;
        if (k->status == DK_ACCEPTED) rule = dk_make_rule(k, s, left, slots, values, right);
    }
    free(variables);
    free(seen);
    return rule;
}
