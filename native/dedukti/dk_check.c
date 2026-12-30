/* The five typing rules of Dedukti, and how terms compute and compare. */
#include "native/dedukti/dk_kernel.h"
#include "native/tcalc/tcalc_memory.h"

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { BATCH = 16 };

bool dk_fail(DkKernel *k, DkStatus status, const char *format, ...) {
    if (k->status == DK_ACCEPTED) {
        va_list args;
        va_start(args, format);
        (void)vsnprintf(k->why, sizeof k->why, format, args);
        va_end(args);
        k->status = status;
    }
    return false;
}

static DkTerm made(DkKernel *k, DkTerm t) {
    if (!t) dk_fail(k, DK_LIMIT, "memory");
    return t;
}

#define NODE(k, op, ...) made(k, tc_expression((k)->terms, (const DkTerm[]){op, __VA_ARGS__}, \
    1u + (uint32_t)(sizeof((const DkTerm[]){__VA_ARGS__}) / sizeof(DkTerm))))

/* The first item of a node is its tag, which is the number of its label. */
DkTerm dk_var(DkKernel *k, uint32_t index) { return NODE(k, DK_VAR, tc_integer(k->terms, index)); }
DkTerm dk_const(DkKernel *k, DkTerm module, DkTerm name) { return NODE(k, DK_CONST, module, name); }
DkTerm dk_app(DkKernel *k, DkTerm f, DkTerm x) { return f && x ? NODE(k, DK_APP, f, x) : 0; }
static DkTerm binder(DkKernel *k, DkTag op, DkTerm domain, DkTerm body) {
    if (!domain || !body) return 0;
    DkTerm closed = made(k, tc_binding_form(k->terms, TC_BINDER_LAMBDA, &body, 1));
    return closed ? NODE(k, op, domain, closed) : 0;
}
DkTerm dk_lam(DkKernel *k, DkTerm domain, DkTerm body) {
    return binder(k, DK_LAM, domain ? domain : k->nil, body);
}
DkTerm dk_pi(DkKernel *k, DkTerm domain, DkTerm body) { return binder(k, DK_PI, domain, body); }
DkTerm dk_extend(DkKernel *k, DkTerm context, DkTerm type) {
    return context && type ? NODE(k, DK_SCOPE, context, type) : 0;
}

bool dk_open(DkKernel *k, uint64_t limit) {
    static const char *const labels[DK_TAGS] = {
        "", "", "dk:Type", "dk:Kind", "dk:const", "dk:app", "dk:lam", "dk:pi", "dk:scope"};
    *k = (DkKernel){.limit = limit};
    tc_memory_reserve();
    k->terms = tc_terms_new();
    if (!k->terms || !(k->binder = tc_binder_new(k->terms))) return dk_fail(k, DK_LIMIT, "memory");
    for (unsigned i = 1; i < DK_TAGS; ++i)
        if ((i == DK_VAR ? tc_binding(k->terms, TC_BINDER_INDEX) : tc_string(k->terms, labels[i], strlen(labels[i]))) != i)
            return dk_fail(k, DK_LIMIT, "memory");
    k->nil = made(k, tc_expression(k->terms, NULL, 0));
    k->rule_module = made(k, tc_string(k->terms, "dk:rule", 7));
    k->type = made(k, tc_expression(k->terms, &(DkTerm){DK_TYPE}, 1));
    k->kind = made(k, tc_expression(k->terms, &(DkTerm){DK_KIND}, 1));
    return k->status == DK_ACCEPTED;
}

void dk_close(DkKernel *k) {
    tc_binder_free(k->binder);
    tc_terms_free(k->terms);
    for (uint32_t i = 0; i < k->count; ++i) dk_free_rules(k->symbols[i].rules);
    free(k->symbols);
    free(k->named.slots);
    dk_forget(&k->known);
    dk_forget(&k->other);
    free(k->choices);
    free(k->numbered);
    free(k->first_rule.slots);
    free(k->last_rule.slots);
    free(k->facts.slots);
    free(k->stack);
    *k = (DkKernel){0};
}

void dk_forget(DkKnown *known) {
    tc_stamped_memo_free(&known->weak);
    tc_stamped_memo_free(&known->normal);
    tc_stamped_memo_free(&known->compared);
    free(known->inferred.slots);
    free(known->completed.slots);
    *known = (DkKnown){0};
}

static uint64_t pair(uint32_t a, uint32_t b) { return (uint64_t)a << 32 | b; }

static bool remember(DkKernel *k, TcStampedMemo *memo, uint64_t key, uint32_t value) {
    return tc_stamped_memo_put(memo, key, value) || dk_fail(k, DK_LIMIT, "memory");
}

/* One unit of work. A term can nest far deeper than a stack reaches. */
bool dk_tick(DkKernel *k) {
    if (k->status != DK_ACCEPTED) return false;
    if (k->work >= k->limit) return dk_fail(k, DK_LIMIT, "work");
    ++k->work;
    uintptr_t here = (uintptr_t)__builtin_frame_address(0);
    size_t used = here < k->anchor ? k->anchor - here : here - k->anchor;
    return !k->depth || used < k->depth || dk_fail(k, DK_LIMIT, "depth");
}

bool dk_push(DkKernel *k, DkTerm t) {
    if (k->top == k->stack_room) {
        size_t room = k->stack_room ? 2 * k->stack_room : 1024;
        DkTerm *grown = realloc(k->stack, room * sizeof *grown);
        if (!grown) return dk_fail(k, DK_LIMIT, "memory");
        k->stack = grown;
        k->stack_room = room;
    }
    k->stack[k->top++] = t;
    return true;
}

const DkSymbol *dk_find(const DkKernel *k, DkTerm module, DkTerm name) {
    if (module == k->rule_module && module) {
        uint32_t i = (uint32_t)tc_value(k->terms, name);
        return i < k->variable_count ? &k->variables[i] : NULL;
    }
    uint32_t i = tc_memo_get(&k->named, pair(module, name));
    return i ? &k->symbols[i-1] : NULL;
}
static const DkSymbol *symbol_of(const DkKernel *k, DkTerm constant) {
    return dk_find(k, dk_part(k, constant, 1), dk_part(k, constant, 2));
}

DkTerm dk_instantiate(DkKernel *k, DkTerm body, const DkTerm *args, uint32_t n) {
    return n && body ? made(k, tc_binder_instantiate(k->binder, body, args, n)) : body;
}

DkTerm dk_shift(DkKernel *k, DkTerm t, uint32_t count) {
    return count ? made(k, tc_binder_shift(k->binder, t, count)) : t;
}

/* A fact of the rule that is being checked: this very call is something
 * else. Its arguments are compared in normal form. */
static DkTerm by_facts(DkKernel *k, const DkSymbol *symbol, DkTerm head, size_t base) {
    DkTerm call = head;
    size_t i = k->top;
    if (symbol->ac && i - base >= 2) {
        call = dk_normal_sum(k, symbol, k->stack[i-1], k->stack[i-2]);
        i -= 2;
    }
    for (; call && i > base; --i) call = dk_app(k, call, dk_normal(k, k->stack[i-1]));
    DkTerm becomes = call ? tc_memo_get(&k->facts, call) : 0;
    if (becomes) k->top = base;
    return becomes;
}

DkTerm dk_normal(DkKernel *k, DkTerm t) {
    if (!t || !dk_tick(k)) return 0;
    DkTerm known = tc_stamped_memo_get(&k->known.normal, t);
    if (known) return known;
    const uint32_t choices = k->choice_at;
    DkTerm w = dk_weak(k, t), n = 0;
    DkTag op = dk_tag(k, w);
    if (op == DK_APP) {
        uint32_t count;
        size_t base = k->top;
        n = dk_head(k, w, &count);
        for (DkTerm at = w; dk_tag(k, at) == DK_APP; at = dk_part(k, at, 1))
            if (!dk_push(k, dk_part(k, at, 2))) return 0;
        const DkSymbol *s = dk_tag(k, n) == DK_CONST ? symbol_of(k, n) : NULL;
        if (s && s->ac && count >= 2) {
            n = dk_normal_sum(k, s, k->stack[k->top-1], k->stack[k->top-2]);
            k->top -= 2;
        }
        while (n && k->top > base) n = dk_app(k, n, dk_normal(k, k->stack[--k->top]));
        k->top = base;
    } else if (op == DK_LAM || op == DK_PI) {
        DkTerm domain = dk_part(k, w, 1);
        if (domain != k->nil) domain = dk_normal(k, domain);
        DkTerm body = domain ? dk_normal(k, dk_body(k, w)) : 0;
        n = !body ? 0 : op == DK_PI ? dk_pi(k, domain, body) : dk_lam(k, domain, body);
    } else n = w;
    return n && (k->choice_at != choices || remember(k, &k->known.normal, t, n)) ? n : 0;
}

/* The arguments of the call wait on the stack, the first one on top. */
DkTerm dk_weak(DkKernel *k, DkTerm t) {
    DkTag op = dk_tag(k, t);
    if (op != DK_APP && op != DK_CONST) return t;
    DkTerm known = tc_stamped_memo_get(&k->known.weak, t);
    if (known) return known;
    const uint32_t choices = k->choice_at;
    size_t base = k->top;
    DkTerm head = t;
    while (head && dk_tick(k)) {
        while ((op = dk_tag(k, head)) == DK_APP) {
            if (!dk_push(k, dk_part(k, head, 2))) break;
            head = dk_part(k, head, 1);
        }
        if (op == DK_LAM && k->top > base) {
            DkTerm args[BATCH];
            uint32_t n = 0;
            for (; n < BATCH && k->top > base && dk_tag(k, head) == DK_LAM; ++n) {
                args[n] = k->stack[--k->top];
                head = dk_body(k, head);
            }
            head = dk_instantiate(k, head, args, n);
            continue;
        }
        const DkSymbol *s = op == DK_CONST ? symbol_of(k, head) : NULL;
        if (!s) break;
        if (s->value && k->top - base >= s->needs) { head = s->value; continue; }
        DkTerm next = s->rules || s->unit ? dk_fire(k, s, base) : 0;
        if (!next && k->facts.used) next = by_facts(k, s, head, base);
        if (!next) break;
        head = next;
    }
    while (k->status == DK_ACCEPTED && k->top > base) head = dk_app(k, head, k->stack[--k->top]);
    k->top = base;
    if (k->status != DK_ACCEPTED || !head) return 0;
    if (k->choice_at != choices) return head;   /* another choice can lead elsewhere */
    if (!remember(k, &k->known.weak, t, head)) return 0;
    if (head != t && dk_tag(k, head) == DK_APP && !remember(k, &k->known.weak, head, head)) return 0;
    return head;
}

DkTerm dk_step(DkKernel *k, DkTerm t) {
    size_t base = k->top;
    DkTerm head = t, next = 0;
    for (; dk_tag(k, head) == DK_APP; head = dk_part(k, head, 1)) if (!dk_push(k, dk_part(k, head, 2))) return 0;
    if (dk_tag(k, head) == DK_LAM && k->top > base) {
        DkTerm argument = k->stack[--k->top];
        next = dk_instantiate(k, dk_body(k, head), &argument, 1);
    } else if (dk_tag(k, head) == DK_CONST) {
        const DkSymbol *s = symbol_of(k, head);
        next = !s ? 0 : s->value ? s->value : s->rules || s->unit ? dk_fire(k, s, base) : 0;
    }
    while (next && k->top > base) next = dk_app(k, next, k->stack[--k->top]);
    k->top = base;
    return k->status != DK_ACCEPTED ? 0 : next ? next : t;
}

DkTerm dk_head(const DkKernel *k, DkTerm t, uint32_t *n) {
    for (*n = 0; dk_tag(k, t) == DK_APP; ++*n) t = dk_part(k, t, 1);
    return t;
}

static const DkSymbol *symbol_for_sums(const DkKernel *k, DkTerm head) {
    const DkSymbol *s = dk_tag(k, head) == DK_CONST ? symbol_of(k, head) : NULL;
    return s && s->ac ? s : NULL;
}

/* Calls of one function, argument by argument, the last one first. */
static bool same_arguments(DkKernel *k, DkTerm a, DkTerm b) {
    for (; a != b; a = dk_part(k, a, 1), b = dk_part(k, b, 1))
        if (dk_tag(k, a) != DK_APP || dk_tag(k, b) != DK_APP ||
            !dk_same(k, dk_part(k, a, 2), dk_part(k, b, 2))) return false;
    return true;
}

bool dk_same(DkKernel *k, DkTerm a, DkTerm b) {
    if (!a || !b) return false;
    if (a == b) return true;
    uint64_t key = a < b ? pair(a, b) : pair(b, a);
    uint32_t known = tc_stamped_memo_get(&k->known.compared, key);
    if (known) return known == DK_SAME;
    if (!dk_tick(k)) return false;
    const uint32_t choices = k->choice_at;
    uint32_t m, n;
    DkTerm f = dk_head(k, a, &m), g = dk_head(k, b, &n);
    /* Equal arguments make equal calls, however much the function would
     * compute. Unequal ones say nothing about a function that computes. */
    const DkSymbol *sums = f == g && m == n && m >= 2 ? symbol_for_sums(k, f) : NULL;
    bool yes = f == g && m == n && dk_tag(k, f) == DK_CONST && !sums && same_arguments(k, a, b);
    if (!yes && k->status == DK_ACCEPTED) {
        DkTerm x = dk_weak(k, a), y = dk_weak(k, b);
        if (!x || !y) return false;
        DkTag op = dk_tag(k, x);
        if (x == y) yes = true;
        else if (op != dk_tag(k, y)) {
            /* The function f is x => f x. */
            DkTerm function = op == DK_LAM ? x : y, other = op == DK_LAM ? y : x;
            DkTag o = dk_tag(k, other);
            yes = k->profile.eta && dk_tag(k, function) == DK_LAM && (o == DK_APP || o == DK_CONST || o == DK_VAR) &&
                  dk_same(k, dk_body(k, function), dk_app(k, dk_shift(k, other, 1), dk_var(k, 0)));
        }
        else if (op == DK_LAM) {
            /* Functions of different types can look the same without this. */
            DkTerm p = dk_part(k, x, 1), q = dk_part(k, y, 1);
            yes = (p == k->nil || q == k->nil || dk_same(k, p, q)) && dk_same(k, dk_body(k, x), dk_body(k, y));
        }
        else if (op == DK_PI)
            yes = dk_same(k, dk_part(k, x, 1), dk_part(k, y, 1)) && dk_same(k, dk_body(k, x), dk_body(k, y));
        else if (op == DK_APP && (sums || x != a || y != b || f != g || m != n || dk_tag(k, f) != DK_CONST)) {
            yes = (f = dk_head(k, x, &m)) == dk_head(k, y, &n) && m == n;
            if (yes && m >= 2 && (sums = symbol_for_sums(k, f))) {
                for (; yes && m > 2; --m, x = dk_part(k, x, 1), y = dk_part(k, y, 1))
                    yes = dk_same(k, dk_part(k, x, 2), dk_part(k, y, 2));
                yes = yes && dk_same_sum(k, sums, x, y);
            } else yes = yes && same_arguments(k, x, y);
        }
    }
    if (k->status != DK_ACCEPTED) return false;
    return (!yes && k->choice_at != choices) || remember(k, &k->known.compared, key, yes ? DK_SAME : DK_APART) ? yes : false;
}

/* ---- Rules that contradict each other ---- */

static void change_way(DkKernel *k) {
    DkKnown known = k->known;
    k->known = k->other;
    k->other = known;
    k->every_way = !k->every_way;
}
bool dk_same_by_first(DkKernel *k, DkTerm a, DkTerm b) {
    if (!k->every_way) return dk_same(k, a, b);
    change_way(k);
    bool yes = dk_same(k, a, b);
    change_way(k);
    return yes;
}

uint32_t dk_choose(DkKernel *k, uint32_t of) {
    if (k->choice_at == k->choice_count) {
        if (k->choice_count == k->choice_room) {
            uint32_t room = k->choice_room ? 2 * k->choice_room : 64;
            struct DkChoice *grown = realloc(k->choices, room * sizeof *grown);
            if (!grown) { dk_fail(k, DK_LIMIT, "memory"); return 0; }
            k->choices = grown;
            k->choice_room = room;
        }
        k->choices[k->choice_count++] = (struct DkChoice){0, of};
    }
    return k->choices[k->choice_at++].taken;
}

/* Tries the results of all rules that fit, until the two terms are the same,
 * or without B until the first one is a product. There can be too many ways,
 * and one of them can compute without end. */
static DkTerm in_some_way(DkKernel *k, DkTerm a, DkTerm b) {
    enum { SEARCH = 1 << 24 };
    if (k->status != DK_ACCEPTED || k->every_way || !dk_rules_overlap(k)) return 0;
    const uint64_t limit = k->limit;
    const bool bounded = limit - k->work > SEARCH;
    if (bounded) k->limit = k->work + SEARCH;
    DkTerm answer = 0;
    k->choice_count = 0;
    change_way(k);
    for (;;) {
        k->choice_at = 0;
        if (b) answer = dk_same(k, a, b) ? a : 0;
        else if ((answer = dk_weak(k, a)) && dk_tag(k, answer) != DK_PI) answer = 0;
        if (answer || k->status != DK_ACCEPTED) break;
        while (k->choice_count && k->choices[k->choice_count-1].taken + 1 == k->choices[k->choice_count-1].of) --k->choice_count;
        if (!k->choice_count) break;
        ++k->choices[k->choice_count-1].taken;
    }
    k->choice_at = 0;
    change_way(k);
    if (bounded && k->status == DK_LIMIT && k->work >= k->limit) {
        k->status = DK_ACCEPTED;
        dk_fail(k, DK_UNDECIDED, "several rules fit, and there are too many ways to use them");
    }
    k->limit = limit;
    return answer;
}

bool dk_equal(DkKernel *k, DkTerm a, DkTerm b) {
    return dk_same(k, a, b) || in_some_way(k, a, b);
}

DkTerm dk_product(DkKernel *k, DkTerm t) {
    DkTerm w = dk_weak(k, t);
    return !w || dk_tag(k, w) == DK_PI ? w : in_some_way(k, t, 0);
}

/* ---- Typing ---- */

static bool closed(const DkKernel *k, DkTerm t) {
    uint32_t range = 0, slots = 0;
    return tc_loose_indices(k->terms, t, &range, &slots) && !range;
}

DkTerm dk_type_of_variable(DkKernel *k, DkTerm context, uint32_t index) {
    DkTerm at = context;
    for (uint32_t i = 0; dk_tag(k, at) == DK_SCOPE; ++i, at = dk_part(k, at, 1))
        if (i == index) return dk_shift(k, dk_part(k, at, 2), index + 1);
    dk_fail(k, DK_REFUSED, "a variable without a binder");
    return 0;
}

/* The type of a domain is Type itself. */
static bool is_type(DkKernel *k, DkTerm context, DkTerm *t) {
    DkTerm sort = dk_infer(k, context, t);
    if (!sort || !(sort = dk_weak(k, sort))) return false;
    return sort == k->type || dk_fail(k, DK_REFUSED, "the domain of a function is no type");
}

bool dk_is_sorted(DkKernel *k, DkTerm context, DkTerm *t) {
    DkTerm sort = dk_infer(k, context, t);
    if (!sort || !(sort = dk_weak(k, sort))) return false;
    return sort == k->type || sort == k->kind || dk_fail(k, DK_REFUSED, "a type is expected");
}

static DkTerm infer_call(DkKernel *k, DkTerm context, DkTerm *call) {
    uint32_t n;
    DkTerm t = *call, head = dk_head(k, t, &n), f = head;
    DkTerm type = dk_infer(k, context, &f);
    size_t base = k->top;
    /* In application order. Those from `from` on wait for the type of the function. */
    for (uint32_t i = 0; i < n; ++i) if (!dk_push(k, 0)) return 0;
    for (uint32_t i = n; i; --i, t = dk_part(k, t, 1)) k->stack[base+i-1] = dk_part(k, t, 2);
    uint32_t from = 0;
    bool changed = f != head;
    for (uint32_t i = 0; type && i < n; ++i) {
        if (dk_tag(k, type) != DK_PI) {
            type = dk_instantiate(k, type, k->stack + base + from, i - from);
            from = i;
            if (!type || !(type = dk_product(k, type))) {
                dk_fail(k, DK_REFUSED, "something that is no function gets an argument");
                break;
            }
        }
        DkTerm domain = dk_instantiate(k, dk_part(k, type, 1), k->stack + base + from, i - from);
        DkTerm argument = k->stack[base+i];
        if (!domain || !dk_has_type(k, context, &argument, domain)) { type = 0; break; }
        changed |= argument != k->stack[base+i];
        k->stack[base+i] = argument;
        type = dk_body(k, type);
    }
    if (type) type = dk_instantiate(k, type, k->stack + base + from, n - from);
    if (type && changed) {
        for (uint32_t i = 0; f && i < n; ++i) f = dk_app(k, f, k->stack[base+i]);
        *call = f;
    }
    k->top = base;
    return type;
}

DkTerm dk_infer(DkKernel *k, DkTerm context, DkTerm *term) {
    const DkTerm t = *term;
    if (!t || !dk_tick(k)) return 0;
    DkTag op = dk_tag(k, t);
    if (op == DK_TYPE) return k->kind;
    if (op == DK_KIND) { dk_fail(k, DK_REFUSED, "Kind has no type"); return 0; }
    if (op == DK_VAR) return dk_type_of_variable(k, context, dk_index(k, t));
    if (op == DK_CONST) {
        const DkSymbol *s = symbol_of(k, t);
        if (!s || !s->type) dk_fail(k, DK_REFUSED, "the type of a variable of the rule stays open");
        return s ? s->type : 0;
    }
    if (context != k->nil && closed(k, t)) context = k->nil;
    DkTerm type = tc_memo_get(&k->known.inferred, pair(context, t));
    if (type) {
        DkTerm full = k->known.completed.used ? tc_memo_get(&k->known.completed, pair(context, t)) : 0;
        if (full) *term = full;
        return type;
    }
    if (op == DK_APP) type = infer_call(k, context, term);
    else {
        DkTerm domain = dk_part(k, t, 1), body = dk_body(k, t);
        if (domain == k->nil) { dk_fail(k, DK_REFUSED, "the type of a function's argument is missing"); return 0; }
        if (!is_type(k, context, &domain)) return 0;
        DkTerm inner = dk_extend(k, context, domain), result = dk_infer(k, inner, &body);
        if (!result) return 0;
        if (op == DK_PI) {
            if (!(type = dk_weak(k, result))) return 0;
            if (type != k->type && type != k->kind) { dk_fail(k, DK_REFUSED, "a type is expected"); return 0; }
        } else {
            if (result == k->kind) { dk_fail(k, DK_REFUSED, "a function whose result is a kind"); return 0; }
            type = dk_pi(k, domain, result);
        }
        if (domain != dk_part(k, t, 1) || body != dk_body(k, t))
            *term = op == DK_PI ? dk_pi(k, domain, body) : dk_lam(k, domain, body);
    }
    if (!type || !*term) return 0;
    if (!tc_memo_put(&k->known.inferred, pair(context, t), type) ||
        (*term != t && !tc_memo_put(&k->known.completed, pair(context, t), *term))) dk_fail(k, DK_LIMIT, "memory");
    return type;
}

bool dk_has_type(DkKernel *k, DkTerm context, DkTerm *term, DkTerm type) {
    const DkTerm t = *term;
    if (!t || !type || !dk_tick(k)) return false;
    if (dk_tag(k, t) == DK_LAM) {
        DkTerm product = dk_product(k, type), domain = dk_part(k, t, 1), body = dk_body(k, t);
        if (!product) return dk_fail(k, DK_REFUSED, "a function stands where none is expected");
        if (domain == k->nil) domain = dk_part(k, product, 1);
        else {
            if (!is_type(k, context, &domain)) return false;
            if (!dk_equal(k, domain, dk_part(k, product, 1)))
                return dk_fail(k, DK_REFUSED, "a function has another domain than its type");
        }
        if (!dk_has_type(k, dk_extend(k, context, dk_part(k, product, 1)), &body, dk_body(k, product))) return false;
        return domain == dk_part(k, t, 1) && body == dk_body(k, t) ? true : (*term = dk_lam(k, domain, body)) != 0;
    }
    DkTerm found = dk_infer(k, context, term);
    return found && (dk_equal(k, found, type) || dk_fail(k, DK_REFUSED, "a term has another type than expected"));
}

/* ---- Entries ---- */

static bool install(DkKernel *k, DkSymbol symbol) {
    if (k->count == k->room) {
        uint32_t room = k->room ? 2 * k->room : 1024;
        DkSymbol *grown = realloc(k->symbols, room * sizeof *grown);
        if (!grown) return dk_fail(k, DK_LIMIT, "memory");
        k->symbols = grown;
        k->room = room;
    }
    k->symbols[k->count++] = symbol;
    return tc_memo_put(&k->named, pair(symbol.module, symbol.name), k->count) || dk_fail(k, DK_LIMIT, "memory");
}

static bool is_new(DkKernel *k, const DkSymbol *symbol) {
    return !dk_find(k, symbol->module, symbol->name) || dk_fail(k, DK_REFUSED, "a name is declared twice");
}

bool dk_declare(DkKernel *k, DkSymbol symbol) {
    symbol.value = 0;
    return is_new(k, &symbol) && dk_is_sorted(k, k->nil, &symbol.type) && install(k, symbol);
}

bool dk_declare_sum(DkKernel *k, DkSymbol symbol) {
    DkTerm part = symbol.type;
    if (!is_type(k, k->nil, &part)) return false;
    symbol.type = dk_pi(k, part, dk_pi(k, part, part));
    symbol.standing = DK_DEFINABLE;
    symbol.ac = true;
    return is_new(k, &symbol) && (!symbol.unit || dk_has_type(k, k->nil, &symbol.unit, part)) && install(k, symbol);
}

bool dk_define(DkKernel *k, DkSymbol symbol, bool theorem) {
    if (!is_new(k, &symbol)) return false;
    if (symbol.type) {
        if (!dk_is_sorted(k, k->nil, &symbol.type) || !dk_has_type(k, k->nil, &symbol.value, symbol.type)) return false;
    } else {
        if (!(symbol.type = dk_infer(k, k->nil, &symbol.value))) return false;
        if (symbol.type == k->kind) return dk_fail(k, DK_REFUSED, "a kind of types gets a name");
    }
    if (theorem) symbol.value = 0;
    symbol.standing = theorem ? DK_STATIC : DK_DEFINABLE;
    return install(k, symbol);
}
